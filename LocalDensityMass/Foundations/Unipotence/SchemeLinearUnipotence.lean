import LocalDensityMass.Foundations.Representations.SchemeLinearRepresentation

/-! Unipotence in the universal finite-dimensional RATIONAL scheme
representation formulation. Fixed vectors are whole residue field coaction
invariants and are fixed over every receiving algebra, not just field points. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Module
open scoped TensorProduct CategoryTheory.MonObj
universe u
namespace LocalDensityMass.SchemeLinear
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k]
  (E : Over (NaiveOrthogonal.Base (A := k))) [GrpObj E] [IsAffine E.left]
  {V : Type u} [AddCommGroup V] [Module k V] {n : ℕ} (b : Basis (Fin n) k V)
  (r : Representation E b)

/-- Whole coaction invariants are EXACTLY the vectors fixed by the
scheme action over all receiving algebras, including zero/nonreduced. -/
theorem invariant_iff_all_actions (v : V) :
    coaction E b r v = v ⊗ₜ[k] (1 : coordinateRing E) ↔
      ∀ (T : Type u) [CommRing T] [Algebra k T],
      ∀ p : AffineEtaleReduction.affine (A := k) T ⟶ E,
      ∀ a : T, operators E b r T p (a ⊗ₜ[k] v) = a ⊗ₜ[k] v := by
  constructor
  · intro hv T _ _ p a
    have h : operators E b r T p (1 ⊗ₜ[k] v) = 1 ⊗ₜ[k] v := by
      rw [← coaction_evaluate E b r p v,hv]
      simp
    calc
      _ = a • operators E b r T p (1 ⊗ₜ[k] v) := by
        simpa only [TensorProduct.smul_tmul',smul_eq_mul,mul_one] using
          (map_smul (operators E b r T p) a ((1 : T) ⊗ₜ[k] v))
      _ = _ := by rw [h]; simp [TensorProduct.smul_tmul']
  · intro h
    change (TensorProduct.comm k (coordinateRing E) V)
      (operators E b r (coordinateRing E) (universalPoint E) (1 ⊗ₜ[k] v)) = _
    rw [h]
    simp

/-- The universal finite-dimensional rational representation definition of
unipotence: every scheme group representation on every nonzero finite
vector space has a whole coaction fixed vector. A finite basis supplies only
coordinates for represented GL. No fixed-vector or subgroup witness is an input. -/
def IsUnipotent : Prop :=
  ∀ (W : Type u) [AddCommGroup W] [Module k W] [Module.Finite k W] [Nontrivial W],
  ∀ (N : ℕ) (c : Basis (Fin N) k W) (s : Representation E c),
    ∃ w : W, w ≠ 0 ∧ coaction E c s w = w ⊗ₜ[k] (1 : coordinateRing E)

/-- The definition implies fixed scalar multiples for every algebra
in every nonzero finite-dimensional scheme representation. -/
theorem all_algebra_fixed_of_unipotent (hE : IsUnipotent E) [Nontrivial V] :
    ∃ v : V, v ≠ 0 ∧ ∀ (T : Type u) [CommRing T] [Algebra k T],
      ∀ p : AffineEtaleReduction.affine (A := k) T ⟶ E,
      ∀ a : T, operators E b r T p (a ⊗ₜ[k] v) = a ⊗ₜ[k] v := by
  letI : Module.Finite k V := Module.Finite.of_basis b
  obtain ⟨v,hv,hδ⟩ := hE V n b r
  exact ⟨v,hv,(invariant_iff_all_actions E b r v).mp hδ⟩
end LocalDensityMass.SchemeLinear
