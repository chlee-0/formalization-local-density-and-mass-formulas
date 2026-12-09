import LocalDensityMass.Foundations.Representations.RationalCoactionRepresentation
import LocalDensityMass.Lattice.CoactionAdaptedBasis
import LocalDensityMass.Foundations.Unipotence.SchemeLinearUnipotence

/-! Stable quotients of a rational representation are rational
representations on the same quotient space. Their whole coaction and all-algebra
operators are derived from the map, including zero/nonreduced tests. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Module TensorProduct
open scoped TensorProduct CategoryTheory.MonObj
universe u
namespace LocalDensityMass.RationalCoaction
variable {k R V : Type u} [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup V] [Module k V] (δ : V →ₗ[k] V ⊗[k] R) (S : Submodule k V)
  {T : Type u} [CommRing T] [Algebra k T]

theorem evaluate_quotient (p : R →ₐ[k] T) (z : V ⊗[k] R) :
    evaluate p (TensorProduct.map S.mkQ LinearMap.id z) =
      AlgebraTensorModule.lTensor T T S.mkQ (evaluate p z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul v r => simp [evaluate]

/-- Surjective scalar quotient intertwines every algebra operator. -/
theorem operator_quotient (hS : CoactionInvariants.Stable δ S) (p : R →ₐ[k] T)
    (z : T ⊗[k] V) :
    operator (CoactionInvariants.quotient δ S hS) p (AlgebraTensorModule.lTensor T T S.mkQ z) =
      AlgebraTensorModule.lTensor T T S.mkQ (operator δ p z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul a v =>
    simp only [AlgebraTensorModule.lTensor_tmul,operator,LinearMap.liftBaseChange_tmul,
      LinearMap.comp_apply,CoactionInvariants.quotient_mkQ,evaluate_quotient,map_smul]
end LocalDensityMass.RationalCoaction

namespace LocalDensityMass.SchemeLinear
attribute [local instance] Over.cartesianMonoidalCategory
variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]
  (E : Over (NaiveOrthogonal.Base (A := k))) [GrpObj E] [IsAffine E.left]
  {n : ℕ} (b : Basis (Fin n) k V) (r : Representation E b)
  (S : Submodule k V) (hS : CoactionInvariants.Stable (coaction E b r) S)

/-- The given scheme representation is exactly whole coefficient evaluation
on every commutative algebra, without a field/reducedness restriction. -/
theorem operators_whole_coaction (T : Type u) [CommRing T] [Algebra k T]
    (p : AffineEtaleReduction.affine (A := k) T ⟶ E) :
    operators E b r T p = RationalCoaction.operator (coaction E b r)
      (AffineEtaleReduction.coordinates (coordinateRing E) (p ≫ (ComponentAffine.globalIso E).hom)) := by
  apply LinearMap.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul a v =>
    change operators E b r T p (a ⊗ₜ[k] v) = a •
      ((TensorProduct.comm k V T)
        (TensorProduct.map LinearMap.id
          (AffineEtaleReduction.coordinates (coordinateRing E)
            (p ≫ (ComponentAffine.globalIso E).hom)).toLinearMap (coaction E b r v)))
    rw [coaction_evaluate]
    simpa only [TensorProduct.smul_tmul',smul_eq_mul,mul_one] using
      (map_smul (operators E b r T p) a ((1 : T) ⊗ₜ[k] v))

/-- Quotient group actions, with group laws reflected through the
surjective whole tensor quotient. No action-law certificate is an input. -/
def quotientOperators (T : Type u) [CommRing T] [Algebra k T] :
    (AffineEtaleReduction.affine (A := k) T ⟶ E) →* Module.End T (T ⊗[k] (V ⧸ S)) where
  toFun p := RationalCoaction.operator (CoactionInvariants.quotient (coaction E b r) S hS)
    (AffineEtaleReduction.coordinates (coordinateRing E) (p ≫ (ComponentAffine.globalIso E).hom))
  map_one' := by
    apply LinearMap.ext
    intro w
    have hs : Function.Surjective (AlgebraTensorModule.lTensor T T S.mkQ) :=
      LinearMap.lTensor_surjective T S.mkQ_surjective
    obtain ⟨z,rfl⟩ := hs w
    rw [RationalCoaction.operator_quotient,← operators_whole_coaction,map_one]
    rfl
  map_mul' p q := by
    apply LinearMap.ext
    intro w
    have hs : Function.Surjective (AlgebraTensorModule.lTensor T T S.mkQ) :=
      LinearMap.lTensor_surjective T S.mkQ_surjective
    obtain ⟨z,rfl⟩ := hs w
    change RationalCoaction.operator _ _ _ = RationalCoaction.operator _ _ (RationalCoaction.operator _ _ _)
    rw [RationalCoaction.operator_quotient,RationalCoaction.operator_quotient,
      RationalCoaction.operator_quotient,← operators_whole_coaction,← operators_whole_coaction,
      ← operators_whole_coaction,map_mul]
    rfl

/-- The quotient's scalar operator retains the entire quotient map. -/
theorem quotientOperators_intertwine (T : Type u) [CommRing T] [Algebra k T]
    (p : AffineEtaleReduction.affine (A := k) T ⟶ E) (z : T ⊗[k] V) :
    quotientOperators E b r S hS T p (AlgebraTensorModule.lTensor T T S.mkQ z) =
      AlgebraTensorModule.lTensor T T S.mkQ (operators E b r T p z) := by
  rw [operators_whole_coaction]
  exact RationalCoaction.operator_quotient _ S hS _ z

/-- An ordinary finite quotient basis supplies coordinates for its group morphism. No triangularization or quotient representation is received. -/
def quotientRepresentation {d : ℕ} (c : Basis (Fin d) k (V ⧸ S)) : Representation E c :=
  RationalCoaction.representation E c (CoactionInvariants.quotient (coaction E b r) S hS)
    (quotientOperators E b r S hS) (fun _ _ _ _ => rfl)

theorem quotientRepresentation_operators {d : ℕ} (c : Basis (Fin d) k (V ⧸ S))
    (T : Type u) [CommRing T] [Algebra k T]
    (p : AffineEtaleReduction.affine (A := k) T ⟶ E) :
    operators E c (quotientRepresentation E b r S hS c) T p = quotientOperators E b r S hS T p :=
  RationalCoaction.representation_operators _ _ _ _ _ _ _

/-- The entire quotient coaction agrees before any scalar evaluation. -/
theorem quotientRepresentation_coaction {d : ℕ} (c : Basis (Fin d) k (V ⧸ S)) :
    coaction E c (quotientRepresentation E b r S hS c) =
      CoactionInvariants.quotient (coaction E b r) S hS :=
  RationalCoaction.representation_coaction _ _ _ _ _

include hS in
/-- Universal rational unipotence supplies an whole quotient invariant,
then a vector outside each proper stable subspace. -/
theorem unipotent_quotient_invariant (hE : IsUnipotent E) (hproper : S ≠ ⊤) :
    ∃ v : V, v ∉ S ∧ TensorProduct.map S.mkQ LinearMap.id
      (CoactionInvariants.defect (coaction E b r) v) = 0 := by
  letI : Module.Finite k V := Module.Finite.of_basis b
  letI : Nontrivial (V ⧸ S) := Submodule.Quotient.nontrivial_iff.mpr hproper
  let c := Module.finBasis k (V ⧸ S)
  obtain ⟨v,hv,hδ⟩ := hE (V ⧸ S) _ c (quotientRepresentation E b r S hS c)
  apply CoactionInvariants.lift_quotient_invariant _ S hS
  rw [quotientRepresentation_coaction] at hδ
  exact ⟨v,hv,hδ⟩

/-- Every representation of a universally unipotent affine group has
an finite whole-coaction lowering flag. The zero space is included. -/
theorem unipotent_coaction_flag (hE : IsUnipotent E) :
    CoactionInvariants.hasLoweringFlag (coaction E b r) ⊥ := by
  letI : Module.Finite k V := Module.Finite.of_basis b
  apply CoactionInvariants.flag_of_steps _
  · intro S hS hproper
    obtain ⟨v,hv,hδ⟩ := unipotent_quotient_invariant E b r S hS hE hproper
    exact CoactionInvariants.enlarge _ S hS v hv hδ
  · intro x hx
    have hx0 : x = 0 := by simpa using hx
    simp [hx0]

/-- Whole coaction flags yield an ordered basis with all prefix
coefficient equations, without receiving an adapted-basis certificate. -/
theorem unipotent_adapted_basis (hE : IsUnipotent E) :
    ∃ d : ℕ, ∃ c : Basis (Fin d) k V, ∀ j : Fin d,
      TensorProduct.map (Submodule.span k {x | ∃ i : Fin d, i.val < j.val ∧ c i = x}).mkQ
        LinearMap.id (CoactionInvariants.defect (coaction E b r) (c j)) = 0 := by
  letI : Module.Finite k V := Module.Finite.of_basis b
  exact CoactionInvariants.basis_of_flag _ (unipotent_coaction_flag E b r hE)
end LocalDensityMass.SchemeLinear
