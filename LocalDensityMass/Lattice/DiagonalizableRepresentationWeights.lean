import LocalDensityMass.Lattice.GroupLikeWeightDecomposition
import LocalDensityMass.Foundations.Representations.AffineRepresentationCoaction

/-! Milne 12.12's weight argument for genuine affine GROUP representations.
Only the coordinate group-like basis is supplied; the representation's coaction,
its laws and its homogeneous vector basis are all constructed internally.
This does not produce a maximal torus or identify the centre of a reductive group. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Module
open scoped CategoryTheory.MonObj TensorProduct
universe u
namespace LocalDensityMass.SchemeLinear
open AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] (R : Type u) [CommRing R] [Algebra k R]
  [GrpObj (affine (A := k) R)]
  {V I : Type u} [AddCommGroup V] [Module k V] {n : ℕ}
  (b : Basis (Fin n) k V) (r : Representation (affine (A := k) R) b)
  (c : Basis I k R)
  (hΔ : ∀ i, comultiplication (A := k) R (c i) = c i ⊗ₜ[k] c i)
  (hε : ∀ i, counit (A := k) R (c i) = 1)

include hΔ hε in
/-- Each coordinate weight is a character on every scalar test group. -/
def nativeWeightCharacter (T : Type u) [CommRing T] [Algebra k T] (i : I) :
    (affine (A := k) T ⟶ affine (A := k) R) →* T where
  toFun p := coordinates R p (c i)
  map_one' := by
    rw [coordinates_one]
    change algebraMap k T (counit (A := k) R (c i)) = 1
    rw [hε]
    simp
  map_mul' p q := by
    rw [coordinates_mul]
    change (Algebra.TensorProduct.lift (coordinates R p) (coordinates R q)
      (fun _ _ => Commute.all _ _)) (comultiplication (A := k) R (c i)) = _
    rw [hΔ]
    simp

include hΔ hε in
/-- The group representation produces its homogeneous basis. -/
theorem exists_weight_basis :
    ∃ J : Type u, ∃ d : Basis J k V, ∃ w : J → I,
      ∀ j, nativeCoaction R b r (d j) = d j ⊗ₜ[k] c (w j) :=
  GroupLikeWeights.exists_homogeneous_basis c
    (comultiplication (A := k) R).toLinearMap (counit (A := k) R).toLinearMap hΔ hε
    (nativeCoaction R b r) (nativeCoaction_coassoc R b r) (nativeCoaction_counit R b r)

/-- An entire weight equation evaluates on every scalar algebra. -/
theorem weight_evaluate (i : I) (v : V)
    (hv : nativeCoaction R b r v = v ⊗ₜ[k] c i)
    (T : Type u) [CommRing T] [Algebra k T]
    (p : affine (A := k) T ⟶ affine (A := k) R) (a : T) :
    operators _ b r T p (a ⊗ₜ[k] v) =
      (a * coordinates R p (c i)) ⊗ₜ[k] v := by
  have h := nativeCoaction_evaluate R b r (coordinates R p) v
  rw [affineMap_coordinates,hv] at h
  have h1 : operators _ b r T p (1 ⊗ₜ[k] v) = coordinates R p (c i) ⊗ₜ[k] v := by
    simpa using h.symm
  calc
    _ = a • operators _ b r T p (1 ⊗ₜ[k] v) := by
      simpa only [TensorProduct.smul_tmul',smul_eq_mul,mul_one] using
        map_smul (operators _ b r T p) a ((1 : T) ⊗ₜ[k] v)
    _ = _ := by rw [h1]; simp [TensorProduct.smul_tmul']

include hΔ hε in
/-- Derived simultaneous eigen equations on all scalar algebras, including
zero and nonreduced receivers. No representation eigenbasis is an input. -/
theorem exists_all_scalar_weight_basis :
    ∃ J : Type u, ∃ d : Basis J k V, ∃ w : J → I,
      (∀ j, nativeCoaction R b r (d j) = d j ⊗ₜ[k] c (w j)) ∧
      ∀ (T : Type u) [CommRing T] [Algebra k T]
        (p : affine (A := k) T ⟶ affine (A := k) R) (a : T) (j : J),
        operators _ b r T p (a ⊗ₜ[k] d j) =
          (a * coordinates R p (c (w j))) ⊗ₜ[k] d j := by
  obtain ⟨J,d,w,hw⟩ := exists_weight_basis R b r c hΔ hε
  exact ⟨J,d,w,hw,fun T _ _ p a j => weight_evaluate R b r c (w j) (d j) (hw j) T p a⟩
end LocalDensityMass.SchemeLinear
