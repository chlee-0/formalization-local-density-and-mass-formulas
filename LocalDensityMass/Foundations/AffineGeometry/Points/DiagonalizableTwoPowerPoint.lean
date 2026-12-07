import LocalDensityMass.Lattice.DiagonalizableRepresentationWeights
import LocalDensityMass.Foundations.Representations.CharacteristicTwoUnipotence

/-! Character evaluation kills two-power torsion over a REDUCED
receiving algebra of a characteristic-two field. Nonreduced receivers are excluded. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Module
open scoped CategoryTheory.MonObj TensorProduct
universe u
namespace LocalDensityMass.SchemeLinear
open AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] [CharP k 2]
  (R : Type u) [CommRing R] [Algebra k R] [GrpObj (affine (A := k) R)]
  {I : Type u} (c : Basis I k R)
  (hΔ : ∀ i, comultiplication (A := k) R (c i) = c i ⊗ₜ[k] c i)
  (hε : ∀ i, counit (A := k) R (c i) = 1)

include hΔ hε in
/-- Whole group-like coordinates detect two-power points on reduced receivers. -/
theorem two_power_point_eq_one
    (T : Type u) [CommRing T] [Algebra k T] [_root_.IsReduced T]
    (p : affine (A := k) T ⟶ affine (A := k) R) (r : ℕ) (hp : p^(2^r) = 1) : p = 1 := by
  apply (coordinatesEquiv R).injective
  have hl : (coordinates R p).toLinearMap = (coordinates R (1 : affine (A := k) T ⟶ affine (A := k) R)).toLinearMap := by
    apply c.ext
    intro i
    let χ := nativeWeightCharacter R c hΔ hε T i
    have hi : (χ p)^(2^r) = 1 := by rw [← map_pow,hp,map_one]
    have hv : χ p = 1 := sub_eq_zero.mp (CharacteristicTwoUnipotence.sub_one_nilpotent (k := k) (χ p) r hi).eq_zero
    change coordinates R p (c i) = coordinates R (1 : affine (A := k) T ⟶ affine (A := k) R) (c i)
    rw [show coordinates R p (c i) = 1 from hv,coordinates_one]
    change 1 = algebraMap k T (counit (A := k) R (c i))
    rw [hε]
    simp
  apply AlgHom.ext
  intro a
  exact congrArg (fun f : R →ₗ[k] T => f a) hl
end LocalDensityMass.SchemeLinear
