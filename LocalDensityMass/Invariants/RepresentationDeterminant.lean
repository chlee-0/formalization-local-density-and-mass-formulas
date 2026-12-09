import LocalDensityMass.Foundations.Representations.RepresentationFieldAction
import LocalDensityMass.Foundations.Representations.RepresentationRestriction
import Mathlib.LinearAlgebra.Determinant
import Mathlib.GroupTheory.Abelianization.Defs

/-! Determinant of the same finite representation.
Unit values and scalar determinants are derived, not supplied certificates. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Module
open scoped CategoryTheory.MonObj TensorProduct
universe u
namespace LocalDensityMass.SchemeLinear
open AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]
  (G : Over (NaiveOrthogonal.Base (A := k))) [GrpObj G]
  {n : ℕ} (b : Basis (Fin n) k V) (r : Representation G b)

/-- Determinant group hom, with units obtained from inverses. -/
def determinantPoints : (affine (A := k) k ⟶ G) →* kˣ :=
  (LinearMap.det.comp (fieldOperators G b r)).toHomUnits

/-- The scalar determinant is exactly its represented value. -/
theorem determinantPoints_value (p : affine (A := k) k ⟶ G) :
    (determinantPoints G b r p : k) = LinearMap.det (fieldOperators G b r p) := rfl

/-- Character homotheties have the honest finite-basis determinant. -/
theorem determinant_of_scalar (p : affine (A := k) k ⟶ G) (c : k)
    (h : ∀ v : V, fieldOperators G b r p v = c • v) :
    (determinantPoints G b r p : k) = c^n := by
  have he : fieldOperators G b r p = c • (LinearMap.id : V →ₗ[k] V) := LinearMap.ext h
  rw [determinantPoints_value,he,LinearMap.det_smul,LinearMap.det_id,mul_one]
  rw [Module.finrank_eq_card_basis b,Fintype.card_fin]

variable {H : Over (NaiveOrthogonal.Base (A := k))} [GrpObj H]
  (j : H ⟶ G) [IsMonHom j]

/-- Restriction retains the same base-field endomorphism. -/
theorem restrictRepresentation_fieldOperators (p : affine (A := k) k ⟶ H) :
    fieldOperators H b (restrictRepresentation b r j) p = fieldOperators G b r (p ≫ j) := by
  change ((TensorProduct.lid k V).conjAlgEquiv k) (operators H b (restrictRepresentation b r j) k p) = _
  rw [restrictRepresentation_operators]
  rfl

/-- Both exact scalar tests retain determinant under restriction. -/
theorem restrictRepresentation_determinant (p : affine (A := k) k ⟶ H) :
    determinantPoints H b (restrictRepresentation b r j) p = determinantPoints G b r (p ≫ j) := by
  apply Units.ext
  rw [determinantPoints_value,determinantPoints_value,restrictRepresentation_fieldOperators]
end LocalDensityMass.SchemeLinear
