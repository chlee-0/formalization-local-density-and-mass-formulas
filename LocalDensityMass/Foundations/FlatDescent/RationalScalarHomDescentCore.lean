import LocalDensityMass.Foundations.FlatDescent.FiniteSemilinearDescent
import LocalDensityMass.Geometry.Kernel.IdentityComponent.LangFieldTestsCore

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.RationalPointScalar
attribute [local instance] Over.cartesianMonoidalCategory
variable {k K B : Type u} [Field k] [Field K] [Algebra k K] [CommRing B] [Algebra k B]
variable [GrpObj (AffineEtaleReduction.affine (A := k) B)]
variable [PerfectField k] [IsAlgClosed K] [Algebra.IsAlgebraic k K]
/-- Base-field value from the proved fixed-field range theorem. -/
def descendValue (φ : B →ₐ[k] K) (h : ∀ (b : B) (σ : K ≃ₐ[k] K), σ (φ b) = φ b) (b : B) : k :=
  Classical.choose (SemilinearFunctions.fixed_scalar_range (φ b) (h b))

omit [GrpObj (AffineEtaleReduction.affine (A := k) B)] in
theorem descendValue_coordinates (φ : B →ₐ[k] K) (h : ∀ (b : B) (σ : K ≃ₐ[k] K), σ (φ b) = φ b) (b : B) :
    algebraMap k K (descendValue φ h b) = φ b :=
  Classical.choose_spec (SemilinearFunctions.fixed_scalar_range (φ b) (h b))

/-- Base-field coordinate hom, with all algebra laws reflected by faithful field scalars. -/
def descendHom (φ : B →ₐ[k] K) (h : ∀ (b : B) (σ : K ≃ₐ[k] K), σ (φ b) = φ b) : B →ₐ[k] k where
  toFun := descendValue φ h
  map_zero' := by
    apply (algebraMap k K).injective
    rw [descendValue_coordinates, map_zero, map_zero]
  map_one' := by
    apply (algebraMap k K).injective
    rw [descendValue_coordinates, map_one, map_one]
  map_add' b c := by
    apply (algebraMap k K).injective
    rw [descendValue_coordinates, (algebraMap k K).map_add, descendValue_coordinates, descendValue_coordinates, map_add]
  map_mul' b c := by
    apply (algebraMap k K).injective
    rw [descendValue_coordinates, (algebraMap k K).map_mul, descendValue_coordinates, descendValue_coordinates, map_mul]
  commutes' a := by
    apply (algebraMap k K).injective
    rw [descendValue_coordinates, AlgHom.commutes, Algebra.algebraMap_self_apply]

omit [GrpObj (AffineEtaleReduction.affine (A := k) B)] in
/-- All coefficients of the descended hom. -/
theorem descendHom_coordinates (φ : B →ₐ[k] K) (h : ∀ (b : B) (σ : K ≃ₐ[k] K), σ (φ b) = φ b) (b : B) :
    algebraMap k K (descendHom φ h b) = φ b :=
  descendValue_coordinates φ h b
end LocalDensityMass.RationalPointScalar
