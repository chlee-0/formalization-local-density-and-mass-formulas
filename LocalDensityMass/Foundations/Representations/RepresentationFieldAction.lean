import LocalDensityMass.Foundations.Representations.SchemeLinearRepresentation

/-! Base-field action and its every-algebra scalar extension. -/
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

/-- Rational action on V,through both scalar-unit tensor inverses. -/
def fieldOperators : (affine (A := k) k ⟶ G) →* Module.End k V :=
  ((TensorProduct.lid k V).conjAlgEquiv k).toMonoidHom.comp (operators G b r k)

/-- K-operator is the extension of the action on V. -/
theorem fieldOperators_tmul (g : affine (A := k) k ⟶ G) (v : V) :
    operators G b r k g (1 ⊗ₜ[k] v) = 1 ⊗ₜ[k] fieldOperators G b r g v := by
  change _ = (TensorProduct.lid k V).symm
    ((TensorProduct.lid k V) (operators G b r k g ((TensorProduct.lid k V).symm v)))
  simp only [TensorProduct.lid_symm_apply,LinearEquiv.symm_apply_apply]

/-- Every scalar algebra retains the same base-field action. -/
theorem fieldOperators_scalar (T : Type u) [CommRing T] [Algebra k T]
    (g : affine (A := k) k ⟶ G) (v : V) (c : T) :
    operators G b r T (affineMap (Algebra.ofId k T) ≫ g) (c ⊗ₜ[k] v) =
      c ⊗ₜ[k] fieldOperators G b r g v := by
  have h := operators_natural_tmul G b r (Algebra.ofId k T) g v
  rw [fieldOperators_tmul] at h
  have h1 : operators G b r T (affineMap (Algebra.ofId k T) ≫ g) (1 ⊗ₜ[k] v) =
      1 ⊗ₜ[k] fieldOperators G b r g v := by
    simpa [ScalarExtension.map] using h.symm
  have hc := map_smul (operators G b r T (affineMap (Algebra.ofId k T) ≫ g)) c (1 ⊗ₜ[k] v)
  simpa only [TensorProduct.smul_tmul',smul_eq_mul,mul_one,h1] using hc

/-- Inverse field operators, without a nonzero-vector certificate. -/
def fieldAction (g : affine (A := k) k ⟶ G) : V ≃ₗ[k] V where
  toLinearMap := fieldOperators G b r g
  invFun := fieldOperators G b r g⁻¹
  left_inv v := by
    change (fieldOperators G b r g⁻¹ * fieldOperators G b r g) v = v
    rw [← map_mul,inv_mul_cancel,map_one]
    rfl
  right_inv v := by
    change (fieldOperators G b r g * fieldOperators G b r g⁻¹) v = v
    rw [← map_mul,mul_inv_cancel,map_one]
    rfl
end LocalDensityMass.SchemeLinear
