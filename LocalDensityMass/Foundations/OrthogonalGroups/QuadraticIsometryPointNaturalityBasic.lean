import LocalDensityMass.Foundations.OrthogonalGroups.QuadraticIsometryPointBasic

/-! Complete generic quadratic isometry point providers, with their
contexts and proofs; later source wrappers retain all imports. -/
noncomputable section
open TensorProduct Module IsLocalRing
open scoped TensorProduct
universe u
namespace LocalDensityMass.QuadraticOrthogonal
variable {k M T U : Type u} [CommRing k] [AddCommGroup M] [Module k M]
  [Module.Free k M] [CommRing T] [CommRing U] [Algebra k T] [Algebra k U]
  {r : ℕ} (b : Basis (Fin r) k M) (Q : QuadraticForm k M)

/-- The represented point recovers its entire linear isometry. -/
theorem isometryPoint_linear (e : (ScalarExtension.quadratic (T := T) Q).IsometryEquiv
    (ScalarExtension.quadratic (T := T) Q)) :
    NaiveOrthogonal.linearEquiv 0 (b.baseChange T) (isometryPoint b Q e).val = e.toLinearEquiv :=
  congrArg Subtype.val ((pointsOrthogonalEquiv b Q T).apply_symm_apply
    ⟨e.toLinearEquiv, e.map_app'⟩)

/-- Whole semilinear isometry values determine equality of both full point matrices. -/
theorem isometryPoint_natural (φ : T →ₐ[k] U)
    (e : (ScalarExtension.quadratic (T := T) Q).IsometryEquiv
      (ScalarExtension.quadratic (T := T) Q))
    (f : (ScalarExtension.quadratic (T := U) Q).IsometryEquiv
      (ScalarExtension.quadratic (T := U) Q))
    (h : ∀ z, ScalarExtension.map φ (e z) = f (ScalarExtension.map φ z)) :
    pointMap b Q φ (isometryPoint b Q e) = isometryPoint b Q f := by
  apply (pointsOrthogonalEquiv b Q U).injective
  apply Subtype.ext
  rw [show (pointsOrthogonalEquiv b Q U (isometryPoint b Q f)).val = f.toLinearEquiv from
    isometryPoint_linear b Q f]
  apply LinearEquiv.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add z w hz hw => simp only [map_add, hz, hw]
  | tmul a x =>
    have ht : NaiveOrthogonal.linearEquiv 0 (b.baseChange U)
        (pointMap b Q φ (isometryPoint b Q e)).val (1 ⊗ₜ[k] x) = f (1 ⊗ₜ[k] x) := by
      change Matrix.toLin _ _ ((isometryPoint b Q e).val.matrix.map φ) (1 ⊗ₜ[k] x) = _
      rw [← action_natural_tmul]
      change ScalarExtension.map φ
        (NaiveOrthogonal.linearEquiv 0 (b.baseChange T) (isometryPoint b Q e).val (1 ⊗ₜ[k] x)) = _
      rw [isometryPoint_linear]
      change ScalarExtension.map φ (e (1 ⊗ₜ[k] x)) = _
      rw [h]
      simp only [ScalarExtension.map_tmul, map_one]
    rw [show a ⊗ₜ[k] x = a • (1 ⊗ₜ[k] x) by
      simp only [smul_tmul', smul_eq_mul, mul_one]]
    change NaiveOrthogonal.linearEquiv 0 (b.baseChange U)
      (pointMap b Q φ (isometryPoint b Q e)).val (a • (1 ⊗ₜ[k] x)) = f (a • (1 ⊗ₜ[k] x))
    rw [map_smul, ht, map_smul]

end LocalDensityMass.QuadraticOrthogonal
