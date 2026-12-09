import LocalDensityMass.Foundations.OrthogonalGroups.QuadraticScalarExtension
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! Every whole geometric tensor vector descends through one finite
intermediate field, using its finite basis coefficients. -/
noncomputable section
open Module
open scoped TensorProduct
namespace LocalDensityMass.FiniteFieldTensor
universe u
variable {k K M : Type u} [Field k] [Field K] [Algebra k K]
  [Algebra.IsAlgebraic k K] [AddCommGroup M] [Module k M]
  {r : ℕ} (b : Basis (Fin r) k M)

include b
/-- A single finite field contains every coefficient of the entire tensor vector. -/
theorem exists_field (w : K ⊗[k] M) :
    ∃ E : IntermediateField k K, FiniteDimensional k E ∧
      ∃ v : E ⊗[k] M, ScalarExtension.map E.val v = w := by
  classical
  let coeff : Fin r → K := fun j => (b.baseChange K).repr w j
  let E := IntermediateField.adjoin k (Set.range coeff)
  have hE : FiniteDimensional k E := IntermediateField.finiteDimensional_adjoin
    (fun x _ => Algebra.IsIntegral.isIntegral x)
  let v : E ⊗[k] M := ∑ j, (⟨coeff j, IntermediateField.subset_adjoin k _ ⟨j, rfl⟩⟩ : E) ⊗ₜ[k] b j
  refine ⟨E, hE, v, ?_⟩
  simp only [v, map_sum, ScalarExtension.map_tmul]
  change ∑ j, coeff j ⊗ₜ[k] b j = w
  simpa only [Basis.baseChange_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one] using
    (b.baseChange K).sum_repr w

variable [Module.Free k M]
/-- Nonzero normalized Q is retained in the same descended vector and field. -/
theorem exists_field_nonzero_norm (Q : QuadraticForm k M) (w : K ⊗[k] M)
    (hw : ScalarExtension.quadratic (T := K) Q w ≠ 0) :
    ∃ E : IntermediateField k K, FiniteDimensional k E ∧
      ∃ v : E ⊗[k] M, ScalarExtension.map E.val v = w ∧
        ScalarExtension.quadratic (T := E) Q v ≠ 0 := by
  obtain ⟨E, hE, v, hv⟩ := exists_field b w
  refine ⟨E, hE, v, hv, ?_⟩
  intro hzero
  apply hw
  rw [← hv, ScalarExtension.quadratic_natural, hzero, map_zero]
end LocalDensityMass.FiniteFieldTensor
