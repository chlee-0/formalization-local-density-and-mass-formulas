import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.TensorProduct.Associator

/-! Finite coaction coefficients satisfy the whole matrix coalgebra equation.
The basis and coaction are ordinary linear data; no coefficient law is received. -/
noncomputable section
open Module
open scoped TensorProduct
universe u
namespace LocalDensityMass.FiniteCoactionCoefficients
variable {k R V : Type u} [Field k] [AddCommGroup R] [Module k R]
  [AddCommGroup V] [Module k V] {n : ℕ} (b : Basis (Fin n) k V)

/-- Contraction of the first factor by a basis coordinate. -/
def coefficient (i : Fin n) : V ⊗[k] R →ₗ[k] R :=
  (TensorProduct.lid k R).toLinearMap.comp (TensorProduct.map (b.coord i) LinearMap.id)

@[simp] theorem coefficient_tmul (i : Fin n) (v : V) (r : R) :
    coefficient b i (v ⊗ₜ[k] r) = b.repr v i • r := by simp [coefficient]

/-- Full finite basis expansion of every tensor, not just the chosen vectors. -/
theorem expansion (z : V ⊗[k] R) : z = ∑ i, b i ⊗ₜ[k] coefficient b i z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib, ← hx, ← hy]
  | tmul v r =>
    conv_lhs => rw [← b.sum_repr v]
    simp only [TensorProduct.sum_tmul, TensorProduct.smul_tmul, coefficient_tmul]

variable (δ : R →ₗ[k] R ⊗[k] R) (ρ : V →ₗ[k] V ⊗[k] R)

theorem contraction_associator (i : Fin n) (z : V ⊗[k] R) :
    TensorProduct.map (coefficient b i) LinearMap.id
      ((TensorProduct.assoc k V R R).symm (TensorProduct.map LinearMap.id δ z)) =
      δ (coefficient b i z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul v r =>
    simp only [TensorProduct.map_tmul, LinearMap.id_apply, coefficient_tmul, map_smul]
    generalize δ r = w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, smul_add, hx, hy]
    | tmul x y => simp [TensorProduct.smul_tmul]

/-- Whole coassociativity derives every matrix-coefficient coproduct. -/
theorem coproduct
    (hρ : ∀ v, TensorProduct.map ρ LinearMap.id (ρ v) =
      (TensorProduct.assoc k V R R).symm (TensorProduct.map LinearMap.id δ (ρ v)))
    (i : Fin n) (v : V) :
    δ (coefficient b i (ρ v)) =
      ∑ j, coefficient b i (ρ (b j)) ⊗ₜ[k] coefficient b j (ρ v) := by
  have h := congrArg (TensorProduct.map (coefficient b i) (LinearMap.id : R →ₗ[k] R)) (hρ v)
  rw [contraction_associator] at h
  conv_lhs at h => rw [expansion b (ρ v)]
  simpa only [map_sum, TensorProduct.map_tmul, LinearMap.id_apply] using h.symm

end LocalDensityMass.FiniteCoactionCoefficients
