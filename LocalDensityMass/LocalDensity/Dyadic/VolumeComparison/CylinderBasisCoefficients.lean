import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! Coefficients of a base-changed integral basis and evaluation of its dual.
These identities apply both to the invariant frame and its localization. -/

noncomputable section

namespace LocalDensityMass.Manuscript.Section08

open scoped TensorProduct

section

variable {R S N : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup N] [Module R N] {d n : ℕ}

/-- The coordinates of a finite sum of elementary tensors in the
base-changed basis are the corresponding sums of base-changed coordinates. -/
theorem choCylinder_baseChange_repr_sum
    (b : Module.Basis (Fin d) R N) (g : Fin n → S) (v : Fin n → N) (a : Fin d) :
    (b.baseChange S).repr (∑ l, g l ⊗ₜ[R] v l) a =
      ∑ l, g l * algebraMap R S (b.dualBasis a (v l)) := by
  rw [map_sum, Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro l _
  rw [Module.Basis.baseChange_repr_tmul, Module.Basis.dualBasis_apply, Algebra.smul_def, mul_comm]

/-- The coefficient of an element included into the base change is the
image of its coefficient. -/
theorem choCylinder_baseChange_repr_one
    (b : Module.Basis (Fin d) R N) (v : N) (a : Fin d) :
    (b.baseChange S).repr ((1 : S) ⊗ₜ[R] v) a = algebraMap R S (b.repr v a) := by
  rw [Module.Basis.baseChange_repr_tmul, Algebra.smul_def, mul_one]

end

/-- A linear functional evaluates an element by the dual coefficient
expansion in the basis. -/
theorem choCylinder_dual_eval_sum {R N : Type*} [CommRing R]
    [AddCommGroup N] [Module R N] {d : ℕ}
    (b : Module.Basis (Fin d) R N) (ell : N →ₗ[R] R) (v : N) :
    (∑ a, b.dualBasis a v * ell (b a)) = ell v := by
  calc
    _ = ∑ a, ell (b.repr v a • b a) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Module.Basis.dualBasis_apply, map_smul] <;> rfl
    _ = ell (∑ a, b.repr v a • b a) := (map_sum ell _ _).symm
    _ = _ := congrArg (fun w => ell w) (b.sum_repr v)

end LocalDensityMass.Manuscript.Section08
