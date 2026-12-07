import LocalDensityMass.Foundations.OrthogonalGroups.QuadraticScalarExtension
import LocalDensityMass.Invariants.QuadraticParity
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! Basic results on scalar extension of the polar kernel. -/
noncomputable section
open Module TensorProduct
open scoped TensorProduct
namespace LocalDensityMass.ScalarExtension
variable {k K V ι : Type*} [Field k] [Field K] [Algebra k K]
  [AddCommGroup V] [Module k V] [Module.Free k V] [DecidableEq ι]
  (b : Basis ι k K) (Q : QuadraticForm k V)

/-- Each coefficient contracts the entire receiving polar equation. -/
theorem polar_coefficient (z : K ⊗[k] V) (y : V) (i : ι) :
    QuadraticMap.polar Q (TensorProduct.equivFinsuppOfBasisLeft b z i) y =
      b.coord i (QuadraticMap.polar (quadratic (T := K) Q) z (1 ⊗ₜ[k] y)) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero, Finsupp.zero_apply, QuadraticMap.polar_zero_left]
  | add z w hz hw =>
    simp only [map_add, Finsupp.add_apply, QuadraticMap.polar_add_left, hz, hw]
  | tmul a x =>
    rw [TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply, QuadraticMap.polar_smul_left]
    change _ = b.coord i ((quadratic (T := K) Q).polarBilin (a ⊗ₜ[k] x) (1 ⊗ₜ[k] y))
    rw [quadratic_polar, LinearMap.BilinForm.baseChange_tmul, mul_one, (b.coord i).map_smul]
    change (b.repr a i) * QuadraticMap.polar Q x y =
      QuadraticMap.polar Q x y * (b.repr a i)
    exact mul_comm _ _

/-- Every coefficient of a receiving kernel vector lies in the kernel. -/
theorem polar_coefficient_mem_kernel (z : K ⊗[k] V)
    (hz : ∀ y, QuadraticMap.polar (quadratic (T := K) Q) z y = 0) (i : ι) :
    TensorProduct.equivFinsuppOfBasisLeft b z i ∈ LinearMap.ker Q.polarBilin := by
  apply LinearMap.mem_ker.mpr
  apply LinearMap.ext
  intro y
  change QuadraticMap.polar Q _ y = 0
  rw [polar_coefficient b Q, hz, map_zero]

include b
/-- A one-generator polar kernel bounds the whole receiving kernel,
using finite tensor support, without rank or density certificates. -/
theorem polar_kernel_le_scalar_span (r : V)
    (hker : LinearMap.ker Q.polarBilin ≤ Submodule.span k {r}) :
    LinearMap.ker (quadratic (T := K) Q).polarBilin ≤
      Submodule.span K {(1 : K) ⊗ₜ[k] r} := by
  classical
  intro z hz
  have hz' : ∀ y, QuadraticMap.polar (quadratic (T := K) Q) z y = 0 :=
    fun y => LinearMap.congr_fun hz y
  let c := TensorProduct.equivFinsuppOfBasisLeft b z
  have heq : c.sum (fun i v => b i ⊗ₜ[k] v) = z := by
    rw [← TensorProduct.equivFinsuppOfBasisLeft_symm_apply]
    exact (TensorProduct.equivFinsuppOfBasisLeft b).symm_apply_apply z
  rw [← heq]
  apply Submodule.sum_mem
  intro i _hi
  have hm := hker (polar_coefficient_mem_kernel b Q z hz' i)
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hm
  change b i ⊗ₜ[k] c i ∈ _
  rw [← ha, TensorProduct.tmul_smul]
  have hterm : b i ⊗ₜ[k] r = b i • ((1 : K) ⊗ₜ[k] r) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [hterm]
  rw [← IsScalarTower.algebraMap_smul K a _]
  exact Submodule.smul_mem _ (algebraMap k K a) (Submodule.smul_mem _ (b i)
    (Submodule.subset_span (Set.mem_singleton _)))
end LocalDensityMass.ScalarExtension
namespace LocalDensityMass.Quadratic
variable {k V : Type*} [Field k] [Finite k] [CharP k 2]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V] (Q : QuadraticForm k V)
/-- Every nonzero polar-radical vector spans the full kernel. -/
theorem polar_kernel_eq_span (hQ : radical Q = ⊥) (r : V)
    (hQr : Q r ≠ 0) (hr : ∀ x, QuadraticMap.polar Q r x = 0) :
    LinearMap.ker Q.polarBilin = Submodule.span k {r} := by
  have hr0 : r ≠ 0 := by rintro rfl; exact hQr Q.map_zero
  have hle : Submodule.span k {r} ≤ LinearMap.ker Q.polarBilin := by
    rw [Submodule.span_singleton_le_iff_mem]
    exact LinearMap.mem_ker.mpr (LinearMap.ext hr)
  apply (Submodule.eq_of_le_of_finrank_le hle ?_).symm
  rw [finrank_span_singleton hr0]
  exact polarRadical_finrank_le_one Q hQ
end LocalDensityMass.Quadratic
