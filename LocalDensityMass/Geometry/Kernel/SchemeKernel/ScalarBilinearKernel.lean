import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.GroupTheory.GroupAction.Ring
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct

/-! Exact bilinear kernel contraction over ALL receiving commutative algebras.
Coefficient fields remain fields; the receiving algebra may be zero/nilpotent. -/
noncomputable section
open Module TensorProduct
namespace LocalDensityMass.ScalarExtension
universe u
variable {k T V ι : Type u} [Field k] [CommRing T] [Algebra k T]
  [AddCommGroup V] [Module k V] [DecidableEq ι]
  (c : Basis ι k T) (B : LinearMap.BilinForm k V)

/-- Base-change pairing contraction by each coefficient functional. -/
theorem bilinear_ring_coefficient (z : T ⊗[k] V) (y : V) (i : ι) :
    B (TensorProduct.equivFinsuppOfBasisLeft c z i) y =
      c.coord i (LinearMap.BilinForm.baseChange T B z (1 ⊗ₜ[k] y)) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [_root_.map_zero, Finsupp.zero_apply, LinearMap.zero_apply]
  | add z w hz hw => simp only [map_add, Finsupp.add_apply, LinearMap.add_apply, hz, hw]
  | tmul a x =>
    rw [TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply, _root_.map_smul,
      LinearMap.smul_apply, LinearMap.BilinForm.baseChange_tmul, mul_one, (c.coord i).map_smul]
    change (c.repr a i) * B x y = B x y * (c.repr a i)
    exact mul_comm _ _

include c in
/-- The entire receiving kernel lies in the scalar extension of the line. -/
theorem bilinear_ring_kernel_le_span (r : V)
    (hker : LinearMap.ker B ≤ Submodule.span k {r}) :
    LinearMap.ker (LinearMap.BilinForm.baseChange T B) ≤
      Submodule.span T {(1 : T) ⊗ₜ[k] r} := by
  classical
  intro z hz
  let d := TensorProduct.equivFinsuppOfBasisLeft c z
  have heq : d.sum (fun i v => c i ⊗ₜ[k] v) = z := by
    rw [← TensorProduct.equivFinsuppOfBasisLeft_symm_apply]
    exact (TensorProduct.equivFinsuppOfBasisLeft c).symm_apply_apply z
  rw [← heq]
  apply Submodule.sum_mem
  intro i _hi
  have hm : d i ∈ LinearMap.ker B := by
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro y
    rw [bilinear_ring_coefficient c B]
    have h := LinearMap.congr_fun hz (1 ⊗ₜ[k] y)
    change LinearMap.BilinForm.baseChange T B z (1 ⊗ₜ[k] y) = 0 at h
    rw [h, _root_.map_zero]
    simp only [LinearMap.zero_apply]
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp (hker hm)
  change c i ⊗ₜ[k] d i ∈ _
  rw [← ha, TensorProduct.tmul_smul]
  have hterm : c i ⊗ₜ[k] r = c i • ((1 : T) ⊗ₜ[k] r) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [hterm, ← IsScalarTower.algebraMap_smul T a _]
  exact Submodule.smul_mem _ (algebraMap k T a) (Submodule.smul_mem _ (c i)
    (Submodule.subset_span (Set.mem_singleton _)))

omit c [DecidableEq ι] in
/-- Exact scalar-line kernel equality on ALL commutative receiving algebras. -/
theorem bilinear_ring_kernel_eq_span (r : V)
    (hker : LinearMap.ker B = Submodule.span k {r}) :
    LinearMap.ker (LinearMap.BilinForm.baseChange T B) =
      Submodule.span T {(1 : T) ⊗ₜ[k] r} := by
  classical
  let c := Module.Free.chooseBasis k T
  apply le_antisymm (bilinear_ring_kernel_le_span c B r (le_of_eq hker))
  rw [Submodule.span_singleton_le_iff_mem]
  have hr : r ∈ LinearMap.ker B := by
    rw [hker]
    exact Submodule.subset_span (Set.mem_singleton r)
  apply LinearMap.mem_ker.mpr
  apply LinearMap.ext
  intro y
  induction y using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add y z hy hz => simp only [map_add, hy, hz, add_zero]
  | tmul a x =>
    rw [LinearMap.BilinForm.baseChange_tmul]
    have h : B r x = 0 := LinearMap.congr_fun hr x
    simp only [h, zero_smul, LinearMap.zero_apply]
end LocalDensityMass.ScalarExtension
