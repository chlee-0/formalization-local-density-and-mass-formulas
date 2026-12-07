import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Tactic.Ring
import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.Points

/-! # Quadratic rank-one locus for a projective tensor representation

The two-by-two minors cut out a closed locus in the projective space
of the tensor product. At a rational orbit image, membership detects whether
the translated tensor is pure.
-/

noncomputable section

open scoped TensorProduct

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.ExteriorFlagTensorLocus

universe u

variable {k V W : Type u} {ι κ : Type*} [Field k] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]
  (b : Module.Basis ι k V) (c : Module.Basis κ k W)

/-- A two-by-two minor of the coordinates in the tensor product basis. -/
noncomputable def tensorMinor (i i' : ι) (j j' : κ) :
    _root_.SymmetricAlgebra k (Module.Dual k (V ⊗[k] W)) :=
  let coord := _root_.SymmetricAlgebra.ι k (Module.Dual k (V ⊗[k] W)) ∘ (b.tensorProduct c).coord
  coord (i, j) * coord (i', j') - coord (i, j') * coord (i', j)

theorem eval_tensorMinor_eq_zero_iff (t : V ⊗[k] W) (i i' : ι) (j j' : κ) :
    _root_.SymmetricAlgebra.lift (Module.Dual.eval k (V ⊗[k] W) t)
      (tensorMinor b c i i' j j') = 0 ↔
        (b.tensorProduct c).repr t (i, j) * (b.tensorProduct c).repr t (i', j') =
          (b.tensorProduct c).repr t (i, j') * (b.tensorProduct c).repr t (i', j) := by
  simp only [tensorMinor, Function.comp_apply, map_sub, map_mul,
    _root_.SymmetricAlgebra.lift_ι_apply, Module.Dual.eval_apply, Module.Basis.coord_apply,
    sub_eq_zero]

section FiniteBasis

variable [Fintype ι] [Fintype κ]

/-- Vanishing two-by-two minors characterize pure tensors over a field. -/
theorem pureTensor_iff_minors (t : V ⊗[k] W) :
    (∃ x : V, ∃ y : W, t = x ⊗ₜ[k] y) ↔
      ∀ i i' j j', (b.tensorProduct c).repr t (i, j) * (b.tensorProduct c).repr t (i', j') =
        (b.tensorProduct c).repr t (i, j') * (b.tensorProduct c).repr t (i', j) := by
  constructor
  · rintro ⟨x, y, rfl⟩ i i' j j'
    simp only [Module.Basis.tensorProduct_repr_tmul_apply]
    ring
  · intro h
    by_cases ht : t = 0
    · exact ⟨0, 0, by simp [ht]⟩
    obtain ⟨⟨i₀, j₀⟩, h₀⟩ : ∃ ij, (b.tensorProduct c).repr t ij ≠ 0 := by
      by_contra! hz
      apply ht
      apply (b.tensorProduct c).repr.injective
      ext ij
      simpa only [map_zero, Finsupp.zero_apply] using hz ij
    let x := b.equivFun.symm fun i ↦ (b.tensorProduct c).repr t (i, j₀)
    let y := c.equivFun.symm fun j ↦
      (b.tensorProduct c).repr t (i₀, j) / (b.tensorProduct c).repr t (i₀, j₀)
    refine ⟨x, y, (b.tensorProduct c).repr.injective ?_⟩
    ext ⟨i, j⟩
    rw [Module.Basis.tensorProduct_repr_tmul_apply]
    have hx : b.repr x i = (b.tensorProduct c).repr t (i, j₀) := by
      change b.equivFun x i = _
      exact congrFun (b.equivFun.apply_symm_apply _) i
    have hy : c.repr y j =
        (b.tensorProduct c).repr t (i₀, j) / (b.tensorProduct c).repr t (i₀, j₀) := by
      change c.equivFun y j = _
      exact congrFun (c.equivFun.apply_symm_apply _) j
    rw [hx, hy, smul_eq_mul, div_mul_eq_mul_div]
    exact (eq_div_iff h₀).mpr ((h i i₀ j j₀).trans (mul_comm _ _))

/-- The symmetric-algebra minor evaluations detect purity of the given tensor. -/
theorem pureTensor_iff_eval_tensorMinors (t : V ⊗[k] W) :
    (∃ x : V, ∃ y : W, t = x ⊗ₜ[k] y) ↔
      ∀ i i' j j', SymmetricAlgebra.lift (Module.Dual.eval k (V ⊗[k] W) t)
        (tensorMinor b c i i' j j') = 0 := by
  rw [pureTensor_iff_minors b c t]
  exact forall_congr' fun i ↦ forall_congr' fun i' ↦ forall_congr' fun j ↦
    forall_congr' fun j' ↦ (eval_tensorMinor_eq_zero_iff b c t i i' j j').symm

end FiniteBasis

open AlgebraicGeometry

/-- Each minor is homogeneous of degree two in the grading. -/
theorem tensorMinor_homogeneous (i i' : ι) (j j' : κ) :
    tensorMinor b c i i' j j' ∈
      TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Module.Dual k (V ⊗[k] W)) 2 := by
  let coord := (b.tensorProduct c).coord
  have hcoord (p : ι × κ) :=
    TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule k (Module.Dual k (V ⊗[k] W)) (coord p)
  exact Submodule.sub_mem _
    (SetLike.mul_mem_graded (hcoord (i, j)) (hcoord (i', j')))
    (SetLike.mul_mem_graded (hcoord (i, j')) (hcoord (i', j)))

/-- The rank-one locus in the projective space of the tensor product. -/
def tensorMinorLocus :
    Set (ProjectiveSpectrum
      (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Module.Dual k (V ⊗[k] W)))) :=
  ProjectiveSpectrum.zeroLocus _
    {s | ∃ (i i' : ι) (j j' : κ), tensorMinor b c i i' j j' = s}

/-- The rank-one locus is closed in the projective space. -/
theorem isClosed_tensorMinorLocus : IsClosed (tensorMinorLocus b c) :=
  ProjectiveSpectrum.isClosed_zeroLocus _ _

open TauCeti.Comodule WithConv

/-- The rational orbit image is in the rank-one locus exactly when the
action sends the chosen vector to a pure tensor. -/
theorem projectiveOrbitMap_kernelPoint_mem_tensorMinorLocus_iff
    {H : Type u} [CommRing H] [HopfAlgebra k H]
    [TauCeti.Comodule k H (V ⊗[k] W)] [Module.Finite k (V ⊗[k] W)]
    [Fintype ι] [Fintype κ] (m : V ⊗[k] W) (hm : Module.IsUnimodular k m)
    (g : WithConv (H →ₐ[k] k)) :
    projectiveOrbitMap (H := H) m hm (AlgHom.kernelPoint g.ofConv) ∈ tensorMinorLocus b c ↔
      ∃ x : V, ∃ y : W, basePointsRepresentation (V ⊗[k] W) g m = x ⊗ₜ[k] y := by
  rw [pureTensor_iff_eval_tensorMinors b c]
  constructor
  · intro h i i' j j'
    exact (mem_projectiveOrbitMap_kernelPoint_iff m hm g
      (tensorMinor_homogeneous b c i i' j j')).mp (h ⟨i, i', j, j', rfl⟩)
  · rintro h _ ⟨i, i', j, j', rfl⟩
    exact (mem_projectiveOrbitMap_kernelPoint_iff m hm g
      (tensorMinor_homogeneous b c i i' j j')).mpr (h i i' j j')

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.ExteriorFlagTensorLocus
