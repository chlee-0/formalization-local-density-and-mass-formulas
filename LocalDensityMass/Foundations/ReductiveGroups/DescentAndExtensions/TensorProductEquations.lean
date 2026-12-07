import LocalDensityMass.Foundations.ReductiveGroups.DescentAndExtensions.ExteriorFlagFactorLocus
import LocalDensityMass.Foundations.ReductiveGroups.DescentAndExtensions.ExteriorFlagTensorLocus
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Quadratic equation systems on a tensor product

Combining the rank-one equations and both families of slice pullbacks
preserves degree two. The nonzero solutions are pure tensors whose factors
solve the two input systems.
-/

noncomputable section

open Module
open scoped TensorProduct

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.TensorProductEquations

open ExteriorFlagTensorLocus (tensorMinor pureTensor_iff_eval_tensorMinors)
open ExteriorFlagFactorLocus (sliceRight sliceRight_tmul eval_map_dual)

section Evaluation

variable {k V T : Type*} [Field k] [AddCommGroup V] [Module k V]
  [AddCommGroup T] [Module k T]

/-- All the equations in the set vanish at the given vector. -/
def Vanishes (P : Set (SymmetricAlgebra k (Dual k V))) (x : V) : Prop :=
  ∀ p ∈ P, SymmetricAlgebra.lift (Dual.eval k V x) p = 0

private theorem vanishes_union (P Q : Set (SymmetricAlgebra k (Dual k V))) (x : V) :
    Vanishes (P ∪ Q) x ↔ Vanishes P x ∧ Vanishes Q x := by
  constructor
  · exact fun h ↦ ⟨fun _ hp ↦ h _ (Or.inl hp), fun _ hq ↦ h _ (Or.inr hq)⟩
  · rintro ⟨hP, hQ⟩ p (hp | hq)
    · exact hP p hp
    · exact hQ p hq

private def sliceEquations {J : Type*} (f : J → T →ₗ[k] V)
    (P : Set (SymmetricAlgebra k (Dual k V))) :
    Set (SymmetricAlgebra k (Dual k T)) :=
  {q | ∃ j p, p ∈ P ∧ SymmetricAlgebra.map k (f j).dualMap p = q}

private theorem vanishes_sliceEquations {J : Type*} (f : J → T →ₗ[k] V)
    (P : Set (SymmetricAlgebra k (Dual k V))) (t : T) :
    Vanishes (sliceEquations f P) t ↔ ∀ j, Vanishes P (f j t) := by
  constructor
  · intro h j p hp
    exact (eval_map_dual (f j) t p).symm.trans (h _ ⟨j, p, hp, rfl⟩)
  · rintro h _ ⟨j, p, hp, rfl⟩
    exact (eval_map_dual (f j) t p).trans (h j p hp)

private theorem exists_dual_one (y : V) (hy : y ≠ 0) : ∃ ψ : Dual k V, ψ y = 1 := by
  let v : Unit → V := fun _ ↦ y
  have hv : LinearIndependent k v := linearIndependent_unique_iff.mpr hy
  obtain ⟨ψ, hψ⟩ := Module.exists_dual_forall_apply_eq_one (hv.linearIndepOn Set.univ)
  exact ⟨ψ, hψ () (Set.mem_univ _)⟩

private theorem vanishes_smul (P : Set (SymmetricAlgebra k (Dual k V)))
    (hP : P ⊆ TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Dual k V) 2)
    (a : k) {x : V} (hx : Vanishes P x) : Vanishes P (a • x) := by
  intro p hp
  change SymmetricAlgebra.lift (Dual.eval k V (a • x)) p = 0
  rw [map_smul (Dual.eval k V) a x,
    TauCeti.SymmetricAlgebra.lift_smul_of_mem_homogeneousSubmodule k (Dual k V)
      (Dual.eval k V x) a (hP hp),
    hx p hp, smul_zero]

end Evaluation

section Tensor

universe u

variable {k V W : Type u} {I J : Type*} [Field k] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]
  (b : Basis I k V) (c : Basis J k W)
  (P : Set (SymmetricAlgebra k (Dual k V))) (Q : Set (SymmetricAlgebra k (Dual k W)))

private def sliceLeft (φ : Dual k V) : V ⊗[k] W →ₗ[k] W :=
  (sliceRight (E := W) φ).comp (TensorProduct.comm k V W).toLinearMap

private theorem sliceLeft_tmul (φ : Dual k V) (x : V) (y : W) :
    sliceLeft φ (x ⊗ₜ[k] y) = φ x • y := by
  simp only [sliceLeft, LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.comm_tmul,
    sliceRight_tmul]

/-- The rank-one equations together with all slice pullbacks of the two factor systems. -/
def tensorEquations : Set (SymmetricAlgebra k (Dual k (V ⊗[k] W))) :=
  {p | ∃ (i i' : I) (j j' : J), tensorMinor b c i i' j j' = p} ∪
    (sliceEquations (sliceRight (E := V)) P ∪ sliceEquations (sliceLeft (W := W)) Q)

private theorem vanishes_minors_iff [Fintype I] [Fintype J] (t : V ⊗[k] W) :
    Vanishes {p | ∃ (i i' : I) (j j' : J), tensorMinor b c i i' j j' = p} t ↔
      ∃ x : V, ∃ y : W, t = x ⊗ₜ[k] y := by
  rw [pureTensor_iff_eval_tensorMinors b c t]
  constructor
  · exact fun h i i' j j' ↦ h _ ⟨i, i', j, j', rfl⟩
  · rintro h _ ⟨i, i', j, j', rfl⟩
    exact h i i' j j'

private theorem vanishes_tensorEquations_iff_of_smul [Fintype I] [Fintype J]
    (hP : ∀ (a : k) {x : V}, Vanishes P x → Vanishes P (a • x))
    (hQ : ∀ (a : k) {y : W}, Vanishes Q y → Vanishes Q (a • y))
    (t : V ⊗[k] W) (ht : t ≠ 0) :
    Vanishes (tensorEquations b c P Q) t ↔
      ∃ x : V, ∃ y : W, t = x ⊗ₜ[k] y ∧ Vanishes P x ∧ Vanishes Q y := by
  rw [tensorEquations, vanishes_union, vanishes_union, vanishes_minors_iff b c,
    vanishes_sliceEquations, vanishes_sliceEquations]
  constructor
  · rintro ⟨⟨x, y, rfl⟩, hR, hL⟩
    have hx : x ≠ 0 := by
      intro hx
      exact ht (by rw [hx, TensorProduct.zero_tmul])
    have hy : y ≠ 0 := by
      intro hy
      exact ht (by rw [hy, TensorProduct.tmul_zero])
    obtain ⟨φ, hφ⟩ := exists_dual_one (k := k) x hx
    obtain ⟨ψ, hψ⟩ := exists_dual_one (k := k) y hy
    exact ⟨x, y, rfl, by simpa only [sliceRight_tmul, hψ, one_smul] using hR ψ,
      by simpa only [sliceLeft_tmul, hφ, one_smul] using hL φ⟩
  · rintro ⟨x, y, rfl, hx, hy⟩
    exact ⟨⟨x, y, rfl⟩, fun ψ ↦ by rw [sliceRight_tmul]; exact hP (ψ y) hx,
      fun φ ↦ by rw [sliceLeft_tmul]; exact hQ (φ x) hy⟩

/-- Pullback and union preserve degree two, so the combined equations can be used
again as a factor system in a larger tensor product. -/
theorem tensorEquations_homogeneous
    (hP : P ⊆ TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Dual k V) 2)
    (hQ : Q ⊆ TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Dual k W) 2) :
    tensorEquations b c P Q ⊆
      TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Dual k (V ⊗[k] W)) 2 := by
  intro p hp
  unfold tensorEquations at hp
  rcases hp with ⟨i, i', j, j', rfl⟩ | (⟨ψ, q, hq, rfl⟩ | ⟨φ, q, hq, rfl⟩)
  · exact ExteriorFlagTensorLocus.tensorMinor_homogeneous b c i i' j j'
  · exact TauCeti.SymmetricAlgebra.map_mem_homogeneousSubmodule
      (sliceRight (E := V) ψ).dualMap (hP hq)
  · exact TauCeti.SymmetricAlgebra.map_mem_homogeneousSubmodule
      (sliceLeft (W := W) φ).dualMap (hQ hq)

/-- On a nonzero tensor, the combined equations detect purity together with
vanishing of each of the two factor systems. -/
theorem vanishes_tensorEquations_iff [Fintype I] [Fintype J]
    (hP : P ⊆ TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Dual k V) 2)
    (hQ : Q ⊆ TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Dual k W) 2)
    (t : V ⊗[k] W) (ht : t ≠ 0) :
    Vanishes (tensorEquations b c P Q) t ↔
      ∃ x : V, ∃ y : W, t = x ⊗ₜ[k] y ∧ Vanishes P x ∧ Vanishes Q y :=
  vanishes_tensorEquations_iff_of_smul b c P Q
    (fun a {x} hx ↦ vanishes_smul P hP a (x := x) hx)
    (fun a {y} hy ↦ vanishes_smul Q hQ a (x := y) hy) t ht

end Tensor

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.TensorProductEquations
