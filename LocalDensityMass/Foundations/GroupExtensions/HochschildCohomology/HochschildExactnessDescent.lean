import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.Tactic.Choose

/-! Reflection of cobar exactness in Conrad, Proposition B.2.2 and Remark B.2.4. -/

noncomputable section

open scoped TensorProduct

namespace LocalDensityMass.Foundations.ConradB35.HochschildDescent

variable {A : Type*} [CommRing A]
variable {M N P : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
  [Module A M] [Module A N] [Module A P]

/-- Reflection of the existence of a preimage for an individual cochain. Apply
exactness after tensoring to the differential and its cokernel projection, then
use injectivity of scalar extension on the cokernel to recover the preimage. -/
theorem preimage_of_faithfullyFlat_baseChange (S : Type*) [CommRing S] [Algebra A S]
    [Module.FaithfullyFlat A S] (f : M →ₗ[A] N) (z : N)
    (hz : ∃ y, f.baseChange S y = (1 : S) ⊗ₜ[A] z) :
    ∃ y, f y = z := by
  let q := (LinearMap.range f).mkQ
  have he := Module.Flat.lTensor_exact S (LinearMap.exact_map_mkQ_range f)
  change Function.Exact (f.lTensor S) (q.lTensor S) at he
  have hq : q.lTensor S ((1 : S) ⊗ₜ[A] z) = 0 := (he _).2 hz
  have hmap : q z = 0 := by
    apply Module.FaithfullyFlat.tensorProduct_mk_injective (A := A) (B := S)
      (N ⧸ LinearMap.range f)
    simpa only [TensorProduct.mk_apply, TensorProduct.tmul_zero, LinearMap.lTensor_tmul] using hq
  exact (LinearMap.exact_map_mkQ_range f z).1 hmap

private abbrev mapFamily {ι : Type*} (S : ι → Type*) [∀ i, AddCommGroup (S i)]
    [∀ i, Module A (S i)] (f : M →ₗ[A] N) :
    (∀ i, S i ⊗[A] M) →ₗ[A] (∀ i, S i ⊗[A] N) :=
  LinearMap.pi fun i => (f.lTensor (S i)) ∘ₗ LinearMap.proj i

private theorem piLeft_tmul {ι : Type*} (S : ι → Type*) [∀ i, AddCommGroup (S i)]
    [∀ i, Module A (S i)] [Fintype ι] [DecidableEq ι] (s : ∀ i, S i) (m : M) (i : ι) :
    TensorProduct.piLeft A M S (s ⊗ₜ[A] m) i = s i ⊗ₜ[A] m := by
  simp only [TensorProduct.piLeft, LinearEquiv.trans_apply, TensorProduct.comm_tmul,
    TensorProduct.piRight_apply, TensorProduct.piRightHom_tmul, LinearEquiv.piCongrRight_apply]

private theorem piLeft_natural {ι : Type*} (S : ι → Type*) [∀ i, AddCommGroup (S i)]
    [∀ i, Module A (S i)] [Fintype ι] [DecidableEq ι] (f : M →ₗ[A] N) :
    mapFamily S f ∘ₗ (TensorProduct.piLeft A M S).toLinearMap =
      (TensorProduct.piLeft A N S).toLinearMap ∘ₗ f.lTensor (∀ i, S i) := by
  refine TensorProduct.ext' fun s m => funext fun i => ?_
  simp only [LinearMap.comp_apply, LinearMap.pi_apply, LinearMap.proj_apply, LinearEquiv.coe_coe,
    LinearMap.lTensor_tmul, piLeft_tmul]

private theorem exact_mapFamily {ι : Type*} (S : ι → Type*) [∀ i, AddCommGroup (S i)]
    [∀ i, Module A (S i)] (f : M →ₗ[A] N) (g : N →ₗ[A] P)
    (h : ∀ i, Function.Exact (f.lTensor (S i)) (g.lTensor (S i))) :
    Function.Exact (mapFamily S f) (mapFamily S g) := by
  classical
  intro x
  constructor
  · intro hx
    have hi (i : ι) : (g.lTensor (S i)) (x i) = 0 := congrFun hx i
    choose y hy using fun i => (h i (x i)).1 (hi i)
    exact ⟨y, funext hy⟩
  · rintro ⟨y, rfl⟩
    exact funext fun i => (h i _).2 ⟨y i, rfl⟩

/-- Exactness descends from a finite family whose product is faithfully flat. -/
theorem exact_of_faithfullyFlat_pi {ι : Type*} [Finite ι] (S : ι → Type*)
    [∀ i, AddCommGroup (S i)] [∀ i, Module A (S i)] [Module.FaithfullyFlat A (∀ i, S i)]
    (f : M →ₗ[A] N) (g : N →ₗ[A] P)
    (h : ∀ i, Function.Exact (f.lTensor (S i)) (g.lTensor (S i))) :
    Function.Exact f g := by
  classical
  letI finiteIndex := Fintype.ofFinite ι
  apply (Module.FaithfullyFlat.lTensor_exact_iff_exact A (∀ i, S i) f g).mp
  exact (Function.Exact.iff_of_ladder_linearEquiv (piLeft_natural S f) (piLeft_natural S g)).mp
    (exact_mapFamily S f g h)

end LocalDensityMass.Foundations.ConradB35.HochschildDescent
