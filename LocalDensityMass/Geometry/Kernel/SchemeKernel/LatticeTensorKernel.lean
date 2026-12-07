import TauCeti.LinearAlgebra.TensorProduct.Quotient
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.Module.Torsion.Free

/-! The kernel of the scalar extension of an integral lattice inclusion.
The only cancellation is in the torsion-free ambient module. -/
noncomputable section
open scoped TensorProduct Pointwise
namespace LocalDensityMass.LatticeTensorKernel
universe u
variable {A : Type u} [CommRing A] [IsDomain A]
  {N M : Type u} [AddCommGroup N] [Module A N] [AddCommGroup M] [Module A M]

/-- The whole coefficient tensor has exactly the principal scalar kernel. -/
theorem one_tmul_eq_zero_iff (c : A) (x : N) :
    (1 : A ⧸ Ideal.span {c}) ⊗ₜ[A] x = 0 ↔ ∃ y : N, c • y = x :=
  TensorProduct.one_tmul_eq_zero_iff_exists_smul_eq c x

/-- Every coefficient tensor has one integral representative. -/
theorem one_tmul_surjective (c : A) :
    Function.Surjective (fun x : N => (1 : A ⧸ Ideal.span {c}) ⊗ₜ[A] x) :=
  TensorProduct.exists_one_tmul_eq (Ideal.span {c})

private def kernelMap (f : N →ₗ[A] M) (c : A) (h : M →ₗ[A] N)
    (fh : ∀ x, f (h x) = c • x) :
    M →ₗ[A] (LinearMap.ker (f.baseChange (A ⧸ Ideal.span {c}))).restrictScalars A :=
  ((TensorProduct.mk A (A ⧸ Ideal.span {c}) N 1).comp h).codRestrict
    ((LinearMap.ker (f.baseChange (A ⧸ Ideal.span {c}))).restrictScalars A) (by
      intro x
      change (1 : A ⧸ Ideal.span {c}) ⊗ₜ[A] f (h x) = 0
      rw [fh]
      exact (one_tmul_eq_zero_iff c (c • x)).mpr ⟨x,rfl⟩)

private theorem kernelMap_ker [Module.IsTorsionFree A M]
    (f : N →ₗ[A] M) (hf : Function.Injective f) (c : A) (hc : c ≠ 0)
    (h : M →ₗ[A] N) (fh : ∀ x, f (h x) = c • x) :
    LinearMap.ker (kernelMap f c h fh) = LinearMap.range f := by
  ext x
  change kernelMap f c h fh x = 0 ↔ ∃ y, f y = x
  constructor
  · intro hx
    have hz : (1 : A ⧸ Ideal.span {c}) ⊗ₜ[A] h x = 0 := congrArg Subtype.val hx
    obtain ⟨y,hy⟩ := (one_tmul_eq_zero_iff c (h x)).mp hz
    refine ⟨y,smul_right_injective M hc ?_⟩
    calc
      c • f y = f (c • y) := (f.map_smul c y).symm
      _ = f (h x) := congrArg f hy
      _ = c • x := fh x
  · rintro ⟨y,rfl⟩
    apply Subtype.ext
    change (1 : A ⧸ Ideal.span {c}) ⊗ₜ[A] h (f y) = 0
    apply (one_tmul_eq_zero_iff c (h (f y))).mpr
    refine ⟨y,hf ?_⟩
    rw [map_smul,fh]

private theorem kernelMap_surjective (f : N →ₗ[A] M) (hf : Function.Injective f)
    (c : A) (h : M →ₗ[A] N) (fh : ∀ x, f (h x) = c • x) :
    Function.Surjective (kernelMap f c h fh) := by
  intro z
  obtain ⟨y,hy⟩ := one_tmul_surjective c (z : (A ⧸ Ideal.span {c}) ⊗[A] N)
  change (1 : A ⧸ Ideal.span {c}) ⊗ₜ[A] y = (z : (A ⧸ Ideal.span {c}) ⊗[A] N) at hy
  have hz : (1 : A ⧸ Ideal.span {c}) ⊗ₜ[A] f y = 0 := by
    have hz := z.property
    change f.baseChange (A ⧸ Ideal.span {c}) (z : (A ⧸ Ideal.span {c}) ⊗[A] N) = 0 at hz
    rw [←hy] at hz
    exact hz
  obtain ⟨x,hx⟩ := (one_tmul_eq_zero_iff c (f y)).mp hz
  refine ⟨x,Subtype.ext ?_⟩
  have hh : h x = y := hf ((fh x).trans hx)
  change (1 : A ⧸ Ideal.span {c}) ⊗ₜ[A] h x = (z : (A ⧸ Ideal.span {c}) ⊗[A] N)
  rw [hh]
  exact hy

/-- A genuine integral lower map identifies the entire tensor kernel.
No exactness or cancellation is assumed in the coefficient quotient. -/
def equiv [Module.IsTorsionFree A M] (f : N →ₗ[A] M) (hf : Function.Injective f)
    (c : A) (hc : c ≠ 0) (h : M →ₗ[A] N) (fh : ∀ x, f (h x) = c • x) :
    (M ⧸ LinearMap.range f) ≃ₗ[A]
      (LinearMap.ker (f.baseChange (A ⧸ Ideal.span {c}))).restrictScalars A := by
  let K := (LinearMap.ker (f.baseChange (A ⧸ Ideal.span {c}))).restrictScalars A
  let k : M →ₗ[A] K := kernelMap f c h fh
  have hk : LinearMap.ker k = LinearMap.range f := kernelMap_ker f hf c hc h fh
  let g : (M ⧸ LinearMap.range f) →ₗ[A] K := (LinearMap.range f).liftQ (R₂ := A) (M₂ := K) (τ₁₂ := RingHom.id A) k hk.ge
  have hi : Function.Injective g := by
    rintro ⟨x⟩ ⟨y⟩ hxy
    change k x = k y at hxy
    apply (Submodule.Quotient.eq (LinearMap.range f)).mpr
    rw [← hk]
    change k (x-y) = 0
    rw [map_sub, hxy, sub_self]
  have hs : Function.Surjective g := by
    intro z
    obtain ⟨x,hx⟩ := kernelMap_surjective f hf c h fh z
    exact ⟨Submodule.Quotient.mk x,hx⟩
  exact LinearEquiv.ofBijective g ⟨hi,hs⟩


/-- The isomorphism uses the literal integral lower map, not a substituted kernel. -/
theorem equiv_mk [Module.IsTorsionFree A M] (f : N →ₗ[A] M) (hf : Function.Injective f)
    (c : A) (hc : c ≠ 0) (h : M →ₗ[A] N) (fh : ∀ x, f (h x) = c • x) (x : M) :
    (equiv f hf c hc h fh (Submodule.Quotient.mk x) :
      (A ⧸ Ideal.span {c}) ⊗[A] N) = 1 ⊗ₜ[A] h x := rfl
end LocalDensityMass.LatticeTensorKernel
