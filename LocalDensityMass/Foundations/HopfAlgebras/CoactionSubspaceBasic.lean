import LocalDensityMass.Foundations.Representations.RationalQuotientRepresentation
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-! Whole coaction on the same stable subspace. Tensor exactness and injection
construct the restriction, without a subcoaction certificate. -/
noncomputable section
open Module
open scoped TensorProduct
universe u
namespace LocalDensityMass.CoactionInvariants
variable {k R V : Type u} [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup V] [Module k V] (δ : V →ₗ[k] V ⊗[k] R)
  (S : Submodule k V) (hS : Stable δ S)

/-- The subtype inclusion on entire coordinate tensors. -/
def subspaceTensor : S ⊗[k] R →ₗ[k] V ⊗[k] R := TensorProduct.map S.subtype LinearMap.id

theorem subspaceTensor_injective : Function.Injective (subspaceTensor (R := R) S) :=
  Module.Flat.rTensor_preserves_injective_linearMap (M := R) S.subtype S.subtype_injective

include hS in
/-- Whole quotient stability is exactly the tensor-range membership needed here. -/
theorem subspace_coaction_mem (v : S) : δ v ∈ LinearMap.range (subspaceTensor (R := R) S) := by
  have hv := hS v.property
  change TensorProduct.map S.mkQ LinearMap.id (δ v) = 0 at hv
  have he := _root_.rTensor_mkQ R S
  change LinearMap.ker (TensorProduct.map S.mkQ (LinearMap.id : R →ₗ[k] R)) =
    LinearMap.range (subspaceTensor (R := R) S) at he
  rw [← he]
  exact hv

/-- The stable subspace has its whole coaction,via the tensor range. -/
def subspace : S →ₗ[k] S ⊗[k] R :=
  (LinearEquiv.ofInjective (subspaceTensor (R := R) S) (subspaceTensor_injective S)).symm.toLinearMap.comp
    ((δ.comp S.subtype).codRestrict _ (subspace_coaction_mem δ S hS))

/-- Entire subtype triangle,before any scalar evaluation. -/
theorem subspace_intertwine (v : S) : subspaceTensor S (subspace δ S hS v) = δ v := by
  have h := (LinearEquiv.ofInjective (subspaceTensor (R := R) S) (subspaceTensor_injective S)).apply_symm_apply
    (⟨δ v,subspace_coaction_mem δ S hS v⟩ : LinearMap.range (subspaceTensor (R := R) S))
  exact congrArg Subtype.val h

variable {W : Type u} [AddCommGroup W] [Module k W]
  (δW : W →ₗ[k] W ⊗[k] R) (f : V →ₗ[k] W)
  (hf : ∀ v,TensorProduct.map f LinearMap.id (δ v) = δW (f v))

include hS hf in
/-- A whole coaction-intertwining map carries stable subspaces to stable images. -/
theorem stable_map : Stable δW (S.map f) := by
  intro w hw
  obtain ⟨v,hv,rfl⟩ := hw
  change TensorProduct.map (S.map f).mkQ LinearMap.id (δW (f v)) = 0
  rw [← hf]
  let q : V ⧸ S →ₗ[k] W ⧸ S.map f := S.liftQ ((S.map f).mkQ.comp f) (by
    intro x hx
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨x,hx,rfl⟩)
  have he : TensorProduct.map (S.map f).mkQ (LinearMap.id : R →ₗ[k] R) ∘ₗ
      TensorProduct.map f LinearMap.id =
      (TensorProduct.map q LinearMap.id).comp (TensorProduct.map S.mkQ LinearMap.id) := by
    ext x r
    rfl
  change ((TensorProduct.map (S.map f).mkQ LinearMap.id).comp
    (TensorProduct.map f LinearMap.id)) (δ v) = 0
  have hz := hS hv
  change TensorProduct.map S.mkQ LinearMap.id (δ v) = 0 at hz
  rw [he,LinearMap.comp_apply,hz,map_zero]
end LocalDensityMass.CoactionInvariants
