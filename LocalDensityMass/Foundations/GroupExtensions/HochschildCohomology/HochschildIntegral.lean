import LocalDensityMass.Foundations.GroupExtensions.HochschildCohomology.Hochschild
import Mathlib.Tactic.Abel

/-!
# Contracting the Hochschild complex with a normalized integral

For Conrad, Remark B.2.4 (p. 285), this gives explicit primitives in degrees
one and two. The homotopy on degree `n` applies `λ` to the last factor with
sign `(-1)^n`. Here `tensorComponent` uses the same right tensor unitor as the
comodule formulation.
-/

noncomputable section

open scoped TensorProduct
open TauCeti
open LinearMap (tensorComponent)

namespace LocalDensityMass.Foundations.ConradB35.Hochschild

universe u v w x

variable {A : Type u} {B : Type v} {V : Type w} {W : Type x}
variable [CommRing A] [CommRing B] [Bialgebra A B]
variable [AddCommGroup V] [Module A V] [AddCommGroup W] [Module A W]

private theorem contract_rTensor (integral : B →ₗ[A] A) (f : V →ₗ[A] W) :
    (tensorComponent integral).comp (f.rTensor B) = f.comp (tensorComponent integral) := by
  refine TensorProduct.ext' fun v b => ?_
  simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul,
    LinearMap.tensorComponent_tmul, map_smul]

private theorem contract_appendUnit (L : NormalizedLeftIntegral A B) :
    (tensorComponent L.toLinearMap).comp (appendUnit A B V) = LinearMap.id := by
  exact LinearMap.ext fun v => by
    simp only [LinearMap.comp_apply, appendUnit_apply, LinearMap.tensorComponent_tmul,
      L.map_one, one_smul, LinearMap.id_apply]

private theorem contract_splitLast (L : NormalizedLeftIntegral A B) :
    (tensorComponent L.toLinearMap).comp (splitLast A B V) =
      (appendUnit A B V).comp (tensorComponent L.toLinearMap) := by
  refine TensorProduct.ext' fun v b => ?_
  simp only [LinearMap.comp_apply, splitLast, LinearEquiv.coe_coe, LinearMap.lTensor_tmul,
    LinearMap.tensorComponent_assoc_symm, L.leftInvariant, TensorProduct.smul_tmul,
    LinearMap.tensorComponent_tmul, appendUnit_apply]

variable [Comodule A B V]

/-- `d⁰ ∘ (-T₁) + T₂ ∘ d¹ = id`, where `Tₙ` integrates the last factor. -/
theorem contractingHomotopyOne (L : NormalizedLeftIntegral A B) :
    (d0 (A := A) (B := B) (V := V)).comp (-tensorComponent L.toLinearMap) +
      (tensorComponent L.toLinearMap).comp d1 = LinearMap.id := by
  simp only [d0, d1, LinearMap.comp_neg, LinearMap.comp_add, LinearMap.comp_sub,
    LinearMap.sub_comp, contract_rTensor, contract_splitLast, contract_appendUnit]
  abel

/-- `d¹ ∘ T₂ + (-T₃) ∘ d² = id`, where `Tₙ` integrates the last factor. -/
theorem contractingHomotopyTwo (L : NormalizedLeftIntegral A B) :
    (d1 (A := A) (B := B) (V := V)).comp (tensorComponent L.toLinearMap) +
      (-tensorComponent L.toLinearMap).comp d2 = LinearMap.id := by
  letI cochainsOneGroup : AddCommGroup (C1 A B V) :=
    TensorProduct.addCommGroup (R := A) (M := V) (N := B)
  letI cochainsTwoGroup : AddCommGroup (C2 A B V) :=
    TensorProduct.addCommGroup (R := A) (M := C1 A B V) (N := B)
  letI cochainsThreeGroup : AddCommGroup (C3 A B V) :=
    TensorProduct.addCommGroup (R := A) (M := C2 A B V) (N := B)
  simp only [d1, d2, LinearMap.neg_comp, LinearMap.rTensor_sub, LinearMap.comp_add,
    LinearMap.comp_sub, LinearMap.add_comp, LinearMap.sub_comp, contract_rTensor,
    contract_splitLast, contract_appendUnit]
  abel

/-- Every 1-cocycle is a coboundary, with primitive `-(id ⊗ λ)(z)`. -/
theorem oneCocycle_isCoboundary (L : NormalizedLeftIntegral A B)
    (z : C1 A B V) (hz : d1 z = 0) :
    ∃ v : V, d0 (A := A) (B := B) (V := V) v = z := by
  refine ⟨-tensorComponent L.toLinearMap z, ?_⟩
  have h := LinearMap.congr_fun (contractingHomotopyOne (V := V) L) z
  simpa only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.neg_apply, hz,
    map_zero, add_zero, LinearMap.id_apply] using h

/-- Every 2-cocycle is a coboundary, with primitive `(id ⊗ λ)(z)`. -/
theorem twoCocycle_isCoboundary (L : NormalizedLeftIntegral A B)
    (z : C2 A B V) (hz : d2 z = 0) : ∃ y : C1 A B V, d1 y = z := by
  refine ⟨tensorComponent L.toLinearMap z, ?_⟩
  have h := LinearMap.congr_fun (contractingHomotopyTwo (V := V) L) z
  simpa only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.neg_apply, hz,
    map_zero, neg_zero, add_zero, LinearMap.id_apply] using h

end LocalDensityMass.Foundations.ConradB35.Hochschild
