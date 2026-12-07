import LocalDensityMass.Foundations.GroupExtensions.HochschildCohomology.Hochschild
import Mathlib.Tactic.Abel

/-! The low-degree coface cancellations in Conrad's Hochschild complex. -/

noncomputable section

open scoped TensorProduct
open TauCeti

namespace LocalDensityMass.Foundations.ConradB35.Hochschild

universe u v w x

variable {A : Type u} {B : Type v} {V : Type w} {W : Type x}
variable [CommRing A] [CommRing B] [Bialgebra A B]
variable [AddCommGroup V] [Module A V] [AddCommGroup W] [Module A W]

private theorem splitLast_tmul (v : V) (b : B) :
    splitLast A B V (v ⊗ₜ[A] b) =
      ((TensorProduct.mk A V B) v).rTensor B (Coalgebra.comul (R := A) b) := by
  let f : B ⊗[A] B →ₗ[A] C2 A B V :=
    (TensorProduct.assoc A V B B).symm.toLinearMap ∘ₗ
      (TensorProduct.mk A V (B ⊗[A] B)) v
  have hf : f = ((TensorProduct.mk A V B) v).rTensor B :=
    TensorProduct.ext' fun _ _ => rfl
  exact LinearMap.congr_fun hf (Coalgebra.comul (R := A) b)

private theorem splitLast_natural (f : V →ₗ[A] W) :
    ((f.rTensor B).rTensor B) ∘ₗ splitLast A B V =
      splitLast A B W ∘ₗ f.rTensor B := by
  refine TensorProduct.ext' fun v b => ?_
  have h : f.rTensor B ∘ₗ (TensorProduct.mk A V B) v = (TensorProduct.mk A W B) (f v) := by
    exact LinearMap.ext fun c => by
      simp only [LinearMap.comp_apply, TensorProduct.mk_apply, LinearMap.rTensor_tmul]
  simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul, splitLast_tmul,
    ← LinearMap.rTensor_comp_apply, h]

private theorem splitLast_comp_splitLast :
    (splitLast A B V).rTensor B ∘ₗ splitLast A B V =
      splitLast A B (C1 A B V) ∘ₗ splitLast A B V := by
  refine TensorProduct.ext' fun v b => ?_
  let insert : B ⊗[A] B →ₗ[A] C2 A B V := ((TensorProduct.mk A V B) v).rTensor B
  have hfirst : (splitLast A B V).rTensor B ∘ₗ insert =
      insert.rTensor B ∘ₗ (Coalgebra.comul (R := A) (A := B)).rTensor B := by
    refine TensorProduct.ext' fun c e => ?_
    simp only [insert, LinearMap.comp_apply, LinearMap.rTensor_tmul,
      TensorProduct.mk_apply, splitLast_tmul]
  simp only [LinearMap.comp_apply, splitLast_tmul]
  change ((splitLast A B V).rTensor B ∘ₗ insert) (Coalgebra.comul (R := A) b) =
    (splitLast A B (C1 A B V) ∘ₗ insert) (Coalgebra.comul (R := A) b)
  rw [hfirst, ← splitLast_natural (B := B) ((TensorProduct.mk A V B) v)]
  simp only [insert, LinearMap.comp_apply, splitLast, LinearEquiv.coe_coe,
    Coalgebra.coassoc_symm_apply]

private theorem rTensor_comp_appendUnit (f : V →ₗ[A] W) :
    f.rTensor B ∘ₗ appendUnit A B V = appendUnit A B W ∘ₗ f := by
  ext v
  simp

private theorem splitLast_comp_appendUnit :
    splitLast A B V ∘ₗ appendUnit A B V =
      appendUnit A B (C1 A B V) ∘ₗ appendUnit A B V := by
  ext v
  simp only [LinearMap.comp_apply, appendUnit_apply, splitLast_tmul, Bialgebra.comul_one,
    Algebra.TensorProduct.one_def, LinearMap.rTensor_tmul, TensorProduct.mk_apply]

variable [Comodule A B V]

private theorem coact_twice :
    (Comodule.coact (R := A) (C := B) (M := V)).rTensor B ∘ₗ Comodule.coact =
      splitLast A B V ∘ₗ Comodule.coact := by
  refine LinearMap.ext fun v => (TensorProduct.assoc A V B B).injective ?_
  simpa only [LinearMap.comp_apply, splitLast, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply] using (Comodule.coassoc_apply (R := A) (C := B) v)

private theorem coact_twice_rTensor :
    ((Comodule.coact (R := A) (C := B) (M := V)).rTensor B).rTensor B ∘ₗ
        (Comodule.coact (R := A) (C := B) (M := V)).rTensor B =
      (splitLast A B V).rTensor B ∘ₗ (Comodule.coact (R := A) (C := B) (M := V)).rTensor B := by
  simpa only [LinearMap.rTensor_comp] using
    congrArg (LinearMap.rTensor B) (coact_twice (A := A) (B := B) (V := V))

/-- Every degree-one coboundary is a cocycle. -/
theorem d1_comp_d0 : (d1 (A := A) (B := B) (V := V)).comp d0 = 0 := by
  simp only [d0, d1, LinearMap.add_comp, LinearMap.sub_comp, LinearMap.comp_sub,
    coact_twice, rTensor_comp_appendUnit, splitLast_comp_appendUnit]
  abel

/-- Every degree-two coboundary is a cocycle. -/
theorem d2_comp_d1 : (d2 (A := A) (B := B) (V := V)).comp d1 = 0 := by
  letI cochainsOneGroup : AddCommGroup (C1 A B V) :=
    TensorProduct.addCommGroup (R := A) (M := V) (N := B)
  letI cochainsTwoGroup : AddCommGroup (C2 A B V) :=
    TensorProduct.addCommGroup (R := A) (M := C1 A B V) (N := B)
  letI cochainsThreeGroup : AddCommGroup (C3 A B V) :=
    TensorProduct.addCommGroup (R := A) (M := C2 A B V) (N := B)
  simp only [d1, d2, LinearMap.rTensor_sub, LinearMap.add_comp, LinearMap.sub_comp,
    LinearMap.comp_add, LinearMap.comp_sub, coact_twice_rTensor, splitLast_natural,
    splitLast_comp_splitLast, rTensor_comp_appendUnit, splitLast_comp_appendUnit]
  abel

end LocalDensityMass.Foundations.ConradB35.Hochschild
