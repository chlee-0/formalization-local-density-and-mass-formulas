import LocalDensityMass.Foundations.GroupExtensions.HochschildCohomology.HochschildDescentCobar
import Mathlib.RingTheory.Bialgebra.TensorProduct
import TauCeti.Algebra.Coalgebra.Comodule.BaseChange

/-! The cobar comparison in Conrad, Proposition B.2.2, in degrees zero through three.
The comparison of cochains and differentials works over any scalar extension. -/

noncomputable section

open scoped TensorProduct
open TauCeti TensorProduct.AlgebraTensorModule

namespace LocalDensityMass.Foundations.ConradB35.HochschildDescent

variable {A B : Type*} (S : Type*) [CommRing A] [CommRing B] [Bialgebra A B]
  [CommRing S] [Algebra A S]

/-- Extend the comparison in one degree by another copy of the coordinate coalgebra. -/
def extendTensor {M N : Type*} [AddCommMonoid M] [Module A M]
    [AddCommMonoid N] [Module S N] (e : S ⊗[A] M ≃ₗ[S] N) :
    S ⊗[A] (M ⊗[A] B) ≃ₗ[S] N ⊗[S] (S ⊗[A] B) :=
  (distribBaseChange A S M B).trans
    (TensorProduct.congr e (LinearEquiv.refl S (S ⊗[A] B)))

@[simp]
theorem extendTensor_tmul {M N : Type*} [AddCommMonoid M] [Module A M]
    [AddCommMonoid N] [Module S N] (e : S ⊗[A] M ≃ₗ[S] N) (s : S) (m : M) (b : B) :
    extendTensor (B := B) S e (s ⊗ₜ[A] (m ⊗ₜ[A] b)) =
      e (s ⊗ₜ[A] m) ⊗ₜ[S] ((1 : S) ⊗ₜ[A] b) := by
  simp only [extendTensor, LinearEquiv.trans_apply, distribBaseChange_tmul,
    TensorProduct.congr_tmul, LinearEquiv.refl_apply]

private theorem extendTensor_natural {M P N Q : Type*}
    [AddCommMonoid M] [Module A M] [AddCommMonoid P] [Module A P]
    [AddCommMonoid N] [Module S N] [AddCommMonoid Q] [Module S Q]
    (e : S ⊗[A] M ≃ₗ[S] N) (e' : S ⊗[A] P ≃ₗ[S] Q)
    (f : M →ₗ[A] P) (g : N →ₗ[S] Q)
    (h : (e' : S ⊗[A] P →ₗ[S] Q) ∘ₗ f.baseChange S = g ∘ₗ e.toLinearMap) :
    (extendTensor (B := B) S e').toLinearMap ∘ₗ (f.rTensor B).baseChange S =
      (g.rTensor (S ⊗[A] B)) ∘ₗ (extendTensor (B := B) S e).toLinearMap := by
  refine LinearMap.ext fun t => ?_
  induction t using TensorProduct.inductionOn with
  | add t t' ht ht' => simp only [map_add, ht, ht']
  | tmul s x =>
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
    | tmul m b =>
      have hm := LinearMap.congr_fun h (s ⊗ₜ[A] m)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.baseChange_tmul] at hm
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.baseChange_tmul,
        LinearMap.rTensor_tmul, extendTensor_tmul, hm]

private theorem extendTensor_unit {M N : Type*} [AddCommMonoid M] [Module A M]
    [AddCommMonoid N] [Module S N] (e : S ⊗[A] M ≃ₗ[S] N) :
    (extendTensor (B := B) S e).toLinearMap ∘ₗ (appendUnit A B M).baseChange S =
      appendUnit S (S ⊗[A] B) N ∘ₗ e.toLinearMap := by
  refine LinearMap.ext fun t => ?_
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul s m =>
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.baseChange_tmul,
      appendUnit, LinearMap.flip_apply, TensorProduct.mk_apply, Algebra.TensorProduct.one_def]
      using extendTensor_tmul S e s m (1 : B)

private theorem extendTensor_insert {M N : Type*} [AddCommMonoid M] [Module A M]
    [AddCommMonoid N] [Module S N] (e : S ⊗[A] M ≃ₗ[S] N)
    (s : S) (m : M) (z : B ⊗[A] B) :
    extendTensor (B := B) S (extendTensor (B := B) S e)
        (s ⊗ₜ[A] (((TensorProduct.mk A M B) m).rTensor B z)) =
      ((TensorProduct.mk S N (S ⊗[A] B)) (e (s ⊗ₜ[A] m))).rTensor (S ⊗[A] B)
        (distribBaseChange A S B B (1 ⊗ₜ[A] z)) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
  | tmul b c =>
    simp only [LinearMap.rTensor_tmul, TensorProduct.mk_apply, extendTensor_tmul,
      distribBaseChange_tmul]

private theorem extendTensor_split {M N : Type*} [AddCommMonoid M] [Module A M]
    [AddCommMonoid N] [Module S N] (e : S ⊗[A] M ≃ₗ[S] N) :
    (extendTensor (B := B) S (extendTensor (B := B) S e)).toLinearMap ∘ₗ (splitLast A B M).baseChange S =
      splitLast S (S ⊗[A] B) N ∘ₗ (extendTensor (B := B) S e).toLinearMap := by
  refine LinearMap.ext fun t => ?_
  induction t using TensorProduct.inductionOn with
  | add t t' ht ht' => simp only [map_add, ht, ht']
  | tmul s x =>
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
    | tmul m b =>
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.baseChange_tmul,
        splitLast_tmul, extendTensor_tmul, TauCeti.Coalgebra.baseChange_comul_tmul]
      exact extendTensor_insert S e s m (Coalgebra.comul (R := A) b)

variable {V : Type*} [AddCommGroup V] [Module A V] [Comodule A B V]

/-- In degree zero scalar extension already gives the required coefficient module. -/
abbrev baseChangeC0 : S ⊗[A] V ≃ₗ[S] S ⊗[A] V := LinearEquiv.refl S _

/-- The degree-one comparison of cobar cochains. -/
abbrev baseChangeC1 : S ⊗[A] C1 A B V ≃ₗ[S] C1 S (S ⊗[A] B) (S ⊗[A] V) :=
  extendTensor (A := A) (B := B) S (baseChangeC0 (A := A) (V := V) S)

/-- The degree-two comparison of cobar cochains. -/
abbrev baseChangeC2 : S ⊗[A] C2 A B V ≃ₗ[S] C2 S (S ⊗[A] B) (S ⊗[A] V) :=
  extendTensor (A := A) (B := B) S (baseChangeC1 (A := A) (B := B) (V := V) S)

/-- The degree-three comparison of cobar cochains. -/
abbrev baseChangeC3 : S ⊗[A] C3 A B V ≃ₗ[S] C3 S (S ⊗[A] B) (S ⊗[A] V) :=
  extendTensor (A := A) (B := B) S (baseChangeC2 (A := A) (B := B) (V := V) S)

private theorem baseChange_coact_comm :
    letI extendedComodule := Comodule.baseChange (R := A) (H := B) (M := V) S
    (baseChangeC1 (A := A) (B := B) (V := V) S).toLinearMap ∘ₗ
        (Comodule.coact (R := A) (C := B) (M := V)).baseChange S =
      Comodule.coact (R := S) (C := S ⊗[A] B) (M := S ⊗[A] V) ∘ₗ
        (baseChangeC0 (A := A) (V := V) S).toLinearMap := by
  letI extendedComodule := Comodule.baseChange (R := A) (H := B) (M := V) S
  refine TensorProduct.AlgebraTensorModule.ext fun s v => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply]
  change extendTensor (B := B) S (LinearEquiv.refl S (S ⊗[A] V))
      ((Comodule.coact (R := A) (C := B) (M := V)).baseChange S (s ⊗ₜ[A] v)) =
    Comodule.baseChangeCoact (R := A) (H := B) S (s ⊗ₜ[A] v)
  rw [LinearMap.baseChange_tmul, Comodule.baseChangeCoact_tmul]
  simp only [extendTensor, LinearEquiv.trans_apply, TensorProduct.congr_refl_refl,
    LinearEquiv.refl_apply]

private theorem comparison_add {M P N Q : Type*}
    [AddCommMonoid M] [Module A M] [AddCommMonoid P] [Module A P]
    [AddCommMonoid N] [Module S N] [AddCommMonoid Q] [Module S Q]
    (e : S ⊗[A] M ≃ₗ[S] N) (e' : S ⊗[A] P ≃ₗ[S] Q)
    (f f' : M →ₗ[A] P) (g g' : N →ₗ[S] Q)
    (hf : e'.toLinearMap ∘ₗ f.baseChange S = g ∘ₗ e.toLinearMap)
    (hf' : e'.toLinearMap ∘ₗ f'.baseChange S = g' ∘ₗ e.toLinearMap) :
    e'.toLinearMap ∘ₗ (f + f').baseChange S = (g + g') ∘ₗ e.toLinearMap := by
  rw [LinearMap.baseChange_add, LinearMap.comp_add, LinearMap.add_comp, hf, hf']

private theorem comparison_sub {M P N Q : Type*}
    [AddCommGroup M] [Module A M] [AddCommGroup P] [Module A P]
    [AddCommMonoid N] [Module S N] [AddCommGroup Q] [Module S Q]
    (e : S ⊗[A] M ≃ₗ[S] N) (e' : S ⊗[A] P ≃ₗ[S] Q)
    (f f' : M →ₗ[A] P) (g g' : N →ₗ[S] Q)
    (hf : e'.toLinearMap ∘ₗ f.baseChange S = g ∘ₗ e.toLinearMap)
    (hf' : e'.toLinearMap ∘ₗ f'.baseChange S = g' ∘ₗ e.toLinearMap) :
    e'.toLinearMap ∘ₗ (f - f').baseChange S = (g - g') ∘ₗ e.toLinearMap := by
  rw [LinearMap.baseChange_sub]
  refine LinearMap.ext fun t => ?_
  change e' (f.baseChange S t - f'.baseChange S t) = g (e t) - g' (e t)
  rw [map_sub]
  exact congrArg₂ (· - ·) (LinearMap.congr_fun hf t) (LinearMap.congr_fun hf' t)

private def firstFaces (R C W : Type*) [CommRing R] [CommRing C] [Bialgebra R C]
    [AddCommGroup W] [Module R W] [Comodule R C W] : C1 R C W →ₗ[R] C2 R C W := by
  letI cochainsOneGroup : AddCommGroup (C1 R C W) :=
    TensorProduct.addCommGroup (R := R) (M := W) (N := C)
  letI cochainsTwoGroup : AddCommGroup (C2 R C W) :=
    TensorProduct.addCommGroup (R := R) (M := C1 R C W) (N := C)
  exact (Comodule.coact (R := R) (C := C) (M := W)).rTensor C - splitLast R C W

/-- The degree-zero differential commutes with base change. -/
theorem baseChange_d0 :
    letI extendedComodule := Comodule.baseChange (R := A) (H := B) (M := V) S
    (baseChangeC1 (A := A) (B := B) (V := V) S).toLinearMap ∘ₗ
        (d0 (A := A) (B := B) (V := V)).baseChange S =
      d0 (A := S) (B := S ⊗[A] B) (V := S ⊗[A] V) ∘ₗ
        (baseChangeC0 (A := A) (V := V) S).toLinearMap := by
  letI extendedComodule := Comodule.baseChange (R := A) (H := B) (M := V) S
  letI sourceOneGroup : AddCommGroup (C1 A B V) :=
    TensorProduct.addCommGroup (R := A) (M := V) (N := B)
  letI targetOneGroup : AddCommGroup (C1 S (S ⊗[A] B) (S ⊗[A] V)) :=
    TensorProduct.addCommGroup (R := S) (M := S ⊗[A] V) (N := S ⊗[A] B)
  exact comparison_sub S (baseChangeC0 (A := A) (V := V) S)
    (baseChangeC1 (A := A) (B := B) (V := V) S) _ _ _ _
    (baseChange_coact_comm (B := B) (V := V) S)
    (extendTensor_unit (B := B) S (baseChangeC0 (A := A) (V := V) S))

private theorem baseChange_firstFaces :
    letI extendedComodule := Comodule.baseChange (R := A) (H := B) (M := V) S
    (baseChangeC2 (A := A) (B := B) (V := V) S).toLinearMap ∘ₗ
        (firstFaces A B V).baseChange S =
      firstFaces S (S ⊗[A] B) (S ⊗[A] V) ∘ₗ
        (baseChangeC1 (A := A) (B := B) (V := V) S).toLinearMap := by
  letI extendedComodule := Comodule.baseChange (R := A) (H := B) (M := V) S
  letI sourceOneGroup : AddCommGroup (C1 A B V) :=
    TensorProduct.addCommGroup (R := A) (M := V) (N := B)
  letI sourceTwoGroup : AddCommGroup (C2 A B V) :=
    TensorProduct.addCommGroup (R := A) (M := C1 A B V) (N := B)
  letI targetOneGroup : AddCommGroup (C1 S (S ⊗[A] B) (S ⊗[A] V)) :=
    TensorProduct.addCommGroup (R := S) (M := S ⊗[A] V) (N := S ⊗[A] B)
  letI targetTwoGroup : AddCommGroup (C2 S (S ⊗[A] B) (S ⊗[A] V)) :=
    TensorProduct.addCommGroup (R := S) (M := C1 S (S ⊗[A] B) (S ⊗[A] V)) (N := S ⊗[A] B)
  let e₀ := baseChangeC0 (A := A) (V := V) S
  let e₁ := baseChangeC1 (A := A) (B := B) (V := V) S
  exact comparison_sub S e₁ (baseChangeC2 (A := A) (B := B) (V := V) S) _ _ _ _
    (extendTensor_natural (B := B) S e₀ e₁ _ _ (baseChange_coact_comm (B := B) (V := V) S))
    (extendTensor_split (B := B) S e₀)

/-- The degree-one differential commutes with base change. -/
theorem baseChange_d1 :
    letI extendedComodule := Comodule.baseChange (R := A) (H := B) (M := V) S
    (baseChangeC2 (A := A) (B := B) (V := V) S).toLinearMap ∘ₗ
        (d1 (A := A) (B := B) (V := V)).baseChange S =
      d1 (A := S) (B := S ⊗[A] B) (V := S ⊗[A] V) ∘ₗ
        (baseChangeC1 (A := A) (B := B) (V := V) S).toLinearMap := by
  letI extendedComodule := Comodule.baseChange (R := A) (H := B) (M := V) S
  let e₁ := baseChangeC1 (A := A) (B := B) (V := V) S
  let e₂ := baseChangeC2 (A := A) (B := B) (V := V) S
  exact comparison_add S e₁ e₂ _ _ _ _ (baseChange_firstFaces (B := B) (V := V) S)
    (extendTensor_unit (B := B) S e₁)

/-- The degree-two differential commutes with base change. -/
theorem baseChange_d2 :
    letI extendedComodule := Comodule.baseChange (R := A) (H := B) (M := V) S
    (baseChangeC3 (A := A) (B := B) (V := V) S).toLinearMap ∘ₗ
        (d2 (A := A) (B := B) (V := V)).baseChange S =
      d2 (A := S) (B := S ⊗[A] B) (V := S ⊗[A] V) ∘ₗ
        (baseChangeC2 (A := A) (B := B) (V := V) S).toLinearMap := by
  letI extendedComodule := Comodule.baseChange (R := A) (H := B) (M := V) S
  letI sourceOneGroup : AddCommGroup (C1 A B V) :=
    TensorProduct.addCommGroup (R := A) (M := V) (N := B)
  letI sourceTwoGroup : AddCommGroup (C2 A B V) :=
    TensorProduct.addCommGroup (R := A) (M := C1 A B V) (N := B)
  letI sourceThreeGroup : AddCommGroup (C3 A B V) :=
    TensorProduct.addCommGroup (R := A) (M := C2 A B V) (N := B)
  letI targetOneGroup : AddCommGroup (C1 S (S ⊗[A] B) (S ⊗[A] V)) :=
    TensorProduct.addCommGroup (R := S) (M := S ⊗[A] V) (N := S ⊗[A] B)
  letI targetTwoGroup : AddCommGroup (C2 S (S ⊗[A] B) (S ⊗[A] V)) :=
    TensorProduct.addCommGroup (R := S) (M := C1 S (S ⊗[A] B) (S ⊗[A] V)) (N := S ⊗[A] B)
  letI targetThreeGroup : AddCommGroup (C3 S (S ⊗[A] B) (S ⊗[A] V)) :=
    TensorProduct.addCommGroup (R := S) (M := C2 S (S ⊗[A] B) (S ⊗[A] V)) (N := S ⊗[A] B)
  let e₁ := baseChangeC1 (A := A) (B := B) (V := V) S
  let e₂ := baseChangeC2 (A := A) (B := B) (V := V) S
  let e₃ := baseChangeC3 (A := A) (B := B) (V := V) S
  have hfirst := extendTensor_natural (B := B) S e₁ e₂ _ _
    (baseChange_firstFaces (B := B) (V := V) S)
  have hsplit := extendTensor_split (B := B) S e₁
  exact comparison_sub S e₂ e₃ _ _ _ _ (comparison_add S e₂ e₃ _ _ _ _ hfirst hsplit)
    (extendTensor_unit (B := B) S e₂)

end LocalDensityMass.Foundations.ConradB35.HochschildDescent
