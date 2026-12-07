import LocalDensityMass.Foundations.GroupExtensions.HochschildCohomology.HochschildDescentCobar
import Mathlib.Algebra.Exact.Basic
import Mathlib.RingTheory.Bialgebra.Equiv
import TauCeti.Algebra.Coalgebra.Comodule.Corestrict

/-! The cochain isomorphism induced by a coordinate-ring isomorphism in
Conrad, Remark B.2.4. -/

noncomputable section

open scoped TensorProduct
open TauCeti

namespace LocalDensityMass.Foundations.ConradB35.HochschildDescent

variable {A B D : Type*} [CommRing A] [CommRing B] [Bialgebra A B]
  [CommRing D] [Bialgebra A D]

private abbrev extendIso {M N : Type*} [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] (e : B ≃ₐc[A] D) (j : M ≃ₗ[A] N) :=
  TensorProduct.congr j e.toCoalgEquiv.toLinearEquiv

private theorem extendIso_natural {M N P Q : Type*}
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    [AddCommGroup P] [Module A P] [AddCommGroup Q] [Module A Q]
    (e : B ≃ₐc[A] D) (j : M ≃ₗ[A] N) (j' : P ≃ₗ[A] Q) (f : M →ₗ[A] P)
    (g : N →ₗ[A] Q) (h : j'.toLinearMap ∘ₗ f = g ∘ₗ j.toLinearMap) :
    (extendIso e j').toLinearMap ∘ₗ f.rTensor B =
      g.rTensor D ∘ₗ (extendIso e j).toLinearMap := by
  refine TensorProduct.ext' fun m b => ?_
  have hm : j' (f m) = g (j m) := LinearMap.congr_fun h m
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.rTensor_tmul,
    extendIso, TensorProduct.congr_tmul, hm]

private theorem extendIso_unit {M N : Type*} [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] (e : B ≃ₐc[A] D) (j : M ≃ₗ[A] N) :
    (extendIso e j).toLinearMap ∘ₗ appendUnit A B M =
      appendUnit A D N ∘ₗ j.toLinearMap := by
  refine LinearMap.ext fun m => ?_
  change extendIso e j (m ⊗ₜ[A] (1 : B)) = j m ⊗ₜ[A] (1 : D)
  rw [extendIso, TensorProduct.congr_tmul]
  change j m ⊗ₜ[A] e (1 : B) = _
  rw [map_one]

private theorem extendIso_insert {M N : Type*} [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] (e : B ≃ₐc[A] D) (j : M ≃ₗ[A] N)
    (m : M) (z : B ⊗[A] B) :
    extendIso e (extendIso e j) (((TensorProduct.mk A M B) m).rTensor B z) =
      ((TensorProduct.mk A N D) (j m)).rTensor D
        (TensorProduct.map e.toCoalgEquiv.toLinearEquiv.toLinearMap
          e.toCoalgEquiv.toLinearEquiv.toLinearMap z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b c =>
    simp only [LinearMap.rTensor_tmul, TensorProduct.mk_apply, extendIso,
      TensorProduct.congr_tmul, TensorProduct.map_tmul, LinearEquiv.coe_coe] <;> rfl

private theorem extendIso_split {M N : Type*} [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] (e : B ≃ₐc[A] D) (j : M ≃ₗ[A] N) :
    (extendIso e (extendIso e j)).toLinearMap ∘ₗ splitLast A B M =
      splitLast A D N ∘ₗ (extendIso e j).toLinearMap := by
  refine TensorProduct.ext' fun m b => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, splitLast_tmul]
  rw [extendIso_insert, extendIso, TensorProduct.congr_tmul, splitLast_tmul]
  have hcomul :
      TensorProduct.map e.toCoalgEquiv.toLinearEquiv.toLinearMap
        e.toCoalgEquiv.toLinearEquiv.toLinearMap (Coalgebra.comul (R := A) b) =
          Coalgebra.comul (R := A) (e.toCoalgEquiv.toLinearEquiv b) :=
    CoalgHomClass.map_comp_comul_apply e.toCoalgEquiv b
  rw [hcomul]

variable {V : Type*} [AddCommGroup V] [Module A V] [Comodule A B V]

private abbrev isoC1 (e : B ≃ₐc[A] D) := extendIso e (LinearEquiv.refl A V)
private abbrev isoC2 (e : B ≃ₐc[A] D) := extendIso e (isoC1 (V := V) e)
private abbrev isoC3 (e : B ≃ₐc[A] D) := extendIso e (isoC2 (V := V) e)

private theorem iso_coact_comm (e : B ≃ₐc[A] D) :
    letI transportedComodule := Comodule.Corestrict (M := V) e.toBialgHom.toCoalgHom
    (isoC1 (V := V) e).toLinearMap ∘ₗ Comodule.coact (R := A) (C := B) (M := V) =
      Comodule.coact (R := A) (C := D) (M := V) ∘ₗ (LinearEquiv.refl A V).toLinearMap := by
  letI transportedComodule := Comodule.Corestrict (M := V) e.toBialgHom.toCoalgHom
  exact LinearMap.ext fun _ => rfl

private theorem iso_d0 (e : B ≃ₐc[A] D) :
    letI transportedComodule := Comodule.Corestrict (M := V) e.toBialgHom.toCoalgHom
    (isoC1 e).toLinearMap ∘ₗ d0 (A := A) (B := B) (V := V) =
      d0 (A := A) (B := D) (V := V) ∘ₗ (LinearEquiv.refl A V).toLinearMap := by
  letI transportedComodule := Comodule.Corestrict (M := V) e.toBialgHom.toCoalgHom
  simp only [d0, LinearMap.comp_sub, LinearMap.sub_comp, iso_coact_comm e, extendIso_unit]

private theorem iso_firstFaces (e : B ≃ₐc[A] D) :
    letI transportedComodule := Comodule.Corestrict (M := V) e.toBialgHom.toCoalgHom
    (isoC2 e).toLinearMap ∘ₗ ((Comodule.coact (R := A) (C := B) (M := V)).rTensor B -
        splitLast A B V) =
      ((Comodule.coact (R := A) (C := D) (M := V)).rTensor D -
        splitLast A D V) ∘ₗ (isoC1 (V := V) e).toLinearMap := by
  letI transportedComodule := Comodule.Corestrict (M := V) e.toBialgHom.toCoalgHom
  simp only [LinearMap.comp_sub, LinearMap.sub_comp,
    extendIso_natural e _ _ _ _ (iso_coact_comm (V := V) e), extendIso_split]

private theorem iso_d1 (e : B ≃ₐc[A] D) :
    letI transportedComodule := Comodule.Corestrict (M := V) e.toBialgHom.toCoalgHom
    (isoC2 e).toLinearMap ∘ₗ d1 (A := A) (B := B) (V := V) =
      d1 (A := A) (B := D) (V := V) ∘ₗ (isoC1 e).toLinearMap := by
  letI transportedComodule := Comodule.Corestrict (M := V) e.toBialgHom.toCoalgHom
  simp only [d1, LinearMap.comp_add, LinearMap.add_comp, iso_firstFaces e, extendIso_unit]

private theorem iso_d2 (e : B ≃ₐc[A] D) :
    letI transportedComodule := Comodule.Corestrict (M := V) e.toBialgHom.toCoalgHom
    (isoC3 e).toLinearMap ∘ₗ d2 (A := A) (B := B) (V := V) =
      d2 (A := A) (B := D) (V := V) ∘ₗ (isoC2 e).toLinearMap := by
  letI transportedComodule := Comodule.Corestrict (M := V) e.toBialgHom.toCoalgHom
  let firstB : C1 A B V →ₗ[A] C2 A B V :=
    (Comodule.coact (R := A) (C := B) (M := V)).rTensor B - splitLast A B V
  let firstD : C1 A D V →ₗ[A] C2 A D V :=
    (Comodule.coact (R := A) (C := D) (M := V)).rTensor D - splitLast A D V
  have hfirst := extendIso_natural e (isoC1 (V := V) e) (isoC2 (V := V) e)
    firstB firstD (iso_firstFaces (V := V) e)
  have hsplit := extendIso_split e (isoC1 (V := V) e)
  have hunit := extendIso_unit e (isoC2 (V := V) e)
  refine LinearMap.ext fun z => ?_
  letI cochainsThreeGroupB : AddCommGroup (C3 A B V) :=
    TensorProduct.addCommGroup (R := A) (M := C2 A B V) (N := B)
  letI cochainsThreeGroupD : AddCommGroup (C3 A D V) :=
    TensorProduct.addCommGroup (R := A) (M := C2 A D V) (N := D)
  change isoC3 e ((firstB.rTensor B z + splitLast A B (C1 A B V) z) -
      appendUnit A B (C2 A B V) z) =
    (firstD.rTensor D (isoC2 e z) + splitLast A D (C1 A D V) (isoC2 e z)) -
      appendUnit A D (C2 A D V) (isoC2 e z)
  rw [map_sub, map_add]
  exact congrArg₂ (· - ·)
    (congrArg₂ (· + ·) (LinearMap.congr_fun hfirst z) (LinearMap.congr_fun hsplit z))
    (LinearMap.congr_fun hunit z)

/-- A bialgebra isomorphism transports degree-one and degree-two exactness of the cobar complex. -/
theorem exact_iff_of_bialgEquiv (e : B ≃ₐc[A] D) :
    letI transportedComodule := Comodule.Corestrict (M := V) e.toBialgHom.toCoalgHom
    (Function.Exact (d0 (A := A) (B := B) (V := V)) d1 ∧
      Function.Exact (d1 (A := A) (B := B) (V := V)) d2) ↔
    (Function.Exact (d0 (A := A) (B := D) (V := V)) d1 ∧
      Function.Exact (d1 (A := A) (B := D) (V := V)) d2) := by
  letI transportedComodule := Comodule.Corestrict (M := V) e.toBialgHom.toCoalgHom
  exact and_congr
    (Function.Exact.iff_of_ladder_linearEquiv (iso_d0 (V := V) e).symm
      (iso_d1 (V := V) e).symm).symm
    (Function.Exact.iff_of_ladder_linearEquiv (iso_d1 (V := V) e).symm
      (iso_d2 (V := V) e).symm).symm

end LocalDensityMass.Foundations.ConradB35.HochschildDescent
