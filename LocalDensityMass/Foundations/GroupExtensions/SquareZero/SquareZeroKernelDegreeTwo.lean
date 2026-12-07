import LocalDensityMass.Foundations.GroupExtensions.SquareZero.SquareZeroKernelDifferentials
import LocalDensityMass.Foundations.GroupExtensions.SquareZero.SquareZeroKernelAdjoint
import LocalDensityMass.Foundations.GroupExtensions.SquareZero.SquareZeroCobarEvaluation
import LocalDensityMass.Foundations.GroupExtensions.SquareZero.SquareZeroKernelSigns

/-! The degree-two cobar differential in the affine kernel. -/

open scoped TensorProduct
open WithConv

namespace LocalDensityMass.Foundations.ConradB35

noncomputable section

attribute [local instance] fibreProductSemiring fibreProductAlgebra
  fibreTripleSemiring fibreTripleAlgebra

variable {A R B C : Type*} [CommRing A] [CommRing R] [HopfAlgebra A R]
  [CommRing B] [HopfAlgebra A B] [CommRing C] [Algebra A C]
  (J : Ideal A) [Algebra.Smooth A R] [Module.Flat A B]

local notation "A₀" => A ⧸ J
local notation "Lie" => SquareZeroCoefficient J R

variable (f₀ : Fibre J R →ₐc[A₀] Fibre J B) (hJ : J ^ 2 = ⊥)

private theorem fibreUniversalTriple :
    (fibreTripleEquiv (B := B) J).symm.toAlgHom =
      triplePair (reduceFibrePoint J (tripleFirst (A := A) (B := B)))
        (reduceFibrePoint J tripleSecond) (reduceFibrePoint J tripleThird) := by
  apply Algebra.TensorProduct.ext'
  intro a t
  obtain ⟨a, rfl⟩ := reduceAlg_surjective J a
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [TensorProduct.tmul_add, map_add, hu, hv]
  | tmul b c =>
    obtain ⟨b, rfl⟩ := reduceAlg_surjective J b
    obtain ⟨c, rfl⟩ := reduceAlg_surjective J c
    rw [AlgEquiv.coe_toAlgHom, fibreTripleEquiv_symm_reduce_tmul]
    simp only [triplePair, Algebra.TensorProduct.productMap_apply_tmul, pair,
      Algebra.TensorProduct.lift_tmul, reduceFibrePoint_ofConv, fibreAlgMap_reduce,
      ← map_mul, tripleFirst, tripleSecond, tripleThird, first, second, ofConv_toConv,
      AlgHom.comp_apply, Algebra.TensorProduct.includeLeft_apply,
      Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul,
      one_mul, mul_one, Algebra.TensorProduct.one_def]

variable [Module.Flat A C]

private theorem coactionPullback_triple (f₀ : Fibre J R →ₐc[A₀] Fibre J B)
    (m : Lie ⊗[A₀] (Fibre J B ⊗[A₀] Fibre J B)) (x y z : Points A B C) :
    coactionPullback (J := J) (f₀ := f₀) (a := (reduceFibrePoint J x).ofConv)
      (b := fibreAlgMap J (pair y z))
      ((fibreTensorEquiv J).symm.toAlgHom.toLinearMap.lTensor Lie m) =
    (triplePair (reduceFibrePoint J x) (reduceFibrePoint J y) (reduceFibrePoint J z)).toLinearMap.lTensor Lie
      ((TensorProduct.assoc A₀ Lie (Fibre J B) (Fibre J B ⊗[A₀] Fibre J B))
        ((coefficientComodule (J := J.Cotangent) f₀).coact.rTensor _ m)) := by
  unfold coactionPullback
  induction m using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul v t =>
    simp only [LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, LinearMap.comp_apply,
      LinearMap.rTensor_tmul]
    induction (coefficientComodule (J := J.Cotangent) f₀).coact v
        using TensorProduct.induction_on with
    | zero => simp
    | add u w hu hw => simp only [TensorProduct.add_tmul, map_add, hu, hw]
    | tmul u s =>
      simp only [LinearEquiv.coe_coe, TensorProduct.assoc_tmul, LinearMap.lTensor_tmul,
        AlgHom.toLinearMap_apply, triplePair, Algebra.TensorProduct.productMap_apply_tmul]
      rw [← fibrePair J y z, AlgHom.comp_apply]

set_option maxHeartbeats 600000 in
private theorem kernelCochainD2_triple (f₀ : Fibre J R →ₐc[A₀] Fibre J B)
    (hJ : J ^ 2 = ⊥) (f : Points A R B)
    (hf : AlgHom.mapValue (reduceAlg J) f = toConv (specialMap J f₀))
    (m : Lie ⊗[A₀] (Fibre J B ⊗[A₀] Fibre J B)) (x y z : Points A B C) :
    (fibreKernelTensorEquiv (R := R) (C := C) J hJ (Multiplicative.ofAdd
      ((triplePair (reduceFibrePoint J x) (reduceFibrePoint J y)
        (reduceFibrePoint J z)).toLinearMap.lTensor Lie (squareZeroD2 J f₀ m)))).val =
      let q := (kernelCochainEquiv2 J hJ (Multiplicative.ofAdd m)).val
      let F := eval f x
      (F * evalPair q y z * F⁻¹) * (evalPair q (x * y) z)⁻¹ *
        evalPair q x (y * z) * (evalPair q x y)⁻¹ := by
  dsimp only
  unfold squareZeroD2
  rw [cobarD2_triple (K := A₀) (H := Fibre J B) (D := Fibre J C)
    (V := Lie) (coefficientComodule (J := J.Cotangent) f₀)
    (reduceFibrePoint J x) (reduceFibrePoint J y) (reduceFibrePoint J z) m]
  have hact := coactionPullback_conjugation J f₀ hJ (reduceFibrePoint J x).ofConv
    (pair y z) (eval f x) (reduceFibrePoint_eval J f₀ f hf x)
    ((fibreTensorEquiv J).symm.toAlgHom.toLinearMap.lTensor Lie m)
  rw [coactionPullback_triple J f₀ m x y z] at hact
  change _ = eval f x * evalPair (kernelCochainEquiv2 J hJ (Multiplicative.ofAdd m)).val y z *
    (eval f x)⁻¹ at hact
  letI lieGroup : AddCommGroup Lie :=
    TensorProduct.addCommGroup (R := A₀)
      (M := Module.Dual A₀ (TauCeti.Bialgebra.CotangentSpace A₀ (Fibre J R)))
      (N := J.Cotangent)
  letI cochainGroup : AddCommGroup (Lie ⊗[A₀] Fibre J C) :=
    TensorProduct.addCommGroup (R := A₀) (M := Lie) (N := Fibre J C)
  let e := fibreKernelTensorEquiv (R := R) (C := C) J hJ
  rw [cochainValue_sub (W := Lie ⊗[A₀] Fibre J C) (S := FibreKernel J R C) e,
    cochainValue_add (W := Lie ⊗[A₀] Fibre J C) (S := FibreKernel J R C) e,
    cochainValue_sub (W := Lie ⊗[A₀] Fibre J C) (S := FibreKernel J R C) e, hact,
    ← (reduceFibrePoint J).map_mul x y, ← (reduceFibrePoint J).map_mul y z,
    ← kernelPair J hJ m (x * y) z, ← kernelPair J hJ m x (y * z), ← kernelPair J hJ m x y]

/-- Degree two of the affine kernel comparison. -/
theorem kernelCochainD2 (f₀ : Fibre J R →ₐc[A₀] Fibre J B)
    (hJ : J ^ 2 = ⊥) (f : Points A R B)
    (hf : AlgHom.mapValue (reduceAlg J) f = toConv (specialMap J f₀))
    (m : Lie ⊗[A₀] (Fibre J B ⊗[A₀] Fibre J B)) :
    let x := tripleFirst (A := A) (B := B)
    let y := tripleSecond (A := A) (B := B)
    let z := tripleThird (A := A) (B := B)
    let F := eval f x
    let q := (kernelCochainEquiv2 J hJ (Multiplicative.ofAdd m)).val
    (kernelCochainEquiv3 J hJ (Multiplicative.ofAdd (squareZeroD2 J f₀ m))).val =
      (F * evalPair q y z * F⁻¹) * (evalPair q (x * y) z)⁻¹ *
        evalPair q x (y * z) * (evalPair q x y)⁻¹ := by
  dsimp only
  change (fibreKernelTensorEquiv J hJ (Multiplicative.ofAdd
    ((fibreTripleEquiv J).symm.toAlgHom.toLinearMap.lTensor Lie (squareZeroD2 J f₀ m)))).val = _
  rw [fibreUniversalTriple]
  exact kernelCochainD2_triple J f₀ hJ f hf m tripleFirst tripleSecond tripleThird

end
end LocalDensityMass.Foundations.ConradB35
