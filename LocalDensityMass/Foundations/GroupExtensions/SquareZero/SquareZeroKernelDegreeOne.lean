import LocalDensityMass.Foundations.GroupExtensions.SquareZero.SquareZeroKernelDifferentials
import LocalDensityMass.Foundations.GroupExtensions.SquareZero.SquareZeroKernelAdjoint
import LocalDensityMass.Foundations.GroupExtensions.SquareZero.SquareZeroCobarEvaluation
import LocalDensityMass.Foundations.GroupExtensions.SquareZero.SquareZeroKernelSigns

/-! The degree-one cobar differential in the affine kernel. -/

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

private theorem fibreUniversalPair :
    (fibreTensorEquiv (C := B) (D := B) J).symm.toAlgHom =
      pair (reduceFibrePoint J (first (A := A) (B := B))) (reduceFibrePoint J second) := by
  have hi : fibreAlgMap J (AlgHom.id A (B ⊗[A] B)) = AlgHom.id A₀ _ := by
    apply AlgHom.ext
    intro t
    obtain ⟨t, rfl⟩ := reduceAlg_surjective J t
    simp only [fibreAlgMap_reduce, AlgHom.id_apply]
  rw [← fibrePair, pair_first, hi, AlgHom.id_comp]

variable [Module.Flat A C]

set_option maxHeartbeats 500000 in
private theorem kernelCochainD1_pair (f₀ : Fibre J R →ₐc[A₀] Fibre J B)
    (hJ : J ^ 2 = ⊥) (f : Points A R B)
    (hf : AlgHom.mapValue (reduceAlg J) f = toConv (specialMap J f₀))
    (m : Lie ⊗[A₀] Fibre J B) (x y : Points A B C) :
    (fibreKernelTensorEquiv (R := R) (C := C) J hJ (Multiplicative.ofAdd
      ((pair (reduceFibrePoint J x) (reduceFibrePoint J y)).toLinearMap.lTensor Lie
        (squareZeroD1 J f₀ m)))).val =
      (eval f x * eval (kernelCochainEquiv1 J hJ (Multiplicative.ofAdd m)).val y * (eval f x)⁻¹) *
        (eval (kernelCochainEquiv1 J hJ (Multiplicative.ofAdd m)).val (x * y))⁻¹ *
          eval (kernelCochainEquiv1 J hJ (Multiplicative.ofAdd m)).val x := by
  unfold squareZeroD1
  rw [cobarD1_pair (K := A₀) (H := Fibre J B) (D := Fibre J C)
    (V := Lie) (coefficientComodule (J := J.Cotangent) f₀)
    (reduceFibrePoint J x) (reduceFibrePoint J y) m]
  have hact := coactionPullback_conjugation J f₀ hJ (reduceFibrePoint J x).ofConv
    y.ofConv (eval f x) (reduceFibrePoint_eval J f₀ f hf x) m
  rw [pair_eq_productMap (reduceFibrePoint J x) (reduceFibrePoint J y), reduceFibrePoint_ofConv J y]
  letI lieGroup : AddCommGroup Lie :=
    TensorProduct.addCommGroup (R := A₀)
      (M := Module.Dual A₀ (TauCeti.Bialgebra.CotangentSpace A₀ (Fibre J R)))
      (N := J.Cotangent)
  letI cochainGroup : AddCommGroup (Lie ⊗[A₀] Fibre J C) :=
    TensorProduct.addCommGroup (R := A₀) (M := Lie) (N := Fibre J C)
  let e := fibreKernelTensorEquiv (R := R) (C := C) J hJ
  rw [cochainValue_add (W := Lie ⊗[A₀] Fibre J C) (S := FibreKernel J R C) e,
    cochainValue_sub (W := Lie ⊗[A₀] Fibre J C) (S := FibreKernel J R C) e,
    ← (reduceFibrePoint J).map_mul x y,
    ← kernelEval J hJ m (x * y), ← kernelEval J hJ m x]
  exact congrArg (fun p : Points A R C => p *
    (eval (kernelCochainEquiv1 J hJ (Multiplicative.ofAdd m)).val (x * y))⁻¹ *
    eval (kernelCochainEquiv1 J hJ (Multiplicative.ofAdd m)).val x) hact

/-- Degree one of the affine kernel comparison. -/
theorem kernelCochainD1 (f₀ : Fibre J R →ₐc[A₀] Fibre J B)
    (hJ : J ^ 2 = ⊥) (f : Points A R B)
    (hf : AlgHom.mapValue (reduceAlg J) f = toConv (specialMap J f₀))
    (m : Lie ⊗[A₀] Fibre J B) :
    let x := first (A := A) (B := B)
    let y := second (A := A) (B := B)
    let F := eval f x
    let q := (kernelCochainEquiv1 J hJ (Multiplicative.ofAdd m)).val
    (kernelCochainEquiv2 J hJ (Multiplicative.ofAdd (squareZeroD1 J f₀ m))).val =
      (F * eval q y * F⁻¹) * (eval q (x * y))⁻¹ * eval q x := by
  dsimp only
  change (fibreKernelTensorEquiv J hJ (Multiplicative.ofAdd
    ((fibreTensorEquiv J).symm.toAlgHom.toLinearMap.lTensor Lie (squareZeroD1 J f₀ m)))).val = _
  rw [fibreUniversalPair]
  exact kernelCochainD1_pair J f₀ hJ f hf m first second

end
end LocalDensityMass.Foundations.ConradB35
