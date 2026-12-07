import LocalDensityMass.Foundations.GroupExtensions.SquareZero.SquareZeroKernelPowers
import LocalDensityMass.Foundations.GroupExtensions.SquareZero.SquareZeroKernelNaturality

/-! Specialization and pullback of affine kernel cochains. -/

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
local notation "M" => SquareZeroCoefficient J R

variable (f₀ : Fibre J R →ₐc[A₀] Fibre J B) (hJ : J ^ 2 = ⊥)

theorem reduceFibrePoint_eval (f₀ : Fibre J R →ₐc[A₀] Fibre J B) (f : Points A R B)
    (hf : AlgHom.mapValue (reduceAlg J) f = toConv (specialMap J f₀)) (x : Points A B C) :
    (reduceFibrePoint J (eval f x)).ofConv = (reduceFibrePoint J x).ofConv.comp f₀.toAlgHom := by
  apply AlgHom.ext
  intro r
  obtain ⟨r, rfl⟩ := reduceAlg_surjective J r
  have h := congrArg (fun q : Points A R (Fibre J B) => q.ofConv r) hf
  change reduceAlg J (f.ofConv r) = f₀.toAlgHom (reduceAlg J r) at h
  simp only [reduceFibrePoint_ofConv, fibreAlgMap_reduce, AlgHom.comp_apply]
  rw [← h, fibreAlgMap_reduce] <;> rfl

theorem fibrePair (x y : Points A B C) :
    (fibreAlgMap J (pair x y)).comp (fibreTensorEquiv J).symm.toAlgHom =
      pair (reduceFibrePoint J x) (reduceFibrePoint J y) := by
  have h (z : Points A B C) : toConv (fibreAlgMap J z.ofConv) = reduceFibrePoint J z :=
    ofConv_injective (reduceFibrePoint_ofConv J z).symm
  simpa only [h] using fibreAlgMap_pair J x y

variable [Module.Flat A C]

theorem kernelPair (m : M ⊗[A₀] (Fibre J B ⊗[A₀] Fibre J B)) (x y : Points A B C) :
    evalPair (kernelCochainEquiv2 J hJ (Multiplicative.ofAdd m)).val x y =
      (fibreKernelTensorEquiv J hJ (Multiplicative.ofAdd
        ((pair (reduceFibrePoint J x) (reduceFibrePoint J y)).toLinearMap.lTensor M m))).val := by
  unfold evalPair
  change AlgHom.mapValue (pair x y) (fibreKernelTensorEquiv J hJ (Multiplicative.ofAdd
    ((fibreTensorEquiv J).symm.toLinearEquiv.lTensor M m))).val = _
  rw [← fibreKernelTensorEquiv_natural J hJ]
  let u := (fibreTensorEquiv (C := B) (D := B) J).symm.toAlgHom.toLinearMap
  let v := (fibreAlgMap J (pair x y)).toLinearMap
  change (fibreKernelTensorEquiv J hJ
    (Multiplicative.ofAdd (v.lTensor M (u.lTensor M m)))).val = _
  have he : v.comp u = (pair (reduceFibrePoint J x) (reduceFibrePoint J y)).toLinearMap :=
    congrArg AlgHom.toLinearMap (fibrePair J x y)
  rw [← LinearMap.lTensor_comp_apply, he]

theorem kernelEval (m : M ⊗[A₀] Fibre J B) (x : Points A B C) :
    eval (kernelCochainEquiv1 J hJ (Multiplicative.ofAdd m)).val x =
      (fibreKernelTensorEquiv J hJ (Multiplicative.ofAdd
        ((reduceFibrePoint J x).ofConv.toLinearMap.lTensor M m))).val := by
  rw [reduceFibrePoint_ofConv]
  exact (fibreKernelTensorEquiv_natural J hJ x.ofConv m).symm

end
end LocalDensityMass.Foundations.ConradB35
