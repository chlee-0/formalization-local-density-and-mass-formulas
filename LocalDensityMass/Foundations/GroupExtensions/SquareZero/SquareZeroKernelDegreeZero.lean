import LocalDensityMass.Foundations.GroupExtensions.SquareZero.SquareZeroKernelAdjoint
import LocalDensityMass.Foundations.GroupExtensions.SquareZero.SquareZeroKernelSigns

/-! The degree-zero cobar differential in the affine kernel. -/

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

private theorem kernelCochainEquiv0_val (m : Lie) :
    (kernelCochainEquiv0 J hJ (Multiplicative.ofAdd m)).val =
      (fibreKernelTensorEquiv J hJ (C := A) (Multiplicative.ofAdd (m ⊗ₜ[A₀] 1))).val := by
  change (fibreKernelTensorEquiv J hJ (C := A) (Multiplicative.ofAdd
    ((Algebra.TensorProduct.rid A A₀ A₀).symm.toLinearEquiv.lTensor Lie
      ((TensorProduct.rid A₀ Lie).symm m)))).val = _
  rw [TensorProduct.rid_symm_apply, LinearEquiv.lTensor_tmul, AlgEquiv.toLinearEquiv_apply,
    map_one]

private theorem kernelConstant (m : Lie) :
    constantPoint (C := B) (kernelCochainEquiv0 J hJ (Multiplicative.ofAdd m)).val =
      (kernelCochainEquiv1 J hJ (Multiplicative.ofAdd (m ⊗ₜ[A₀] 1))).val := by
  rw [kernelCochainEquiv0_val]
  unfold constantPoint
  rw [← fibreKernelTensorEquiv_natural J hJ]
  simp only [LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, map_one, kernelCochainEquiv1]

private theorem coactionConstant (f₀ : Fibre J R →ₐc[A₀] Fibre J B) (m : Lie) :
    coactionPullback (J := J) (f₀ := f₀) (a := AlgHom.id A₀ (Fibre J B))
        (b := fibreAlgMap J (Algebra.ofId A B)) (m ⊗ₜ[A₀] (1 : Fibre J A)) =
      (coefficientComodule (J := J.Cotangent) f₀).coact m := by
  simp only [coactionPullback, LinearMap.comp_apply, LinearMap.rTensor_tmul]
  induction (coefficientComodule (J := J.Cotangent) f₀).coact m
      using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
  | tmul x y =>
    simp only [LinearEquiv.coe_coe, TensorProduct.assoc_tmul, LinearMap.lTensor_tmul,
      AlgHom.toLinearMap_apply, Algebra.TensorProduct.productMap_apply_tmul, AlgHom.id_apply,
      map_one, mul_one]


private theorem cobarD0_apply {K H V : Type*} [CommRing K] [CommRing H] [Bialgebra K H]
    [AddCommGroup V] [Module K V] (ρ : TauCeti.Comodule K H V) (m : V) :
    cobarD0 ρ m = ρ.coact m - (m ⊗ₜ[K] (1 : H)) :=
  LinearMap.sub_apply ρ.coact (appendUnit K H V) m

/-- Degree zero of the affine kernel comparison. -/
theorem kernelCochainD0 (f₀ : Fibre J R →ₐc[A₀] Fibre J B)
    (hJ : J ^ 2 = ⊥) (f : Points A R B)
    (hf : AlgHom.mapValue (reduceAlg J) f = toConv (specialMap J f₀)) (m : Lie) :
    (kernelCochainEquiv1 J hJ (Multiplicative.ofAdd (squareZeroD0 J f₀ m))).val =
      (f * constantPoint (kernelCochainEquiv0 J hJ (Multiplicative.ofAdd m)).val * f⁻¹) *
        (constantPoint (kernelCochainEquiv0 J hJ (Multiplicative.ofAdd m)).val)⁻¹ := by
  have hf' : (reduceFibrePoint J f).ofConv = (AlgHom.id A₀ (Fibre J B)).comp f₀.toAlgHom := by
    apply AlgHom.ext
    intro r
    obtain ⟨r, rfl⟩ := reduceAlg_surjective J r
    have h := congrArg (fun q : Points A R (Fibre J B) => q.ofConv r) hf
    change reduceAlg J (f.ofConv r) = f₀.toAlgHom (reduceAlg J r) at h
    simpa only [reduceFibrePoint_ofConv, fibreAlgMap_reduce, AlgHom.comp_apply,
      AlgHom.id_apply] using h
  let ρ : TauCeti.Comodule A₀ (Fibre J B) Lie := coefficientComodule (J := J.Cotangent) f₀
  have haction :
      (kernelCochainEquiv1 J hJ (Multiplicative.ofAdd (ρ.coact m))).val =
        f * constantPoint (kernelCochainEquiv0 J hJ (Multiplicative.ofAdd m)).val * f⁻¹ := by
    have ha := coactionPullback_conjugation J f₀ hJ (AlgHom.id A₀ (Fibre J B))
      (Algebra.ofId A B) f hf' (m ⊗ₜ[A₀] (1 : Fibre J A))
    rw [coactionConstant, ← kernelCochainEquiv0_val] at ha
    exact ha
  unfold squareZeroD0
  rw [cobarD0_apply (coefficientComodule (J := J.Cotangent) f₀) m]
  letI lieGroup : AddCommGroup Lie :=
    TensorProduct.addCommGroup (R := A₀)
      (M := Module.Dual A₀ (TauCeti.Bialgebra.CotangentSpace A₀ (Fibre J R)))
      (N := J.Cotangent)
  letI cochainGroup : AddCommGroup (Lie ⊗[A₀] Fibre J B) :=
    TensorProduct.addCommGroup (R := A₀) (M := Lie) (N := Fibre J B)
  rw [cochainValue_sub (W := Lie ⊗[A₀] Fibre J B) (S := FibreKernel J R B)
    (kernelCochainEquiv1 (R := R) (B := B) J hJ) (ρ.coact m) (m ⊗ₜ[A₀] 1),
    haction, ← kernelConstant J hJ m]

end
end LocalDensityMass.Foundations.ConradB35
