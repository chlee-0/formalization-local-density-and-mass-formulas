import LocalDensityMass.Foundations.GroupExtensions.SquareZero.SquareZeroKernelTensor

/-! Pullback of infinitesimal points along maps of affine tests. -/

open scoped TensorProduct
open WithConv TauCeti.Bialgebra

namespace LocalDensityMass.Foundations.ConradB35

noncomputable section

variable {A R C D : Type*} [CommRing A] [CommRing R] [HopfAlgebra A R]
  [CommRing C] [Algebra A C] [CommRing D] [Algebra A D] (J : Ideal A)

variable (hJ : J ^ 2 = ⊥) [Module.Flat A C] [Module.Flat A D]

theorem flatIdealFibreEquiv_natural (a : C →ₐ[A] D) (v : IdealOnFibre (C := C) J) :
    (flatIdealFibreEquiv J hJ ((fibreAlgMap J a).toLinearMap.lTensor J.Cotangent v) : D) =
      a (flatIdealFibreEquiv J hJ v : C) := by
  induction v using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, Submodule.coe_add, hx, hy]
  | tmul j c =>
    obtain ⟨j, rfl⟩ := J.toCotangent_surjective j
    obtain ⟨c, rfl⟩ := reduceAlg_surjective J c
    simp only [LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, fibreAlgMap_reduce,
      flatIdealFibreEquiv_tmul, map_mul, AlgHom.commutes]

/-- The coefficient ideal action of a lift is multiplication by its special-fibre image. -/
theorem flatIdealFibreEquiv_smul (a : C) (v : IdealOnFibre (C := C) J) :
    (flatIdealFibreEquiv J hJ ((LinearMap.mulLeft (A ⧸ J) (reduceAlg J a)).lTensor J.Cotangent v) : C) =
      a * (flatIdealFibreEquiv J hJ v : C) := by
  induction v using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, Submodule.coe_add, hx, hy, mul_add]
  | tmul j c =>
    obtain ⟨j, rfl⟩ := J.toCotangent_surjective j
    obtain ⟨c, rfl⟩ := reduceAlg_surjective J c
    simp only [LinearMap.lTensor_tmul, LinearMap.mulLeft_apply, ← map_mul, flatIdealFibreEquiv_tmul]
    ring

variable [Algebra.Smooth A R]

theorem kernelCoordinates_natural (a : C →ₐ[A] D)
    (m : KernelCochain (R := R) (C := C) J)
    (p : CotangentSpace (A ⧸ J) (Fibre J R)) :
    kernelCoordinates J ((fibreAlgMap J a).toLinearMap.lTensor (SquareZeroCoefficient J R) m) p =
      (fibreAlgMap J a).toLinearMap.lTensor J.Cotangent (kernelCoordinates J m p) := by
  induction m using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | tmul v c =>
    induction v using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, LinearMap.add_apply, hx, hy]
    | tmul d j => simp only [LinearMap.lTensor_tmul, kernelCoordinates_tmul, map_smul]

/-- Evaluating the point of a cochain pulls back the cochain along the very same map. -/
theorem fibreKernelTensorEquiv_natural (a : C →ₐ[A] D)
    (m : KernelCochain (R := R) (C := C) J) :
    (fibreKernelTensorEquiv J hJ (Multiplicative.ofAdd
      ((fibreAlgMap J a).toLinearMap.lTensor (SquareZeroCoefficient J R) m))).val =
      AlgHom.mapValue a (fibreKernelTensorEquiv J hJ (Multiplicative.ofAdd m)).val := by
  apply ofConv_injective
  apply AlgHom.ext
  intro r
  rw [AlgHom.mapValue_apply, AlgHom.comp_apply, fibreKernelTensorEquiv_apply,
    fibreKernelTensorEquiv_apply, kernelCoordinates_natural, flatIdealFibreEquiv_natural,
    map_add]
  simp only [AlgHom.convOne_apply, AlgHom.commutes]

end
end LocalDensityMass.Foundations.ConradB35
