import LocalDensityMass.Foundations.GroupExtensions.SquareZero.SquareZeroKernelCotangent
import LocalDensityMass.Foundations.GroupExtensions.SquareZero.SquareZeroComparison

/-! The kernel of reduction on a flat affine test, as in Conrad B.2.6. -/

open scoped TensorProduct
open WithConv TauCeti.Bialgebra

namespace LocalDensityMass.Foundations.ConradB35

noncomputable section

variable {A R C : Type*} [CommRing A] [CommRing R] [HopfAlgebra A R]
  [CommRing C] [Algebra A C] (J : Ideal A) (hJ : J ^ 2 = ⊥)

abbrev IdealOnFibre := J.Cotangent ⊗[A ⧸ J] Fibre J C

abbrev KernelCochain := SquareZeroCoefficient J R ⊗[A ⧸ J] Fibre J C

/-- Multiplication identifies the tensor of the square-zero ideal with the entire extended
ideal on a flat test. -/
def flatIdealFibreEquiv [Module.Flat A C] :
    IdealOnFibre (C := C) J ≃ₗ[A] extendedIdeal (C := C) J :=
  ((TensorProduct.AlgebraTensorModule.cancelBaseChange A (A ⧸ J) (A ⧸ J)
    J.Cotangent C).restrictScalars A).trans
    (((squareZeroIdealCotangentEquiv J hJ).symm.rTensor C).trans (flatIdealTensorEquiv J))

@[simp] theorem flatIdealFibreEquiv_tmul [Module.Flat A C] (j : J) (c : C) :
    (flatIdealFibreEquiv J hJ (J.toCotangent j ⊗ₜ[A ⧸ J] reduceAlg J c) : C) =
      algebraMap A C (j : A) * c := by
  change ((flatIdealTensorEquiv J)
      (((squareZeroIdealCotangentEquiv J hJ).symm.rTensor C)
        (TensorProduct.AlgebraTensorModule.cancelBaseChange A (A ⧸ J) (A ⧸ J)
          J.Cotangent C (J.toCotangent j ⊗ₜ[A ⧸ J] (1 ⊗ₜ[A] c)))) : C) = _
  rw [TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, one_smul,
    LinearEquiv.rTensor_tmul]
  change ((flatIdealTensorEquiv J)
    ((squareZeroIdealCotangentEquiv J hJ).symm (squareZeroIdealCotangentEquiv J hJ j) ⊗ₜ[A] c)
      : C) = _
  rw [LinearEquiv.symm_apply_apply]
  exact Algebra.smul_def _ _

/-- Evaluate the special-fibre Lie coefficient as an ideal-valued cotangent functional. -/
def kernelCoordinates [Algebra.Smooth A R] :
    KernelCochain (R := R) (C := C) J ≃ₗ[A ⧸ J]
      (CotangentSpace (A ⧸ J) (Fibre J R) →ₗ[A ⧸ J] IdealOnFibre (C := C) J) :=
  (TensorProduct.assoc (A ⧸ J) _ _ _).trans (dualTensorHomEquiv (A ⧸ J) _ _)

@[simp] theorem kernelCoordinates_tmul [Algebra.Smooth A R]
    (d : Module.Dual (A ⧸ J) (CotangentSpace (A ⧸ J) (Fibre J R)))
    (j : J.Cotangent) (c : Fibre J C) (p : CotangentSpace (A ⧸ J) (Fibre J R)) :
    kernelCoordinates J ((d ⊗ₜ[A ⧸ J] j) ⊗ₜ[A ⧸ J] c) p =
      d p • (j ⊗ₜ[A ⧸ J] c) := by
  simp only [kernelCoordinates, LinearEquiv.trans_apply, TensorProduct.assoc_tmul,
    dualTensorHomEquiv_tmul]

private def kernelFunctionalFibreEquiv :
    (CotangentSpace (A ⧸ J) (Fibre J R) →ₗ[A ⧸ J] IdealOnFibre (C := C) J) ≃ₗ[A]
      (CotangentSpace A R →ₗ[A] IdealOnFibre (C := C) J) :=
  (((cotangentFibreEquiv (R := R) J).arrowCongr (LinearEquiv.refl _ _)).symm.trans
    (LinearMap.liftBaseChangeEquiv (A ⧸ J)).symm).restrictScalars A

private def kernelFunctionalEquiv [Module.Flat A C] [Algebra.Smooth A R] :
    KernelCochain (R := R) (C := C) J ≃ₗ[A]
      (CotangentSpace A R →ₗ[A] extendedIdeal (C := C) J) :=
  ((kernelCoordinates (R := R) (C := C) J).restrictScalars A).trans
    ((kernelFunctionalFibreEquiv J).trans ((flatIdealFibreEquiv J hJ).congrRight))

private theorem kernelFunctionalEquiv_apply [Module.Flat A C] [Algebra.Smooth A R]
    (m : KernelCochain (R := R) (C := C) J) (r : R) :
    kernelFunctionalEquiv J hJ m (cotangentMap A R r) =
      flatIdealFibreEquiv J hJ
        (kernelCoordinates J m (cotangentMap (A ⧸ J) (Fibre J R) (reduceAlg J r))) := by
  change flatIdealFibreEquiv J hJ
    (kernelCoordinates J m (cotangentFibreEquiv J (1 ⊗ₜ[A] cotangentMap A R r))) = _
  rw [cotangentFibreEquiv_apply]

/-- The additive special-fibre Lie cochains give the entire multiplicative kernel of
reduction on each flat affine test. -/
def fibreKernelTensorEquiv [Module.Flat A C] [Algebra.Smooth A R] :
    Multiplicative (KernelCochain (R := R) (C := C) J) ≃* FibreKernel J R C :=
  (kernelFunctionalEquiv J hJ).toAddEquiv.toMultiplicative.trans
    ((kernelCotangentEquiv (A := A) (R := R) (extendedIdeal (C := C) J)
      (extendedIdeal_sq J hJ)).trans
      { toFun := fun p => ⟨p.val, (mem_fibreKernel_iff J p.val).mpr p.property⟩
        invFun := fun p => ⟨p.val, (mem_fibreKernel_iff J p.val).mp p.property⟩
        left_inv := fun _ => Subtype.ext rfl
        right_inv := fun _ => Subtype.ext rfl
        map_mul' := fun _ _ => Subtype.ext rfl })

@[simp] theorem fibreKernelTensorEquiv_apply [Module.Flat A C] [Algebra.Smooth A R]
    (m : KernelCochain (R := R) (C := C) J) (r : R) :
    (fibreKernelTensorEquiv J hJ (Multiplicative.ofAdd m)).val.ofConv r =
      (1 : Points A R C).ofConv r +
        (flatIdealFibreEquiv J hJ
          (kernelCoordinates J m (cotangentMap (A ⧸ J) (Fibre J R) (reduceAlg J r))) : C) := by
  change (pointOfFunctional (extendedIdeal (C := C) J) (extendedIdeal_sq J hJ)
    (kernelFunctionalEquiv J hJ m)).val.ofConv r = _
  rw [pointOfFunctional_apply, kernelFunctionalEquiv_apply]

end
end LocalDensityMass.Foundations.ConradB35
