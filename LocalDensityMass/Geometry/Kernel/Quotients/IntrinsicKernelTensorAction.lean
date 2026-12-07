import LocalDensityMass.Geometry.Smoothening.SmoothCanonicalLatticePreservationBasic
import LocalDensityMass.Geometry.Residual.ScalarResidualQuotientBasic

/-! Same intrinsic Z_i-to-B_i tensor inclusion and both matrix actions.
Ambient inclusion injectivity reflects every whole tensor equation. -/
noncomputable section
open Module IsLocalRing
open scoped TensorProduct Matrix
universe u
namespace LocalDensityMass.BasedLattice
variable {A F κ S : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ)
variable [CommRing S] [Algebra A S]

/-- Every intrinsic kernel tensor has the same old ambient coordinates. -/
theorem intrinsicKernelTensor_coordinates (i : ℕ) (w : S ⊗[A] L.quadraticKernel D i) :
    L.scalarSubmoduleMap (L.normLattice D.uniformizer i)
      (((L.quadraticKernel D i).subtype.baseChange S) w) =
        L.scalarSubmoduleMap (L.quadraticKernelAmbient D i)
          ((L.quadraticKernelAmbientEquiv D i).baseChange A S _ _ w) := by
  induction w using TensorProduct.induction_on with
  | zero => rw [LinearMap.map_zero, LinearMap.map_zero, LinearEquiv.map_zero, LinearMap.map_zero]
  | add w z hw hz =>
    rw [LinearMap.map_add, LinearMap.map_add, LinearEquiv.map_add, LinearMap.map_add, hw, hz]
  | tmul a z => rfl

variable [IsAdicComplete (maximalIdeal A) A] [Algebra.Smooth A S]

local instance originalSmoothTensorModuleFlat : Module.Flat A S := Algebra.Smooth.flat A S

/-- Action on intrinsic Z_i, transported through its proved exact
ambient equivalence, retaining the same scalar module and all coefficients. -/
def smoothPointIntrinsicKernelTensorEquiv (i : ℕ) (p : NaiveOrthogonal.Point L.gram S) :
    S ⊗[A] L.quadraticKernel D i ≃ₗ[S] S ⊗[A] L.quadraticKernel D i :=
  let k := (L.quadraticKernelAmbientEquiv D i).baseChange A S _ _
  k ≪≫ₗ L.smoothPointKernelTensorEquiv D i p ≪≫ₗ k.symm

/-- Both entire inclusion equations connect the intrinsic kernel action
to the norm tensor automorphism. No kernel-action certificate. -/
theorem smoothPointIntrinsicKernelTensorEquiv_inclusion (i : ℕ)
    (p : NaiveOrthogonal.Point L.gram S) (w : S ⊗[A] L.quadraticKernel D i) :
    ((L.quadraticKernel D i).subtype.baseChange S)
      (L.smoothPointIntrinsicKernelTensorEquiv D i p w) =
        L.smoothPointNormTensorEquiv D i p (((L.quadraticKernel D i).subtype.baseChange S) w) ∧
    ((L.quadraticKernel D i).subtype.baseChange S)
      ((L.smoothPointIntrinsicKernelTensorEquiv D i p).symm w) =
        (L.smoothPointNormTensorEquiv D i p).symm (((L.quadraticKernel D i).subtype.baseChange S) w) := by
  let k := (L.quadraticKernelAmbientEquiv D i).baseChange A S _ _
  constructor
  · apply L.scalarSubmoduleMap_injective (L.normLattice D.uniformizer i)
    rw [L.intrinsicKernelTensor_coordinates,
      (L.smoothPointNormTensorEquiv_coordinates D i p _).1,
      L.intrinsicKernelTensor_coordinates]
    change L.scalarSubmoduleMap _ (k (k.symm (L.smoothPointKernelTensorEquiv D i p (k w)))) = _
    rw [k.apply_symm_apply]
    exact (L.smoothPointKernelTensorEquiv_coordinates D i p (k w)).1
  · apply L.scalarSubmoduleMap_injective (L.normLattice D.uniformizer i)
    rw [L.intrinsicKernelTensor_coordinates,
      (L.smoothPointNormTensorEquiv_coordinates D i p _).2,
      L.intrinsicKernelTensor_coordinates]
    change L.scalarSubmoduleMap _ (k (k.symm ((L.smoothPointKernelTensorEquiv D i p).symm (k w)))) = _
    rw [k.apply_symm_apply]
    exact (L.smoothPointKernelTensorEquiv_coordinates D i p (k w)).2

/-- Exact preservation of the literal intrinsic tensor-kernel range; no saturation. -/
theorem smoothPointNormTensorEquiv_kernel_range (i : ℕ) (p : NaiveOrthogonal.Point L.gram S) :
    (LinearMap.range ((L.quadraticKernel D i).subtype.baseChange S)).map
      (L.smoothPointNormTensorEquiv D i p).toLinearMap =
        LinearMap.range ((L.quadraticKernel D i).subtype.baseChange S) := by
  ext x
  constructor
  · rintro ⟨y, ⟨w, rfl⟩, rfl⟩
    exact ⟨L.smoothPointIntrinsicKernelTensorEquiv D i p w,
      (L.smoothPointIntrinsicKernelTensorEquiv_inclusion D i p w).1⟩
  · rintro ⟨w, rfl⟩
    refine ⟨((L.quadraticKernel D i).subtype.baseChange S)
      ((L.smoothPointIntrinsicKernelTensorEquiv D i p).symm w), ?_, ?_⟩
    · exact ⟨(L.smoothPointIntrinsicKernelTensorEquiv D i p).symm w, rfl⟩
    · rw [(L.smoothPointIntrinsicKernelTensorEquiv_inclusion D i p w).2]
      exact (L.smoothPointNormTensorEquiv D i p).apply_symm_apply _

end LocalDensityMass.BasedLattice
