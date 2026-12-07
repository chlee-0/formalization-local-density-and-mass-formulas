import LocalDensityMass.Geometry.Kernel.SchemeKernel.AffineMixedKernelMaps
import LocalDensityMass.Geometry.Kernel.SchemeKernel.PrimitiveMixedKernelTensor
import LocalDensityMass.Foundations.HopfAlgebras.PrimitiveReducedPowerProjection

/-! Whole-kernel coordinate map and its injectivity for the finite
primitive image,using only its reduced-power projection flatness. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj
namespace LocalDensityMass.PrimitiveImageAlgebra
open AffineEtaleReduction
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] [CharP k 2] [PerfectRing k 2]
  (R : Type u) [CommRing R] [Algebra k R] [GrpObj (affine (A := k) R)]
  (r : R) (hr : comultiplication (A := k) R r = 1 ⊗ₜ[k] r + r ⊗ₜ[k] 1)

include hr in
/-- Entire whole-kernel coordinate map, not a supplied injection. -/
def powerKernelCoordinates (t : ℕ) :
    let B := algebra (k := k) R r
    let H := powerImage (k := k) R r t
    letI := group (k := k) R r hr
    letI := FrobeniusImageUnitFibre.imageGroup B (generator (k := k) R r)
      (generator_comul (k := k) R r hr) t
    letI : IsMonHom (AffineKernelPairTensor.projection (k := k) B R) := projection_isMonHom (k := k) R r hr
    letI : IsMonHom (AffineKernelPairTensor.projection (k := k) H B) :=
      FrobeniusImageUnitFibre.imageProjection B (generator (k := k) R r) (generator_comul (k := k) R r hr) t
    letI : Algebra H R := (B.val.comp H.val).toAlgebra
    letI : Module H B := @Algebra.toModule H B _ _ inferInstance
    letI : Module H R := @Algebra.toModule H R _ _ ((B.val.comp H.val).toAlgebra)
    letI : IsScalarTower k H R := powerTower (k := k) R r t
    letI : IsScalarTower H B R := powerIntermediateTower (k := k) R r t
    letI : IsMonHom (AffineKernelPairTensor.projection (k := k) H R) :=
      AffineMixedKernelMaps.nativeProjectionHom (k := k) (algebraDR := (B.val.comp H.val).toAlgebra)
      (towerkDR := powerTower (k := k) R r t) (towerDBR := powerIntermediateTower (k := k) R r t) H B R
    AffineKernelPairTensor.KernelRing (k := k) H B →ₐ[k]
      AffineKernelPairTensor.KernelRing (k := k) H R := by
  let B := algebra (k := k) R r
  let H := powerImage (k := k) R r t
  letI := group (k := k) R r hr
  letI := FrobeniusImageUnitFibre.imageGroup B (generator (k := k) R r)
    (generator_comul (k := k) R r hr) t
  letI : IsMonHom (AffineKernelPairTensor.projection (k := k) B R) := projection_isMonHom (k := k) R r hr
  letI : IsMonHom (AffineKernelPairTensor.projection (k := k) H B) :=
    FrobeniusImageUnitFibre.imageProjection B (generator (k := k) R r) (generator_comul (k := k) R r hr) t
  letI : Algebra H R := (B.val.comp H.val).toAlgebra
  letI : Module H B := @Algebra.toModule H B _ _ inferInstance
  letI : Module H R := @Algebra.toModule H R _ _ ((B.val.comp H.val).toAlgebra)
  letI : IsScalarTower k H R := powerTower (k := k) R r t
  letI : IsScalarTower H B R := powerIntermediateTower (k := k) R r t
  letI : IsMonHom (AffineKernelPairTensor.projection (k := k) H R) :=
    AffineMixedKernelMaps.nativeProjectionHom (k := k) (algebraDR := (B.val.comp H.val).toAlgebra)
      (towerkDR := powerTower (k := k) R r t) (towerDBR := powerIntermediateTower (k := k) R r t) H B R
  exact AffineMixedKernelMaps.kernelCoordinates (k := k) (algebraDR := (B.val.comp H.val).toAlgebra)
      (towerkDR := powerTower (k := k) R r t) (towerDBR := powerIntermediateTower (k := k) R r t) H B R

variable [Module.Finite k (algebra (k := k) R r)]
  [LocallyOfFiniteType (affine (A := k) R).hom]
include hr in
/-- Reduced etale image FF base change and both tensor triangles
prove the whole-kernel injection, without reducing the kernel. -/
theorem reducedPowerKernelCoordinates_injective :
    Function.Injective (powerKernelCoordinates (k := k) R r hr
      (FinitePrimitivePowerImage.exponent (k := k) (algebra (k := k) R r))) := by
  let t := FinitePrimitivePowerImage.exponent (k := k) (algebra (k := k) R r)
  let B := algebra (k := k) R r
  let H := powerImage (k := k) R r t
  letI := group (k := k) R r hr
  letI := FrobeniusImageUnitFibre.imageGroup B (generator (k := k) R r)
    (generator_comul (k := k) R r hr) t
  letI : IsMonHom (AffineKernelPairTensor.projection (k := k) B R) := projection_isMonHom (k := k) R r hr
  letI : IsMonHom (AffineKernelPairTensor.projection (k := k) H B) :=
    FrobeniusImageUnitFibre.imageProjection B (generator (k := k) R r) (generator_comul (k := k) R r hr) t
  letI : Algebra H R := (B.val.comp H.val).toAlgebra
  letI : Module H B := @Algebra.toModule H B _ _ inferInstance
  letI : Module H R := @Algebra.toModule H R _ _ ((B.val.comp H.val).toAlgebra)
  letI : IsScalarTower k H R := powerTower (k := k) R r t
  letI : IsScalarTower H B R := powerIntermediateTower (k := k) R r t
  letI : IsMonHom (AffineKernelPairTensor.projection (k := k) H R) :=
    AffineMixedKernelMaps.nativeProjectionHom (k := k) (algebraDR := (B.val.comp H.val).toAlgebra)
      (towerkDR := powerTower (k := k) R r t) (towerDBR := powerIntermediateTower (k := k) R r t) H B R
  letI : Module.FaithfullyFlat H R := reducedPowerProjection_module_faithfullyFlat (k := k) R r hr
  change Function.Injective (AffineMixedKernelMaps.kernelCoordinates (k := k) (algebraDR := (B.val.comp H.val).toAlgebra)
      (towerkDR := powerTower (k := k) R r t) (towerDBR := powerIntermediateTower (k := k) R r t) H B R)
  exact AffineMixedKernelMaps.kernelCoordinates_injective (k := k) (algebraDR := (B.val.comp H.val).toAlgebra)
      (towerkDR := powerTower (k := k) R r t) (towerDBR := powerIntermediateTower (k := k) R r t) H B R Subtype.val_injective

end LocalDensityMass.PrimitiveImageAlgebra
