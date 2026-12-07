import LocalDensityMass.Geometry.Kernel.Unipotence.AffineNilpotentKernelMap
import LocalDensityMass.Geometry.Kernel.SchemeKernel.PrimitiveMixedKernelInjection
import LocalDensityMass.Geometry.Kernel.SchemeKernel.PrimitiveMixedKernelTensor
import LocalDensityMass.Foundations.HopfAlgebras.PrimitiveReducedPowerProjection

/-! Whole-kernel map FF from power-image augmentation nilpotence
and injection. No source-kernel nilpotence or FF certificate. -/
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
/-- The Gamma(M) group/counit is exactly the power
unit-fibre one. The full augmentation power is a derived conclusion. -/
theorem powerKernel_target_augmentation_nilpotent (t : ℕ) :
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
    letI := FrobeniusImageUnitFibre.fibreCoordinateGroup B (generator (k := k) R r)
      (generator_comul (k := k) R r hr) t
    AffineKernelCoordinates.augmentation (k := k)
      (AffineKernelPairTensor.KernelRing (k := k) H B) ^ (2 ^ t) = ⊥ := by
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
  letI := FrobeniusImageUnitFibre.fibreCoordinateGroup B (generator (k := k) R r)
    (generator_comul (k := k) R r hr) t
  exact power_unit_fibre_nilpotent (k := k) R r hr t

variable [Module.Finite k (algebra (k := k) R r)]
  [LocallyOfFiniteType (affine (A := k) R).hom]
include hr in
/-- Finite image/exponent/reduced-etale composite FF/injection and whole target augmentation nilpotence feed the nilpotent case. -/
theorem reducedPowerKernel_faithfullyFlat :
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
    letI : Algebra (AffineKernelPairTensor.KernelRing (k := k) H B)
        (AffineKernelPairTensor.KernelRing (k := k) H R) :=
      (powerKernelCoordinates (k := k) R r hr t).toAlgebra
    Module.Free (AffineKernelPairTensor.KernelRing (k := k) H B)
      (AffineKernelPairTensor.KernelRing (k := k) H R) ∧
    Module.FaithfullyFlat (AffineKernelPairTensor.KernelRing (k := k) H B)
      (AffineKernelPairTensor.KernelRing (k := k) H R) ∧
    Flat (AffineMixedKernelMaps.kernelMap (k := k) (algebraDR := (B.val.comp H.val).toAlgebra)
      (towerkDR := powerTower (k := k) R r t) (towerDBR := powerIntermediateTower (k := k) R r t) H B R).left ∧
    Surjective (AffineMixedKernelMaps.kernelMap (k := k) (algebraDR := (B.val.comp H.val).toAlgebra)
      (towerkDR := powerTower (k := k) R r t) (towerDBR := powerIntermediateTower (k := k) R r t) H B R).left ∧
    (powerKernelCoordinates (k := k) R r hr t).toRingHom.FaithfullyFlat ∧
    (NaiveOrthogonal.globalPullback (AffineMixedKernelMaps.kernelMap (k := k) (algebraDR := (B.val.comp H.val).toAlgebra)
      (towerkDR := powerTower (k := k) R r t) (towerDBR := powerIntermediateTower (k := k) R r t) H B R)).toRingHom.FaithfullyFlat := by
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
  letI := FrobeniusImageUnitFibre.fibreCoordinateGroup B (generator (k := k) R r)
    (generator_comul (k := k) R r hr) t
  have hn : AffineKernelCoordinates.augmentation (k := k)
      (AffineKernelPairTensor.KernelRing (k := k) H B) ^ (2 ^ t) = ⊥ :=
    powerKernel_target_augmentation_nilpotent (k := k) R r hr t
  have hf := AffineNilpotentKernelMap.free_faithfullyFlat (k := k) (algebraDR := (B.val.comp H.val).toAlgebra)
      (towerkDR := powerTower (k := k) R r t) (towerDBR := powerIntermediateTower (k := k) R r t) H B R Subtype.val_injective hn
  have hg := AffineNilpotentKernelMap.kernelMap_flat_surjective (k := k) (algebraDR := (B.val.comp H.val).toAlgebra)
      (towerkDR := powerTower (k := k) R r t) (towerDBR := powerIntermediateTower (k := k) R r t) H B R Subtype.val_injective hn
  refine ⟨hf.1,hf.2,hg.1,hg.2,?_,?_⟩
  · exact AffineNilpotentKernelMap.coordinate_faithfullyFlat (k := k) (algebraDR := (B.val.comp H.val).toAlgebra)
      (towerkDR := powerTower (k := k) R r t) (towerDBR := powerIntermediateTower (k := k) R r t) H B R Subtype.val_injective hn
  · exact AffineNilpotentKernelMap.kernelMap_gamma_faithfullyFlat (k := k) (algebraDR := (B.val.comp H.val).toAlgebra)
      (towerkDR := powerTower (k := k) R r t) (towerDBR := powerIntermediateTower (k := k) R r t) H B R Subtype.val_injective hn

end LocalDensityMass.PrimitiveImageAlgebra
