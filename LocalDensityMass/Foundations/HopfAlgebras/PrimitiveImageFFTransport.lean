import LocalDensityMass.Foundations.AffineGeometry.Morphisms.AffineImageFFTransport
import LocalDensityMass.Geometry.Kernel.Unipotence.PrimitiveNilpotentKernelFF

/-! Reduced-power exponent and whole-kernel FF produce same alpha=id_R tensor_D(B->R) FF and descend to same first-image projection. -/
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
  [Module.Finite k (algebra (k := k) R r)]
  [LocallyOfFiniteType (affine (A := k) R).hom]
include hr
/-- All case inputs are derived. No kernel or FF certificate. -/
theorem reducedPowerImageTensor_faithfullyFlat :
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
    (AffineMixedKernelMaps.coefficientMap (algebraDR := (B.val.comp H.val).toAlgebra)
      (towerDBR := powerIntermediateTower (k := k) R r t) H B R).toRingHom.FaithfullyFlat := by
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
  have h := (reducedPowerKernel_faithfullyFlat (k := k) R r hr).2.2.2.2.1
  exact AffineImageFFTransport.coefficient_faithfullyFlat (k := k)
    (algebraDR := (B.val.comp H.val).toAlgebra)
    (towerkDR := powerTower (k := k) R r t)
    (towerDBR := powerIntermediateTower (k := k) R r t) H B R h
/-- Finite nonreduced first-image inclusion is faithfully flat by kernel FF,tensor transport and descent along reduced-etale composite. -/
theorem finiteImage_coefficient_faithfullyFlat :
    (algebra (k := k) R r).val.toRingHom.FaithfullyFlat := by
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
  have h := (reducedPowerKernel_faithfullyFlat (k := k) R r hr).2.2.2.2.1
  exact AffineImageFFTransport.projection_faithfullyFlat (k := k)
    (algebraDR := (B.val.comp H.val).toAlgebra)
    (towerkDR := powerTower (k := k) R r t)
    (towerDBR := powerIntermediateTower (k := k) R r t) H B R h

/-- Both scheme properties of the same first-image projection. -/
theorem finiteImage_projection_flat_surjective :
    Flat (projection (k := k) R r).left ∧ Surjective (projection (k := k) R r).left :=
  (flat_and_surjective_SpecMap_iff _).mpr (finiteImage_coefficient_faithfullyFlat (k := k) R r hr)
end LocalDensityMass.PrimitiveImageAlgebra
