import LocalDensityMass.Foundations.CommutativeAlgebra.PerfectPowerImageReduced
import LocalDensityMass.Geometry.Components.RationalDescent.FrobeniusImageUnitFibre
import LocalDensityMass.Foundations.HopfAlgebras.PrimitiveImageScheme
import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-! Reduced finite etale Frobenius image of a finite primitive
image algebra. The whole power-image unit fibre is retained, not reduced. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj
namespace LocalDensityMass.FinitePrimitivePowerImage
open AffineEtaleReduction
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] [CharP k 2] [PerfectRing k 2]
  (B : Type u) [CommRing B] [Algebra k B] [Module.Finite k B]

/-- The finite algebra supplies its exponent,uniform for every coordinate. -/
def exponent : ℕ := Classical.choose (PerfectPowerImageReduced.exists_reduced_image k B)

theorem image_reduced (r : B) :
    IsReduced (FrobeniusImageUnitFibre.image (k := k) B r (exponent (k := k) B)) :=
  Classical.choose_spec (PerfectPowerImageReduced.exists_reduced_image k B) r

theorem image_moduleFinite (r : B) (n : ℕ) :
    Module.Finite k (FrobeniusImageUnitFibre.image (k := k) B r n) :=
  Module.Finite.of_injective (Algebra.adjoin k ({r ^ (2 ^ n)} : Set B)).val.toLinearMap Subtype.val_injective

theorem image_etale (r : B) :
    Algebra.Etale k (FrobeniusImageUnitFibre.image (k := k) B r (exponent (k := k) B)) := by
  letI := image_reduced (k := k) B r
  letI := image_moduleFinite (k := k) B r (exponent (k := k) B)
  exact PerfectPowerImageReduced.etale_of_finite_reduced k _

theorem image_scheme_finite_etale (r : B) :
    IsFinite (affine (A := k) (FrobeniusImageUnitFibre.image (k := k) B r (exponent (k := k) B))).hom ∧
    Etale (affine (A := k) (FrobeniusImageUnitFibre.image (k := k) B r (exponent (k := k) B))).hom := by
  let D := FrobeniusImageUnitFibre.image (k := k) B r (exponent (k := k) B)
  letI : Module.Finite k D := image_moduleFinite (k := k) B r _
  letI : Algebra.Etale k D := image_etale (k := k) B r
  constructor
  · exact (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  · apply (HasRingHomProperty.Spec_iff (P := @Etale)).mpr
    exact RingHom.etale_algebraMap.mpr inferInstance

variable [GrpObj (affine (A := k) B)] (r : B)
  (hr : comultiplication (A := k) B r = 1 ⊗ₜ[k] r + r ⊗ₜ[k] 1)

/-- Same power image group,finite etale/reduced, and its whole unit
fibre with derived nilpotent augmentation. No image/nilpotence/FF certificate. -/
theorem image_geometry_and_whole_fibre
    (hs : Function.Surjective (Polynomial.aeval r : Polynomial k →ₐ[k] B)) :
    let n := exponent (k := k) B
    let D := FrobeniusImageUnitFibre.image (k := k) B r n
    letI := FrobeniusImageUnitFibre.imageGroup B r hr n
    letI := FrobeniusImageUnitFibre.fibreCoordinateGroup B r hr n
    PerfectPowerImageReduced.powerRange k B n = D ∧
    IsMonHom (AffineKernelPairTensor.projection (k := k) D B) ∧
    IsReduced D ∧ Module.Finite k D ∧ Algebra.Etale k D ∧
    IsFinite (affine (A := k) D).hom ∧ Etale (affine (A := k) D).hom ∧
    AffineKernelCoordinates.augmentation (k := k)
      (FrobeniusImageUnitFibre.coordinate B r hr n) ^ (2 ^ n) = ⊥ := by
  exact ⟨PerfectPowerImageReduced.powerRange_eq_adjoin k B r _ hs,
    FrobeniusImageUnitFibre.imageProjection B r hr _, image_reduced (k := k) B r,
    image_moduleFinite (k := k) B r _, image_etale (k := k) B r,
    (image_scheme_finite_etale (k := k) B r).1, (image_scheme_finite_etale (k := k) B r).2,
    FrobeniusImageUnitFibre.augmentation_nilpotent B r hr _ hs⟩

end LocalDensityMass.FinitePrimitivePowerImage

namespace LocalDensityMass.PrimitiveImageAlgebra
open AffineEtaleReduction
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] [CharP k 2] [PerfectRing k 2]
  (R : Type u) [CommRing R] [Algebra k R] [GrpObj (affine (A := k) R)]
  (r : R) (hr : comultiplication (A := k) R r = 1 ⊗ₜ[k] r + r ⊗ₜ[k] 1)
local instance targetGa : GrpObj (AdditiveGroupScheme.object k) := AdditiveGroupScheme.groupObject k

/-- Finite/Ga cases. The finite case constructs its reduced
finite etale power image and derived whole unit-fibre augmentation nilpotence. -/
theorem reduced_power_image_or_ga :
    let B := algebra (k := k) R r
    letI := group (k := k) R r hr
    let b := generator (k := k) R r
    let hb := generator_comul (k := k) R r hr
    (∃ hf : Module.Finite k B,
      letI := hf
      let n := FinitePrimitivePowerImage.exponent (k := k) B
      let D := FrobeniusImageUnitFibre.image (k := k) B b n
      letI := FrobeniusImageUnitFibre.imageGroup B b hb n
      letI := FrobeniusImageUnitFibre.fibreCoordinateGroup B b hb n
      PerfectPowerImageReduced.powerRange k B n = D ∧
      IsMonHom (AffineKernelPairTensor.projection (k := k) D B) ∧
      IsReduced D ∧ Module.Finite k D ∧ Algebra.Etale k D ∧
      IsFinite (affine (A := k) D).hom ∧ Etale (affine (A := k) D).hom ∧
      AffineKernelCoordinates.augmentation (k := k)
        (FrobeniusImageUnitFibre.coordinate B b hb n) ^ (2 ^ n) = ⊥) ∨
    ∃ e : affine (A := k) B ≅ AdditiveGroupScheme.object k,
      e.hom = inclusion (k := k) R r ∧ IsMonHom e.hom ∧ IsMonHom e.inv := by
  let B := algebra (k := k) R r
  letI := group (k := k) R r hr
  classical
  by_cases ha : IsAlgebraic k r
  · let hf : Module.Finite k B := finite_of_integral (k := k) R r ha.isIntegral
    letI := hf
    exact Or.inl ⟨hf, FinitePrimitivePowerImage.image_geometry_and_whole_fibre B
      (generator (k := k) R r) (generator_comul (k := k) R r hr) (polynomial_surjective (k := k) R r)⟩
  · exact Or.inr ⟨gaIso (k := k) R r hr ha, rfl, gaIso_group (k := k) R r hr ha⟩

end LocalDensityMass.PrimitiveImageAlgebra
