import LocalDensityMass.Foundations.HopfAlgebras.FinitePrimitivePowerImage

/-! The primitive-image projection followed by its reduced power
image is faithfully flat. The first image may remain nonreduced. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj
namespace LocalDensityMass.PrimitiveImageAlgebra
open AffineEtaleReduction
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] [CharP k 2] [PerfectRing k 2]
  (R : Type u) [CommRing R] [Algebra k R]
  [GrpObj (affine (A := k) R)] (r : R)
  (hr : comultiplication (A := k) R r = 1 ⊗ₜ[k] r + r ⊗ₜ[k] 1)

abbrev powerImage (t : ℕ) := FrobeniusImageUnitFibre.image (k := k)
  (algebra (k := k) R r) (generator (k := k) R r) t

/-- Both subalgebra inclusions, with no injection certificate. -/
def powerCoefficient (t : ℕ) : powerImage (k := k) R r t →ₐ[k] R :=
  (algebra (k := k) R r).val.comp
    (Algebra.adjoin k ({generator (k := k) R r ^ (2 ^ t)} : Set (algebra (k := k) R r))).val

def powerAlgebra (t : ℕ) : Algebra (powerImage (k := k) R r t) R :=
  (powerCoefficient (k := k) R r t).toAlgebra

theorem powerTower (t : ℕ) :
    letI := powerAlgebra (k := k) R r t
    IsScalarTower k (powerImage (k := k) R r t) R := by
  letI := powerAlgebra (k := k) R r t
  exact IsScalarTower.of_algHom (powerCoefficient (k := k) R r t)

/-- Same two projections, not an alternate image model. -/
def powerProjection (t : ℕ) : affine (A := k) R ⟶ affine (A := k) (powerImage (k := k) R r t) :=
  projection (k := k) R r ≫ AffineKernelPairTensor.projection (k := k)
    (powerImage (k := k) R r t) (algebra (k := k) R r)

theorem powerProjection_eq_affineMap (t : ℕ) :
    powerProjection (k := k) R r t = affineMap (powerCoefficient (k := k) R r t) := by
  change affineMap (algebra (k := k) R r).val ≫
    affineMap (Algebra.adjoin k ({generator (k := k) R r ^ (2 ^ t)} : Set (algebra (k := k) R r))).val = _
  exact (AffineEtaleReduction.affineMap_comp
    (Algebra.adjoin k ({generator (k := k) R r ^ (2 ^ t)} : Set (algebra (k := k) R r))).val
    (algebra (k := k) R r).val).symm

/-- The constructed scalar action and tower give EXACTLY the projection needed by the subsequent whole kernel-pair argument. -/
theorem powerProjection_eq_nativeProjection (t : ℕ) :
    @AffineKernelPairTensor.projection k inferInstance
      (powerImage (k := k) R r t) R inferInstance inferInstance inferInstance inferInstance
      (powerAlgebra (k := k) R r t) (powerTower (k := k) R r t) =
        powerProjection (k := k) R r t := by
  rw [powerProjection_eq_affineMap]
  unfold AffineKernelPairTensor.projection
  congr 1

theorem powerCoefficient_injective (t : ℕ) :
    Function.Injective (powerCoefficient (k := k) R r t) :=
  Subtype.val_injective.comp Subtype.val_injective

include hr in
theorem powerProjection_isMonHom (t : ℕ) :
    letI := group (k := k) R r hr
    letI := FrobeniusImageUnitFibre.imageGroup (algebra (k := k) R r)
      (generator (k := k) R r) (generator_comul (k := k) R r hr) t
    IsMonHom (powerProjection (k := k) R r t) := by
  letI := group (k := k) R r hr
  letI := FrobeniusImageUnitFibre.imageGroup (algebra (k := k) R r)
    (generator (k := k) R r) (generator_comul (k := k) R r hr) t
  letI : IsMonHom (projection (k := k) R r) := projection_isMonHom (k := k) R r hr
  letI := FrobeniusImageUnitFibre.imageProjection (algebra (k := k) R r)
    (generator (k := k) R r) (generator_comul (k := k) R r hr) t
  change IsMonHom (projection (k := k) R r ≫ AffineKernelPairTensor.projection (k := k)
    (powerImage (k := k) R r t) (algebra (k := k) R r))
  infer_instance

theorem powerProjection_coordinates_injective (t : ℕ) :
    Function.Injective (NaiveOrthogonal.affineOverHomEquiv (powerImage (k := k) R r t)
      (affine (A := k) R) (powerProjection (k := k) R r t)) := by
  rw [powerProjection_eq_affineMap,AffinePrimitiveAdditiveMap.primitive_coordinates_affineMap]
  exact (AffinePrimitiveAdditiveMap.coeff_injective (k := k) R).comp
    (powerCoefficient_injective (k := k) R r t)

variable [Module.Finite k (algebra (k := k) R r)]
  [LocallyOfFiniteType (affine (A := k) R).hom]

include hr in
/-- Finite algebra supplies the exponent and etale target geometry.
No reducedness/smoothness of R or first image is assumed. -/
theorem reducedPowerProjection_flat_surjective :
    Flat (powerProjection (k := k) R r (FinitePrimitivePowerImage.exponent (k := k) (algebra (k := k) R r))).left ∧
    Surjective (powerProjection (k := k) R r (FinitePrimitivePowerImage.exponent (k := k) (algebra (k := k) R r))).left := by
  let B := algebra (k := k) R r
  letI := group (k := k) R r hr
  let b := generator (k := k) R r
  let hb := generator_comul (k := k) R r hr
  let t := FinitePrimitivePowerImage.exponent (k := k) B
  let H := powerImage (k := k) R r t
  letI := FrobeniusImageUnitFibre.imageGroup B b hb t
  letI : IsAffine (affine (A := k) R).left := inferInstanceAs (IsAffine (Spec (CommRingCat.of R)))
  letI : Etale (affine (A := k) H).hom := (FinitePrimitivePowerImage.image_scheme_finite_etale B b).2
  letI : Smooth (affine (A := k) H).hom := inferInstance
  letI : LocallyOfFiniteType (affine (A := k) H).hom := inferInstance
  letI : IsMonHom (powerProjection (k := k) R r t) := powerProjection_isMonHom (k := k) R r hr t
  exact InjectiveSmoothTargetGroupFlat.flat_surjective H _
    (powerProjection_coordinates_injective (k := k) R r t)

include hr in
theorem reducedPowerProjection_module_faithfullyFlat :
    let t := FinitePrimitivePowerImage.exponent (k := k) (algebra (k := k) R r)
    letI := powerAlgebra (k := k) R r t
    Module.FaithfullyFlat (powerImage (k := k) R r t) R := by
  let t := FinitePrimitivePowerImage.exponent (k := k) (algebra (k := k) R r)
  letI := powerAlgebra (k := k) R r t
  have h := reducedPowerProjection_flat_surjective (k := k) R r hr
  rw [powerProjection_eq_affineMap] at h
  change Flat (Spec.map (CommRingCat.ofHom (algebraMap (powerImage (k := k) R r t) R))) ∧
    Surjective (Spec.map (CommRingCat.ofHom (algebraMap (powerImage (k := k) R r t) R))) at h
  exact RingHom.faithfullyFlat_algebraMap_iff.mp ((flat_and_surjective_SpecMap_iff _).mp h)

include hr in
theorem reducedPowerProjection_gamma_faithfullyFlat :
    (NaiveOrthogonal.globalPullback (powerProjection (k := k) R r
      (FinitePrimitivePowerImage.exponent (k := k) (algebra (k := k) R r)))).toRingHom.FaithfullyFlat := by
  letI : IsAffine (affine (A := k) R).left := inferInstanceAs (IsAffine (Spec (CommRingCat.of R)))
  letI : IsAffine (affine (A := k) (powerImage (k := k) R r
      (FinitePrimitivePowerImage.exponent (k := k) (algebra (k := k) R r)))).left :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of _)))
  exact (Flat.flat_and_surjective_iff_faithfullyFlat_of_isAffine _).mp
    (reducedPowerProjection_flat_surjective (k := k) R r hr)

end LocalDensityMass.PrimitiveImageAlgebra
