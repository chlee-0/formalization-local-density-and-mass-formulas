import LocalDensityMass.Foundations.HopfAlgebras.PrimitiveImageAlgebra
import LocalDensityMass.Geometry.Smoothening.InjectiveSmoothTargetGroupFlat
import LocalDensityMass.Foundations.HopfAlgebras.PrimitiveGaCoordinateInjection
import Mathlib.RingTheory.Algebraic.Basic
import LocalDensityMass.Geometry.Kernel.SchemeKernel.GroupSchemeKernelBasic
import LocalDensityMass.Foundations.Unipotence.FiniteAdditiveSubgroupCoordinates

/-! Primitive image maps and whole scheme-theoretic kernel comparison.
No faithfully flat image or reduced intersection certificate is assumed here. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct
namespace LocalDensityMass.PrimitiveImageAlgebra
open AffineEtaleReduction
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] (R : Type u) [CommRing R] [Algebra k R]
  [GrpObj (affine (A := k) R)] (r : R)
  (hr : comultiplication (A := k) R r = 1 ⊗ₜ[k] r + r ⊗ₜ[k] 1)
local instance imageOwnGa : GrpObj (AdditiveGroupScheme.object k) := AdditiveGroupScheme.groupObject k

def inclusion : affine (A := k) (algebra (k := k) R r) ⟶ AdditiveGroupScheme.object k :=
  AffinePrimitiveAdditiveMap.map (algebra (k := k) R r) (generator (k := k) R r)

include hr in
theorem inclusion_isMonHom :
    letI := group (k := k) R r hr
    IsMonHom (inclusion (k := k) R r) := by
  letI := group (k := k) R r hr
  letI := AffineHopf.hopf (k := k) (algebra (k := k) R r)
  exact AffinePrimitiveAdditiveMap.primitive_isMonHom _ _
    ((AffineHopf.primitive_iff _ _).mpr (generator_comul (k := k) R r hr))

include hr in
theorem coordinate_surjective : Function.Surjective
    (AffinePrimitiveAdditiveMap.coordinateMap (k := k) (algebra (k := k) R r) (generator (k := k) R r)) := by
  letI := group (k := k) R r hr
  rw [PrimitiveGaCoordinateInjection.coordinateMap_eq]
  exact (polynomial_surjective (k := k) R r).comp
    (MvPolynomial.uniqueAlgEquiv k AdditiveGroupScheme.Index).surjective

include hr in
theorem inclusion_closed : IsClosedImmersion (inclusion (k := k) R r).left := by
  letI := group (k := k) R r hr
  exact IsClosedImmersion.spec_of_surjective _ (coordinate_surjective (k := k) R r hr)

include hr in
theorem factor_triangle : projection (k := k) R r ≫ inclusion (k := k) R r = AffinePrimitiveAdditiveMap.map R r := by
  letI := group (k := k) R r hr
  rw [show projection (k := k) R r = affineMap (algebra (k := k) R r).val from rfl,
    show inclusion (k := k) R r = affineMap (AffinePrimitiveAdditiveMap.coordinateMap (algebra (k := k) R r) (generator (k := k) R r)) from rfl,
    ← affineMap_comp]
  congr 1
  apply MvPolynomial.algHom_ext
  intro i
  simp [AffinePrimitiveAdditiveMap.coordinateMap,generator]

/-- Entire defining ideal of the closed image is the coordinate
kernel, not the radical or a geometric-point vanishing ideal. -/
theorem coordinate_kernel :
    RingHom.ker (AffinePrimitiveAdditiveMap.coordinateMap (k := k) R r).toRingHom =
      RingHom.ker (AffinePrimitiveAdditiveMap.coordinateMap (k := k) (algebra (k := k) R r)
        (generator (k := k) R r)).toRingHom := by
  have he : AffinePrimitiveAdditiveMap.coordinateMap (k := k) R r =
      (algebra (k := k) R r).val.comp
        (AffinePrimitiveAdditiveMap.coordinateMap (k := k) (algebra (k := k) R r) (generator (k := k) R r)) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [AffinePrimitiveAdditiveMap.coordinateMap,generator]
  ext p
  simp only [RingHom.mem_ker,he,AlgHom.comp_apply]
  change (algebra (k := k) R r).val
      (AffinePrimitiveAdditiveMap.coordinateMap (k := k) (algebra (k := k) R r) (generator (k := k) R r) p) = 0 ↔ _
  constructor
  · intro h
    exact Subtype.val_injective h
  · intro h
    exact congrArg Subtype.val h

include hr in
/-- Every scheme test sees the same whole unit fibre before and after the
closed image inclusion;nilpotents and nonaffine tests are retained. -/
theorem whole_kernel_iff (X : Over (NaiveOrthogonal.Base (A := k))) (p : X ⟶ affine (A := k) R) :
    letI := group (k := k) R r hr
    p ≫ projection (k := k) R r = 1 ↔ p ≫ AffinePrimitiveAdditiveMap.map R r = 1 := by
  letI := group (k := k) R r hr
  letI : IsMonHom (projection (k := k) R r) := projection_isMonHom (k := k) R r hr
  letI : IsMonHom (inclusion (k := k) R r) := inclusion_isMonHom (k := k) R r hr
  letI : IsClosedImmersion (inclusion (k := k) R r).left := inclusion_closed (k := k) R r hr
  letI : Mono (inclusion (k := k) R r) := Over.mono_of_mono_left _
  constructor
  · intro h
    rw [← factor_triangle (k := k) R r hr,← Category.assoc,h,MonObj.one_comp]
  · intro h
    apply (cancel_mono (inclusion (k := k) R r)).mp
    rw [Category.assoc,factor_triangle (k := k) R r hr,MonObj.one_comp,h]

omit [GrpObj (affine (A := k) R)] in
theorem image_finite (hi : IsIntegral k r) : IsFinite (affine (A := k) (algebra (k := k) R r)).hom := by
  letI : Module.Finite k (algebra (k := k) R r) := finite_of_integral (k := k) R r hi
  apply (IsFinite.SpecMap_iff _).mpr
  exact RingHom.finite_algebraMap.mpr inferInstance
include hr in
/-- Unit pullback for the image projection. -/
theorem kernel_square :
    letI := group (k := k) R r hr
    CategoryTheory.IsPullback
    (GroupSchemeKernel.inclusion (projection (k := k) R r)).left
    (GroupSchemeKernel.baseProjection (projection (k := k) R r)).left
    (projection (k := k) R r).left η[affine (A := k) (algebra (k := k) R r)].left := by
  letI := group (k := k) R r hr
  letI : IsMonHom (projection (k := k) R r) := projection_isMonHom (k := k) R r hr
  exact GroupSchemeKernel.scheme_isPullback _

include hr in
/-- Every character-zero scheme test has ONE UNIQUE lift to
this whole image kernel, without a pointwise quotient hypothesis. -/
theorem kernel_lift (X : Over (NaiveOrthogonal.Base (A := k)))
    (p : X ⟶ affine (A := k) R) (hp : p ≫ AffinePrimitiveAdditiveMap.map R r = 1) :
    letI := group (k := k) R r hr
    ∃! b : X ⟶ GroupSchemeKernel.object (projection (k := k) R r),
      b ≫ GroupSchemeKernel.inclusion (projection (k := k) R r) = p := by
  letI := group (k := k) R r hr
  letI : IsMonHom (projection (k := k) R r) := projection_isMonHom (k := k) R r hr
  have he := (whole_kernel_iff (k := k) R r hr X p).mpr hp
  obtain ⟨b,hb⟩ := (GroupSchemeKernel.pointsEquiv (projection (k := k) R r) X).surjective ⟨p,he⟩
  have ht : b ≫ GroupSchemeKernel.inclusion (projection (k := k) R r) = p := congrArg Subtype.val hb
  refine ⟨b,ht,?_⟩
  intro c hc
  apply (GroupSchemeKernel.pointsEquiv (projection (k := k) R r) X).injective
  exact Subtype.ext (hc.trans ht.symm)

/-- Whole coordinate injection in the transcendental branch;the integral
branch is kept separately and may have nilpotent image. -/
theorem polynomial_injective (ht : Transcendental k r) :
    Function.Injective (Polynomial.aeval (generator (k := k) R r) : Polynomial k →ₐ[k] algebra (k := k) R r) := by
  have he : (algebra (k := k) R r).val.comp (Polynomial.aeval (generator (k := k) R r)) = Polynomial.aeval r := by
    apply Polynomial.algHom_ext
    simp [generator]
  intro p q hpq
  apply (transcendental_iff_injective.mp ht)
  rw [← he]
  exact congrArg (algebra (k := k) R r).val hpq

def coordinateEquiv (ht : Transcendental k r) : AdditiveGroupScheme.Ring k ≃ₐ[k] algebra (k := k) R r := by
  letI := group (k := k) R r hr
  exact AlgEquiv.ofBijective (AffinePrimitiveAdditiveMap.coordinateMap _ (generator (k := k) R r))
    ⟨PrimitiveGaCoordinateInjection.injective _ _ (polynomial_injective (k := k) R r ht),coordinate_surjective (k := k) R r hr⟩

def gaIso (ht : Transcendental k r) : affine (A := k) (algebra (k := k) R r) ≅ AdditiveGroupScheme.object k where
  hom := inclusion (k := k) R r
  inv := affineMap (coordinateEquiv (k := k) R r hr ht).symm.toAlgHom
  hom_inv_id := by
    change affineMap (coordinateEquiv (k := k) R r hr ht).toAlgHom ≫ affineMap (coordinateEquiv (k := k) R r hr ht).symm.toAlgHom = _
    rw [← affineMap_comp]
    have he : (coordinateEquiv (k := k) R r hr ht).toAlgHom.comp (coordinateEquiv (k := k) R r hr ht).symm.toAlgHom =
        AlgHom.id k (algebra (k := k) R r) := by ext x; simp
    rw [he]
    apply Over.OverMorphism.ext
    exact Spec.map_id _
  inv_hom_id := by
    change affineMap (coordinateEquiv (k := k) R r hr ht).symm.toAlgHom ≫ affineMap (coordinateEquiv (k := k) R r hr ht).toAlgHom = _
    rw [← affineMap_comp]
    have he : (coordinateEquiv (k := k) R r hr ht).symm.toAlgHom.comp (coordinateEquiv (k := k) R r hr ht).toAlgHom =
        AlgHom.id k (AdditiveGroupScheme.Ring k) := by ext x; simp
    rw [he]
    apply Over.OverMorphism.ext
    exact Spec.map_id _

include hr in
theorem gaIso_group (ht : Transcendental k r) :
    letI := group (k := k) R r hr
    IsMonHom (gaIso (k := k) R r hr ht).hom ∧ IsMonHom (gaIso (k := k) R r hr ht).inv := by
  letI := group (k := k) R r hr
  letI : IsMonHom (gaIso (k := k) R r hr ht).hom := inclusion_isMonHom (k := k) R r hr
  exact ⟨inferInstance,CategoryTheory.instIsMonHomInvOfHom _⟩

include hr in
/-- Image is finite OR its closed inclusion is a group iso.
The finite branch keeps nonreduced H and does not assert image flatness. -/
theorem finite_or_ga :
    letI := group (k := k) R r hr
    IsFinite (affine (A := k) (algebra (k := k) R r)).hom ∨
    ∃ e : affine (A := k) (algebra (k := k) R r) ≅ AdditiveGroupScheme.object k,
      e.hom = inclusion (k := k) R r ∧ IsMonHom e.hom ∧ IsMonHom e.inv := by
  letI := group (k := k) R r hr
  classical
  by_cases hi : IsAlgebraic k r
  · exact Or.inl (image_finite (k := k) R r hi.isIntegral)
  · have ht : Transcendental k r := hi
    exact Or.inr ⟨gaIso (k := k) R r hr ht,rfl,gaIso_group (k := k) R r hr ht⟩

section GaQuotient
local instance imageSourceAffine : IsAffine (affine (A := k) R).left :=
  inferInstanceAs (IsAffine (Spec (CommRingCat.of R)))
local instance imageAlgebraAffine : IsAffine (affine (A := k) (algebra (k := k) R r)).left :=
  inferInstanceAs (IsAffine (Spec (CommRingCat.of (algebra (k := k) R r))))
variable [LocallyOfFiniteType (affine (A := k) R).hom]
local instance imageGaFT : LocallyOfFiniteType (AdditiveGroupScheme.object k).hom :=
  AdditiveGroupScheme.projection_finiteType k
local instance imageGaSmooth : Smooth (AdditiveGroupScheme.object k).hom :=
  AdditiveGroupScheme.projection_smooth k

include hr in
/-- Projection is faithfully flat in the Ga branch, without source
reducedness or smoothness. The finite nonreduced branch is separate. -/
theorem projection_flat_surjective_of_transcendental (ht : Transcendental k r) :
    Flat (projection (k := k) R r).left ∧ Surjective (projection (k := k) R r).left := by
  letI := group (k := k) R r hr
  letI := AffineHopf.hopf (k := k) R
  letI : IsMonHom (AffinePrimitiveAdditiveMap.map R r) :=
    AffinePrimitiveAdditiveMap.primitive_isMonHom R r ((AffineHopf.primitive_iff R r).mpr hr)
  have hi : Function.Injective (NaiveOrthogonal.affineOverHomEquiv (AdditiveGroupScheme.Ring k)
      (affine (A := k) R) (AffinePrimitiveAdditiveMap.map R r)) := by
    rw [AffinePrimitiveAdditiveMap.map,AffinePrimitiveAdditiveMap.primitive_coordinates_affineMap]
    exact (AffinePrimitiveAdditiveMap.coeff_injective R).comp
      (PrimitiveGaCoordinateInjection.injective R r (transcendental_iff_injective.mp ht))
  obtain ⟨hf,hs⟩ := InjectiveSmoothTargetGroupFlat.flat_surjective (AdditiveGroupScheme.Ring k) _ hi
  letI : Flat (AffinePrimitiveAdditiveMap.map R r).left := hf
  letI : Surjective (AffinePrimitiveAdditiveMap.map R r).left := hs
  let e := gaIso (k := k) R r hr ht
  have hq : projection (k := k) R r = AffinePrimitiveAdditiveMap.map R r ≫ e.inv := by
    calc
      projection (k := k) R r = projection (k := k) R r ≫ (e.hom ≫ e.inv) := by
        rw [Iso.hom_inv_id,Category.comp_id]
      _ = AffinePrimitiveAdditiveMap.map R r ≫ e.inv := by
        change projection (k := k) R r ≫ (inclusion (k := k) R r ≫ e.inv) = _
        rw [← Category.assoc,factor_triangle (k := k) R r hr]
  rw [hq]
  change Flat (_ ≫ _) ∧ Surjective (_ ≫ _)
  exact ⟨inferInstance,inferInstance⟩

include hr in
theorem projection_gamma_faithfullyFlat_of_transcendental (ht : Transcendental k r) :
    (NaiveOrthogonal.globalPullback (projection (k := k) R r)).toRingHom.FaithfullyFlat :=
  (Flat.flat_and_surjective_iff_faithfullyFlat_of_isAffine _).mp
    (projection_flat_surjective_of_transcendental (k := k) R r hr ht)

include hr in
/-- Finite image OR Ga group iso AND same projection Gamma FF. -/
theorem finite_or_ga_faithful_projection :
    letI := group (k := k) R r hr
    IsFinite (affine (A := k) (algebra (k := k) R r)).hom ∨
    ∃ e : affine (A := k) (algebra (k := k) R r) ≅ AdditiveGroupScheme.object k,
      e.hom = inclusion (k := k) R r ∧ IsMonHom e.hom ∧ IsMonHom e.inv ∧
      (NaiveOrthogonal.globalPullback (projection (k := k) R r)).toRingHom.FaithfullyFlat := by
  letI := group (k := k) R r hr
  classical
  by_cases hi : IsAlgebraic k r
  · exact Or.inl (image_finite (k := k) R r hi.isIntegral)
  · have ht : Transcendental k r := hi
    exact Or.inr ⟨gaIso (k := k) R r hr ht,rfl,(gaIso_group (k := k) R r hr ht).1,
      (gaIso_group (k := k) R r hr ht).2,projection_gamma_faithfullyFlat_of_transcendental (k := k) R r hr ht⟩
end GaQuotient
end LocalDensityMass.PrimitiveImageAlgebra
