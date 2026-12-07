import LocalDensityMass.Geometry.Components.ComponentSchemes.UComponentSchemeSectionSmoothnessAndCentre
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.SectionSchemeProduct
import LocalDensityMass.Foundations.Smoothness.IdentityNumericAffineSpaceSmoothness

/-! Same U variety product. Pi0(U), direct Lang section and
whole U0 identity kernel remain. No group product or binary classification. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
  (Smoothness : ClassicalCriteria.ClassicalSmoothness.TangentSmoothnessCriterion (AlgebraicClosure κ))
  (ReductiveGroups : ClassicalCriteria.ReductiveCentre.Criterion κ)
local instance nativeUVarietyProductUGroup : GrpObj (L.residualReducedKernelObject D m hm) :=
  L.residualReducedKernelGroup D m hm
local instance nativeProductPiGroup : GrpObj (L.reducedKernelComponentInvariantScheme D m hm) :=
  L.reducedKernelComponentTargetGroup D m hm
local instance nativeProductProjectionHom : IsMonHom (L.reducedKernelComponentProjection D m hm) :=
  L.reducedKernelComponentProjection_isMonHom D m hm
local instance nativeProductIdentityClosed : IsClosedImmersion (L.reducedKernelIdentityInclusion D m hm).left :=
  L.reducedKernelIdentityInclusion_closed D m hm
local instance nativeProductIdentityMono : Mono (L.reducedKernelIdentityInclusion D m hm) :=
  Over.mono_of_mono_left _
include Smoothness ReductiveGroups

/-- U0-times-pi0(U) scheme product from direct Lang. -/
def uVarietyProductIsoOfSmoothnessAndCentre :
    L.reducedKernelIdentityObject D m hm ⊗
      L.reducedKernelComponentInvariantScheme D m hm ≅
      L.residualReducedKernelObject D m hm :=
  SectionSchemeProduct.iso (L.reducedKernelComponentProjection D m hm)
    (L.reducedKernelIdentityInclusion D m hm)
    (L.reducedKernelIdentityInclusion_identity D m hm)
    (L.reducedKernelIdentity_allScheme_factor D m hm)
    (L.uComponentSchemeSectionOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups)
    (L.uComponentSchemeSection_right_of_smoothness_and_centre D m hm Smoothness ReductiveGroups)

theorem uVarietyProductIso_hom_of_smoothness_and_centre :
    (L.uVarietyProductIsoOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups).hom =
      (snd _ _ ≫ L.uComponentSchemeSectionOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups) *
        (fst _ _ ≫ L.reducedKernelIdentityInclusion D m hm) := rfl

theorem uVarietyProductIso_inv_inclusion_of_smoothness_and_centre :
    (L.uVarietyProductIsoOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups).inv ≫ fst _ _ ≫
        L.reducedKernelIdentityInclusion D m hm =
      (L.reducedKernelComponentProjection D m hm ≫
        L.uComponentSchemeSectionOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups)⁻¹ *
          𝟙 (L.residualReducedKernelObject D m hm) :=
  SectionSchemeProduct.iso_inv_inclusion _ _ _ _ _ _

theorem uVarietyProductIso_projection_of_smoothness_and_centre :
    (L.uVarietyProductIsoOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups).hom ≫
      L.reducedKernelComponentProjection D m hm = snd _ _ :=
  SectionSchemeProduct.multiplication_projection _ _
    (L.reducedKernelIdentityInclusion_identity D m hm) _
    (L.uComponentSchemeSection_right_of_smoothness_and_centre D m hm Smoothness ReductiveGroups)

theorem uVarietyProductIso_left_inverse_of_smoothness_and_centre :
    (L.uVarietyProductIsoOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups).hom ≫
      (L.uVarietyProductIsoOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups).inv = 𝟙 _ :=
  (L.uVarietyProductIsoOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups).hom_inv_id

theorem uVarietyProductIso_right_inverse_of_smoothness_and_centre :
    (L.uVarietyProductIsoOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups).inv ≫
      (L.uVarietyProductIsoOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups).hom = 𝟙 _ :=
  (L.uVarietyProductIsoOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups).inv_hom_id

/-- The variety product with affine-space dimension `d - dim H`. -/
def uVarietyAffineProductIsoOfSmoothnessAndCentre :
    FiniteAffineSpaceCoordinates.coordinateAlgebra κ
      (n * (n - 1) / 2 - ∑ j : ↑(L.residualIndices D),
        L.residualDimension D j.val * (L.residualDimension D j.val - 1) / 2) ⊗
      L.reducedKernelComponentInvariantScheme D m hm ≅
      L.residualReducedKernelObject D m hm :=
  (tensorIso (L.u0NumericAffineSpaceIsoOfSmoothness D m hm Smoothness).symm
    (Iso.refl _)).trans (L.uVarietyProductIsoOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups)

theorem uVarietyAffineProductIso_hom_of_smoothness_and_centre :
    (L.uVarietyAffineProductIsoOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups).hom =
      tensorHom (L.u0NumericAffineSpaceIsoOfSmoothness D m hm Smoothness).inv (𝟙 _) ≫
        (L.uVarietyProductIsoOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups).hom := rfl

theorem uVarietyAffineProductIso_inv_of_smoothness_and_centre :
    (L.uVarietyAffineProductIsoOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups).inv =
      (L.uVarietyProductIsoOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups).inv ≫
        tensorHom (L.u0NumericAffineSpaceIsoOfSmoothness D m hm Smoothness).hom (𝟙 _) := rfl

theorem uVarietyAffineProductIso_left_inverse_of_smoothness_and_centre :
    (L.uVarietyAffineProductIsoOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups).hom ≫
      (L.uVarietyAffineProductIsoOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups).inv = 𝟙 _ :=
  (L.uVarietyAffineProductIsoOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups).hom_inv_id

theorem uVarietyAffineProductIso_right_inverse_of_smoothness_and_centre :
    (L.uVarietyAffineProductIsoOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups).inv ≫
      (L.uVarietyAffineProductIsoOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups).hom = 𝟙 _ :=
  (L.uVarietyAffineProductIsoOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups).inv_hom_id
end LocalDensityMass.BasedLattice
