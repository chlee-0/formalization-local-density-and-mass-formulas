import LocalDensityMass.Geometry.Components.ComponentSchemes.UConstantComponentsSmoothnessAndCentre
import LocalDensityMass.Geometry.Components.ComponentSchemes.UComponentLangCore
import LocalDensityMass.Foundations.FiniteGroups.FiniteConstantSchemeMaps

/-! Lang's theorem supplies representatives in the kernel component torsors
under the smoothness and centre criteria. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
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
local instance nativeSectionUGroup : GrpObj (L.residualReducedKernelObject D m hm) :=
  L.residualReducedKernelGroup D m hm
local instance nativeSectionUFinite : LocallyOfFiniteType (L.residualReducedKernelObject D m hm).hom :=
  (L.residualReducedKernel_geometry D m hm).2.1
local instance nativeSectionUAffine : IsAffine (L.residualReducedKernelObject D m hm).left :=
  (L.residualReducedKernel_geometry D m hm).1

include Smoothness ReductiveGroups in
def uComponentLangRepresentativeOfSmoothnessAndCentre
    (c : ComponentGalois.Labels (K := AlgebraicClosure κ)
      (L.residualReducedKernelObject D m hm)) :
    AffineEtaleReduction.affine (A := κ) κ ⟶ L.residualReducedKernelObject D m hm :=
  (ConnectedOpenGroupImage.baseIso (k := κ)).hom ≫
    L.uComponentLangRepresentative D m hm
      ((ConnectedOpenGroupImage.baseIso (k := κ)).inv ≫
        AffineEtaleReduction.affineMap (Pi.evalAlgHom κ (fun _ => κ) c) ≫
        (L.uConstantComponentSchemeIsoOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups).hom)

include Smoothness ReductiveGroups in
theorem uComponentLangRepresentative_component_of_smoothness_and_centre
    (c : ComponentGalois.Labels (K := AlgebraicClosure κ)
      (L.residualReducedKernelObject D m hm)) :
    L.uComponentLangRepresentativeOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups c ≫
      L.reducedKernelComponentProjection D m hm =
      AffineEtaleReduction.affineMap (Pi.evalAlgHom κ (fun _ => κ) c) ≫
        (L.uConstantComponentSchemeIsoOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups).hom := by
  rw [uComponentLangRepresentativeOfSmoothnessAndCentre,Category.assoc,
    L.uComponentLangRepresentative_component,← Category.assoc,Iso.hom_inv_id,Category.id_comp]

include Smoothness ReductiveGroups in
def uComponentSectionCoordinatesOfSmoothnessAndCentre :
    NaiveOrthogonal.globalRing (L.residualReducedKernelObject D m hm) →ₐ[κ]
      (ComponentGalois.Labels (K := AlgebraicClosure κ)
        (L.residualReducedKernelObject D m hm) → κ) :=
  FiniteFunctionScheme.familyCoordinates _
    (L.uComponentLangRepresentativeOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups)

include Smoothness ReductiveGroups in
theorem uComponentSectionCoordinates_value_of_smoothness_and_centre
    (r : NaiveOrthogonal.globalRing (L.residualReducedKernelObject D m hm))
    (c : ComponentGalois.Labels (K := AlgebraicClosure κ)
      (L.residualReducedKernelObject D m hm)) :
    L.uComponentSectionCoordinatesOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups r c =
      AffineEtaleReduction.coordinates
        (NaiveOrthogonal.globalRing (L.residualReducedKernelObject D m hm))
        (L.uComponentLangRepresentativeOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups c ≫
          (ComponentAffine.globalIso (L.residualReducedKernelObject D m hm)).hom) r := rfl

include Smoothness ReductiveGroups in
def uComponentFamilyMapOfSmoothnessAndCentre :
    AffineEtaleReduction.affine (A := κ)
      (ComponentGalois.Labels (K := AlgebraicClosure κ)
        (L.residualReducedKernelObject D m hm) → κ) ⟶
      L.residualReducedKernelObject D m hm :=
  FiniteFunctionScheme.familyMap _
    (L.uComponentLangRepresentativeOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups)

include Smoothness ReductiveGroups in
theorem uComponentFamilyMap_evaluation_of_smoothness_and_centre
    (c : ComponentGalois.Labels (K := AlgebraicClosure κ)
      (L.residualReducedKernelObject D m hm)) :
    AffineEtaleReduction.affineMap (Pi.evalAlgHom κ (fun _ => κ) c) ≫
      L.uComponentFamilyMapOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups =
      L.uComponentLangRepresentativeOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups c :=
  FiniteFunctionScheme.familyMap_evaluation _ _ c

include Smoothness ReductiveGroups in
def uComponentSchemeSectionOfSmoothnessAndCentre :
    L.reducedKernelComponentInvariantScheme D m hm ⟶
      L.residualReducedKernelObject D m hm :=
  (L.uConstantComponentSchemeIsoOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups).inv ≫
    L.uComponentFamilyMapOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups

include Smoothness ReductiveGroups in
theorem uComponentSchemeSection_right_of_smoothness_and_centre :
    L.uComponentSchemeSectionOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups ≫
      L.reducedKernelComponentProjection D m hm = 𝟙 _ := by
  have h := FiniteFunctionScheme.familyMap_section
    (L.residualReducedKernelObject D m hm)
    (L.uComponentLangRepresentativeOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups)
    (L.reducedKernelComponentProjection D m hm ≫
      (L.uConstantComponentSchemeIsoOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups).inv)
    (by intro c
        rw [← Category.assoc,
          L.uComponentLangRepresentative_component_of_smoothness_and_centre,
          Category.assoc,Iso.hom_inv_id,Category.comp_id])
  apply (cancel_mono (L.uConstantComponentSchemeIsoOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups).inv).mp
  rw [uComponentSchemeSectionOfSmoothnessAndCentre,uComponentFamilyMapOfSmoothnessAndCentre,Category.assoc,
    Category.assoc,h,Category.comp_id,Category.id_comp]
include Smoothness ReductiveGroups in
theorem uComponent_allScheme_surjective_of_smoothness_and_centre
    (X : Over (NaiveOrthogonal.Base (A := κ))) : Function.Surjective
    (fun p : X ⟶ L.residualReducedKernelObject D m hm =>
      p ≫ L.reducedKernelComponentProjection D m hm) := by
  intro a
  refine ⟨a ≫ L.uComponentSchemeSectionOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups, ?_⟩
  dsimp only
  rw [Category.assoc,L.uComponentSchemeSection_right_of_smoothness_and_centre,Category.comp_id]

end LocalDensityMass.BasedLattice
