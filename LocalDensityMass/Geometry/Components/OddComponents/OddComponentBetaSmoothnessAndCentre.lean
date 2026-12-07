import LocalDensityMass.Geometry.Components.OddComponents.OddComponentFieldGenerationSmoothnessAndCentre
import LocalDensityMass.Geometry.Components.ComponentSchemes.UBinaryComponentsSmoothnessAndCentre

/-! U-label odd generation and component-beta bound. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory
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
local instance nativeOddBetaUGroup : GrpObj (L.residualReducedKernelObject D m hm) :=
  L.residualReducedKernelGroup D m hm
local instance nativeOddBetaUAffine : IsAffine (L.residualReducedKernelObject D m hm).left :=
  (L.residualReducedKernel_geometry D m hm).1
local instance nativeOddBetaUFinite : LocallyOfFiniteType (L.residualReducedKernelObject D m hm).hom :=
  (L.residualReducedKernel_geometry D m hm).2.1
local instance nativeOddBetaPiUGroup : GrpObj (L.reducedKernelComponentInvariantScheme D m hm) :=
  L.reducedKernelComponentTargetGroup D m hm
local instance nativeOddBetaPiGGroup : GrpObj (L.componentTargetObject D m) :=
  L.componentTargetGroup D m
local instance nativeOddBetaLabelsGroup : Group
    (ComponentGalois.Labels (K := AlgebraicClosure κ) (L.residualReducedKernelObject D m hm)) :=
  Con.group (ComponentPointGroup.congruence
    (ComponentGalois.fibre (K := AlgebraicClosure κ) (L.residualReducedKernelObject D m hm)))
local instance nativeOddBetaLabelsFinite : Finite
    (ComponentGalois.Labels (K := AlgebraicClosure κ) (L.residualReducedKernelObject D m hm)) :=
  GeometricComponentModel.labelsFinite _
local instance nativeOddBetaLabelsFintype : Fintype
    (ComponentGalois.Labels (K := AlgebraicClosure κ) (L.residualReducedKernelObject D m hm)) :=
  Fintype.ofFinite _
local instance nativeOddBetaLabelsDecidable : DecidableEq
    (ComponentGalois.Labels (K := AlgebraicClosure κ) (L.residualReducedKernelObject D m hm)) :=
  Classical.decEq _
local instance nativeOddBetaFunctionGroup : GrpObj (AffineEtaleReduction.affine (A := κ)
    (ComponentGalois.Labels (K := AlgebraicClosure κ) (L.residualReducedKernelObject D m hm) → κ)) :=
  FiniteFunctionGroup.schemeGroup
include Smoothness ReductiveGroups in
local instance nativeOddBetaConstantHom : IsMonHom (L.uConstantComponentSchemeIsoOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups).hom :=
  (L.uConstantComponentSchemeIso_group_of_smoothness_and_centre D m hm Smoothness ReductiveGroups).1

def uComponentRationalEquivOfSmoothnessAndCentre :
    ComponentGalois.Labels (K := AlgebraicClosure κ) (L.residualReducedKernelObject D m hm) ≃*
      (AffineEtaleReduction.affine (A := κ) κ ⟶ L.reducedKernelComponentInvariantScheme D m hm) := by
  let ev : ComponentGalois.Labels (K := AlgebraicClosure κ) (L.residualReducedKernelObject D m hm) →*
      (AffineEtaleReduction.affine (A := κ) κ ⟶ AffineEtaleReduction.affine (A := κ)
        (ComponentGalois.Labels (K := AlgebraicClosure κ) (L.residualReducedKernelObject D m hm) → κ)) :=
    FiniteFunctionGroup.evaluationFieldHom (k := κ) (E := κ)
  exact (MulEquiv.ofBijective ev
    ⟨FiniteFunctionGroup.evaluationFieldHom_injective,FiniteFunctionGroup.evaluationFieldHom_surjective⟩).trans
      (ScalarFiber.postIsoPoints (L.uConstantComponentSchemeIsoOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups)
        (AffineEtaleReduction.affine (A := κ) κ))

def oddUComponentLabelOfSmoothnessAndCentre (i : ↑(L.oddResidualIndices D)) :
    ComponentGalois.Labels (K := AlgebraicClosure κ) (L.residualReducedKernelObject D m hm) :=
  (L.uComponentRationalEquivOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups).symm
    (L.oddUComponentPointOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups i)

theorem oddUComponentLabel_value_of_smoothness_and_centre (i : ↑(L.oddResidualIndices D)) :
    L.uComponentRationalEquivOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups
      (L.oddUComponentLabelOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups i) =
        L.oddUComponentPointOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups i :=
  (L.uComponentRationalEquivOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups).apply_symm_apply _

theorem oddUComponentLabels_generate_of_smoothness_and_centre :
    Subgroup.closure (Set.range (L.oddUComponentLabelOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups)) = ⊤ := by
  let e := L.uComponentRationalEquivOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups
  let H := Subgroup.closure (Set.range (L.oddUComponentLabelOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups))
  have hg : Subgroup.closure (Set.range (L.oddUComponentPointOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups)) = ⊤ := by
    have h := L.oddUComponent_field_generated_of_smoothness_and_centre D m hm Smoothness ReductiveGroups κ
    have hid : AffineEtaleReduction.affineMap (Algebra.ofId κ κ) = 𝟙 (AffineEtaleReduction.affine (A := κ) κ) := by
      apply Over.OverMorphism.ext
      exact Spec.map_id _
    simpa only [hid,Category.id_comp] using h
  have hle : Subgroup.closure (Set.range (L.oddUComponentPointOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups)) ≤ H.map e.toMonoidHom := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨_,Subgroup.subset_closure ⟨i,rfl⟩,L.oddUComponentLabel_value_of_smoothness_and_centre D m hm Smoothness ReductiveGroups i⟩
  apply top_unique
  intro c _
  obtain ⟨d,hd,hdc⟩ := hle (hg ▸ Subgroup.mem_top (e c))
  exact e.injective hdc ▸ hd

theorem uComponentBeta_le_odd_of_smoothness_and_centre :
    L.uComponentBetaOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups ≤ (L.oddResidualIndices D).card := by
  letI : CommGroup (ComponentGalois.Labels (K := AlgebraicClosure κ) (L.residualReducedKernelObject D m hm)) :=
    L.uComponentCommGroupOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups
  letI : AddCommGroup (Additive (ComponentGalois.Labels (K := AlgebraicClosure κ) (L.residualReducedKernelObject D m hm))) :=
    @Additive.addCommGroup _ (L.uComponentCommGroupOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups)
  letI : Module (ZMod 2) (Additive (ComponentGalois.Labels (K := AlgebraicClosure κ) (L.residualReducedKernelObject D m hm))) :=
    FiniteBooleanGroup.module (C := ComponentGalois.Labels (K := AlgebraicClosure κ) (L.residualReducedKernelObject D m hm))
      (L.uComponent_mul_self_of_smoothness_and_centre D m hm Smoothness ReductiveGroups)
  simpa only [uComponentBetaOfSmoothnessAndCentre,Fintype.card_coe] using (FiniteBooleanGroup.beta_le
    (L.uComponent_mul_self_of_smoothness_and_centre D m hm Smoothness ReductiveGroups)
    (L.oddUComponentLabelOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups)
    (L.oddUComponentLabels_generate_of_smoothness_and_centre D m hm Smoothness ReductiveGroups))
end LocalDensityMass.BasedLattice
