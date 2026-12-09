import LocalDensityMass.Foundations.FiniteGroups.FiniteConstantClosedCoordinates
import LocalDensityMass.Geometry.Components.KernelComparison.ComponentExactnessSmoothnessAndCentre
import LocalDensityMass.Manuscript.Section04.ConstantComponentScheme

/-! Same U component constancy through the whole component-kernel
comparison. The smoothness and centre criteria enter as explicit hypotheses.
All coordinate/evaluation/group maps and both inverse laws remain. -/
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
local instance uConstantSmoothnessAndCentreUGroup : GrpObj (L.residualReducedKernelObject D m hm) := L.residualReducedKernelGroup D m hm
local instance uConstantSmoothnessAndCentreUAffine : IsAffine (L.residualReducedKernelObject D m hm).left := (L.residualReducedKernel_geometry D m hm).1
local instance uConstantSmoothnessAndCentreUFT : LocallyOfFiniteType (L.residualReducedKernelObject D m hm).hom := (L.residualReducedKernel_geometry D m hm).2.1
local instance uConstantSmoothnessAndCentrePiUGroup : GrpObj (L.reducedKernelComponentInvariantScheme D m hm) := L.reducedKernelComponentTargetGroup D m hm
local instance uConstantSmoothnessAndCentrePiGGroup : GrpObj (L.componentTargetObject D m) := L.componentTargetGroup D m
local instance uConstantSmoothnessAndCentrePiHGroup : GrpObj (L.residualComponentObject D) := L.residualComponentGroup D
local instance uConstantSmoothnessAndCentreRightHom : IsMonHom (L.ambientComponentsToResidual D m hm) := L.ambientComponentsToResidual_isMonHom D m hm
local instance uConstantSmoothnessAndCentreLabels : Group (L.geometricComponentGroup D m) := L.componentGroupStructure D m
local instance uConstantSmoothnessAndCentreFinite : Finite (L.geometricComponentGroup D m) := L.componentGroup_finite D m
local instance uConstantSmoothnessAndCentreFintype : Fintype (L.geometricComponentGroup D m) := Fintype.ofFinite _
local instance uConstantSmoothnessAndCentreDecidable : DecidableEq (L.geometricComponentGroup D m) := Classical.decEq _

include Smoothness ReductiveGroups in
/-- U-component inclusion is CLOSED, using the kernel iso. -/
theorem reducedKernelComponentsToAmbient_closed_of_smoothness_and_centre :
    IsClosedImmersion (L.reducedKernelComponentsToAmbient D m hm).left := by
  rw [← L.componentKernelComparison_triangle D m hm]
  letI := L.componentKernelComparison_isIso_of_smoothness_and_centre D m hm Smoothness ReductiveGroups
  change IsClosedImmersion ((L.componentKernelComparison D m hm).left ≫ _)
  letI := GroupSchemeKernel.inclusion_closed (L.ambientComponentsToResidual D m hm)
  infer_instance

def uComponentConstantInclusionOfSmoothnessAndCentre : L.reducedKernelComponentInvariantScheme D m hm ⟶
    AffineEtaleReduction.affine (A := κ) (L.geometricComponentGroup D m → κ) :=
  L.reducedKernelComponentsToAmbient D m hm ≫ (L.constantComponentSchemeIso D m hm).inv

include Smoothness ReductiveGroups in
theorem uComponentConstantInclusion_closed_of_smoothness_and_centre : IsClosedImmersion (L.uComponentConstantInclusionOfSmoothnessAndCentre D m hm).left := by
  letI := L.reducedKernelComponentsToAmbient_closed_of_smoothness_and_centre D m hm Smoothness ReductiveGroups
  change IsClosedImmersion ((L.reducedKernelComponentsToAmbient D m hm).left ≫ _)
  infer_instance

include Smoothness ReductiveGroups in
/-- Every U invariant coefficient lies in kappa at every true class. Its closed coordinate quotient supplies the lift internally. -/
theorem uComponent_coefficient_of_smoothness_and_centre
    (f : L.reducedKernelComponentInvariantAlgebra D m hm)
    (c : ComponentGalois.Labels (K := AlgebraicClosure κ) (L.residualReducedKernelObject D m hm)) :
    ∃ a : κ, algebraMap κ (AlgebraicClosure κ) a = f.val c := by
  let j : AffineEtaleReduction.affine (A := κ)
      (L.reducedKernelComponentInvariantAlgebra D m hm) ⟶
      AffineEtaleReduction.affine (A := κ) (L.geometricComponentGroup D m → κ) :=
    L.uComponentConstantInclusionOfSmoothnessAndCentre D m hm
  letI : IsClosedImmersion j.left :=
    L.uComponentConstantInclusion_closed_of_smoothness_and_centre D m hm Smoothness ReductiveGroups
  exact FiniteFunctionGroup.closed_field_coefficient
    (k := κ) (R := L.reducedKernelComponentInvariantAlgebra D m hm)
    (C := L.geometricComponentGroup D m) (K := AlgebraicClosure κ) j
    (ComponentGalois.evaluationHom (K := AlgebraicClosure κ)
      (L.residualReducedKernelObject D m hm) c) f

include Smoothness ReductiveGroups in
theorem uComponent_class_fixed_of_smoothness_and_centre (σ : AlgebraicClosure κ ≃ₐ[κ] AlgebraicClosure κ)
    (c : ComponentGalois.Labels (K := AlgebraicClosure κ) (L.residualReducedKernelObject D m hm)) :
    ComponentGalois.componentMulEquiv (L.residualReducedKernelObject D m hm) σ c = c :=
  ComponentGalois.constant_class_fixed _ (L.uComponent_coefficient_of_smoothness_and_centre D m hm Smoothness ReductiveGroups) σ c

include Smoothness ReductiveGroups in
def uConstantComponentAlgEquivOfSmoothnessAndCentre : L.reducedKernelComponentInvariantAlgebra D m hm ≃ₐ[κ]
    (ComponentGalois.Labels (K := AlgebraicClosure κ) (L.residualReducedKernelObject D m hm) → κ) :=
  ComponentGalois.constantAlgEquiv _ (L.uComponent_coefficient_of_smoothness_and_centre D m hm Smoothness ReductiveGroups)

include Smoothness ReductiveGroups in
theorem uConstantComponentAlgEquiv_value_of_smoothness_and_centre (f : L.reducedKernelComponentInvariantAlgebra D m hm)
    (c : ComponentGalois.Labels (K := AlgebraicClosure κ) (L.residualReducedKernelObject D m hm)) :
    algebraMap κ (AlgebraicClosure κ) (L.uConstantComponentAlgEquivOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups f c) = f.val c :=
  ComponentGalois.constantCoordinates_value _ (L.uComponent_coefficient_of_smoothness_and_centre D m hm Smoothness ReductiveGroups) f c

local instance uConstantSmoothnessAndCentreGroup : Group (ComponentGalois.Labels (K := AlgebraicClosure κ) (L.residualReducedKernelObject D m hm)) :=
  Con.group (ComponentPointGroup.congruence (ComponentGalois.fibre (K := AlgebraicClosure κ) (L.residualReducedKernelObject D m hm)))
local instance schemeUConstantSmoothnessAndCentreFinite : Finite (ComponentGalois.Labels (K := AlgebraicClosure κ) (L.residualReducedKernelObject D m hm)) := GeometricComponentModel.labelsFinite _
local instance schemeUConstantSmoothnessAndCentreFintype : Fintype (ComponentGalois.Labels (K := AlgebraicClosure κ) (L.residualReducedKernelObject D m hm)) := Fintype.ofFinite _
local instance schemeUConstantSmoothnessAndCentreDecidable : DecidableEq (ComponentGalois.Labels (K := AlgebraicClosure κ) (L.residualReducedKernelObject D m hm)) := Classical.decEq _
local instance uConstantSmoothnessAndCentreFunctionGroup : GrpObj (AffineEtaleReduction.affine (A := κ)
    (ComponentGalois.Labels (K := AlgebraicClosure κ) (L.residualReducedKernelObject D m hm) → κ)) := FiniteFunctionGroup.schemeGroup

include Smoothness ReductiveGroups in
def uConstantComponentSchemeIsoOfSmoothnessAndCentre : AffineEtaleReduction.affine (A := κ)
    (ComponentGalois.Labels (K := AlgebraicClosure κ) (L.residualReducedKernelObject D m hm) → κ) ≅
      L.reducedKernelComponentInvariantScheme D m hm :=
  ComponentGalois.constantSchemeIso _ (L.uComponent_coefficient_of_smoothness_and_centre D m hm Smoothness ReductiveGroups)

include Smoothness ReductiveGroups in
theorem uConstantComponentSchemeIso_group_of_smoothness_and_centre : IsMonHom (L.uConstantComponentSchemeIsoOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups).hom ∧
    IsMonHom (L.uConstantComponentSchemeIsoOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups).inv :=
  ⟨ComponentGalois.constantSchemeIso_isMonHom _ _,ComponentGalois.constantSchemeIso_inv_isMonHom _ _⟩
end LocalDensityMass.BasedLattice
