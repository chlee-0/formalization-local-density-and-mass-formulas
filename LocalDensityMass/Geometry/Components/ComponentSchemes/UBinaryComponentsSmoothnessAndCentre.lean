import LocalDensityMass.Foundations.FiniteGroups.FiniteBooleanGroupCore
import LocalDensityMass.Geometry.Components.ComponentSchemes.UConstantComponentsSmoothnessAndCentre
import LocalDensityMass.Manuscript.Section04.ReflectionCentrality

/-! Same pi0(U) is a constant elementary-two group scheme.
Its finite basis is constructed internally. Odd generation is separate. -/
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
local instance nativeBinaryUGroup : GrpObj (L.residualReducedKernelObject D m hm) :=
  L.residualReducedKernelGroup D m hm
local instance nativeBinaryUAffine : IsAffine (L.residualReducedKernelObject D m hm).left :=
  (L.residualReducedKernel_geometry D m hm).1
local instance nativeBinaryUFinite : LocallyOfFiniteType (L.residualReducedKernelObject D m hm).hom :=
  (L.residualReducedKernel_geometry D m hm).2.1
local instance nativeBinaryPiUGroup : GrpObj (L.reducedKernelComponentInvariantScheme D m hm) :=
  L.reducedKernelComponentTargetGroup D m hm
local instance nativeBinaryPiGGroup : GrpObj (L.componentTargetObject D m) :=
  L.componentTargetGroup D m
local instance nativeBinaryLabelsGroup : Group
    (ComponentGalois.Labels (K := AlgebraicClosure κ) (L.residualReducedKernelObject D m hm)) :=
  Con.group (ComponentPointGroup.congruence
    (ComponentGalois.fibre (K := AlgebraicClosure κ) (L.residualReducedKernelObject D m hm)))
local instance nativeBinaryLabelsFinite : Finite
    (ComponentGalois.Labels (K := AlgebraicClosure κ) (L.residualReducedKernelObject D m hm)) :=
  GeometricComponentModel.labelsFinite _
local instance nativeBinaryLabelsFintype : Fintype
    (ComponentGalois.Labels (K := AlgebraicClosure κ) (L.residualReducedKernelObject D m hm)) :=
  Fintype.ofFinite _
local instance nativeBinaryLabelsDecidable : DecidableEq
    (ComponentGalois.Labels (K := AlgebraicClosure κ) (L.residualReducedKernelObject D m hm)) :=
  Classical.decEq _
local instance nativeBinaryGLabels : Group (L.geometricComponentGroup D m) := L.componentGroupStructure D m
local instance nativeBinaryGFinite : Finite (L.geometricComponentGroup D m) := L.componentGroup_finite D m
local instance nativeBinaryGFintype : Fintype (L.geometricComponentGroup D m) := Fintype.ofFinite _
local instance nativeBinaryGDecidable : DecidableEq (L.geometricComponentGroup D m) := Classical.decEq _
local instance nativeBinaryFunctionUGroup : GrpObj (AffineEtaleReduction.affine (A := κ)
    (ComponentGalois.Labels (K := AlgebraicClosure κ) (L.residualReducedKernelObject D m hm) → κ)) :=
  FiniteFunctionGroup.schemeGroup
local instance nativeBinaryFunctionGGroup : GrpObj (AffineEtaleReduction.affine (A := κ)
    (L.geometricComponentGroup D m → κ)) := L.constantComponentGroup D m
include Smoothness ReductiveGroups
local instance nativeBinaryUConstantHom :
    IsMonHom (L.uConstantComponentSchemeIsoOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups).hom :=
  (L.uConstantComponentSchemeIso_group_of_smoothness_and_centre D m hm Smoothness ReductiveGroups).1
local instance nativeBinaryAmbientInclusionHom :
    IsMonHom (L.uComponentConstantInclusionOfSmoothnessAndCentre D m hm) := by
  change IsMonHom (L.reducedKernelComponentsToAmbient D m hm ≫
    (L.constantComponentSchemeIso D m hm).inv)
  letI := L.reducedKernelComponentsToAmbient_isMonHom D m hm
  letI := L.constantComponentSchemeIso_inv_isMonHom D m hm
  exact CategoryTheory.instIsMonHomComp _ _
private theorem nativeBinaryAmbientInclusionMono :
    Mono (L.uComponentConstantInclusionOfSmoothnessAndCentre D m hm) := by
  letI := L.uComponentConstantInclusion_closed_of_smoothness_and_centre D m hm Smoothness ReductiveGroups
  exact Over.mono_of_mono_left _

def uConstantAmbientMapOfSmoothnessAndCentre :
    AffineEtaleReduction.affine (A := κ)
      (ComponentGalois.Labels (K := AlgebraicClosure κ) (L.residualReducedKernelObject D m hm) → κ) ⟶
      AffineEtaleReduction.affine (A := κ) (L.geometricComponentGroup D m → κ) :=
  (L.uConstantComponentSchemeIsoOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups).hom ≫
    L.uComponentConstantInclusionOfSmoothnessAndCentre D m hm
local instance nativeBinaryAmbientMapHom :
    IsMonHom (L.uConstantAmbientMapOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups) := by
  change IsMonHom ((L.uConstantComponentSchemeIsoOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups).hom ≫
    L.uComponentConstantInclusionOfSmoothnessAndCentre D m hm)
  infer_instance
local instance nativeBinaryAmbientMapMono :
    Mono (L.uConstantAmbientMapOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups) := by
  change Mono ((L.uConstantComponentSchemeIsoOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups).hom ≫
    L.uComponentConstantInclusionOfSmoothnessAndCentre D m hm)
  letI := L.nativeBinaryAmbientInclusionMono D m hm Smoothness ReductiveGroups
  infer_instance

def uComponentLabelsToAmbientOfSmoothnessAndCentre :
    ComponentGalois.Labels (K := AlgebraicClosure κ) (L.residualReducedKernelObject D m hm) →*
      L.geometricComponentGroup D m :=
by
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.geometricComponentGroup D m → κ)) :=
    FiniteFunctionGroup.schemeGroup
  letI : IsMonHom (L.uConstantAmbientMapOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups) :=
    L.nativeBinaryAmbientMapHom D m hm Smoothness ReductiveGroups
  exact FiniteFunctionGroup.labelHom (L.uConstantAmbientMapOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups)

theorem uComponentLabelsToAmbient_injective_of_smoothness_and_centre :
    Function.Injective (L.uComponentLabelsToAmbientOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups) :=
by
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.geometricComponentGroup D m → κ)) :=
    FiniteFunctionGroup.schemeGroup
  letI : IsMonHom (L.uConstantAmbientMapOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups) :=
    L.nativeBinaryAmbientMapHom D m hm Smoothness ReductiveGroups
  exact FiniteFunctionGroup.labelHom_injective (L.uConstantAmbientMapOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups)

def uComponentCommGroupOfSmoothnessAndCentre : CommGroup
    (ComponentGalois.Labels (K := AlgebraicClosure κ) (L.residualReducedKernelObject D m hm)) where
  __ := Con.group (ComponentPointGroup.congruence
    (ComponentGalois.fibre (K := AlgebraicClosure κ) (L.residualReducedKernelObject D m hm)))
  mul_comm c d := by
    apply L.uComponentLabelsToAmbient_injective_of_smoothness_and_centre D m hm Smoothness ReductiveGroups
    rw [map_mul,map_mul]
    exact L.component_mul_comm D m hm _ _

theorem uComponent_mul_self_of_smoothness_and_centre
    (c : ComponentGalois.Labels (K := AlgebraicClosure κ) (L.residualReducedKernelObject D m hm)) :
    c*c = 1 := by
  apply L.uComponentLabelsToAmbient_injective_of_smoothness_and_centre D m hm Smoothness ReductiveGroups
  rw [map_mul,map_one]
  exact L.component_mul_self D m hm _

def uComponentBetaOfSmoothnessAndCentre : ℕ := by
  letI : CommGroup (ComponentGalois.Labels (K := AlgebraicClosure κ) (L.residualReducedKernelObject D m hm)) :=
    L.uComponentCommGroupOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups
  letI : AddCommGroup (Additive (ComponentGalois.Labels (K := AlgebraicClosure κ) (L.residualReducedKernelObject D m hm))) :=
    @Additive.addCommGroup _ (L.uComponentCommGroupOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups)
  letI : Module (ZMod 2) (Additive (ComponentGalois.Labels (K := AlgebraicClosure κ) (L.residualReducedKernelObject D m hm))) :=
    FiniteBooleanGroup.module (C := ComponentGalois.Labels (K := AlgebraicClosure κ) (L.residualReducedKernelObject D m hm))
      (L.uComponent_mul_self_of_smoothness_and_centre D m hm Smoothness ReductiveGroups)
  exact FiniteBooleanGroup.beta (C := ComponentGalois.Labels (K := AlgebraicClosure κ) (L.residualReducedKernelObject D m hm))

def uComponentBinaryEquivOfSmoothnessAndCentre :
    ComponentGalois.Labels (K := AlgebraicClosure κ) (L.residualReducedKernelObject D m hm) ≃*
      ULift.{u} (Fin (L.uComponentBetaOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups) → Multiplicative (ZMod 2)) :=
by
  letI : CommGroup (ComponentGalois.Labels (K := AlgebraicClosure κ) (L.residualReducedKernelObject D m hm)) :=
    L.uComponentCommGroupOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups
  letI : AddCommGroup (Additive (ComponentGalois.Labels (K := AlgebraicClosure κ) (L.residualReducedKernelObject D m hm))) :=
    @Additive.addCommGroup _ (L.uComponentCommGroupOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups)
  letI : Module (ZMod 2) (Additive (ComponentGalois.Labels (K := AlgebraicClosure κ) (L.residualReducedKernelObject D m hm))) :=
    FiniteBooleanGroup.module (C := ComponentGalois.Labels (K := AlgebraicClosure κ) (L.residualReducedKernelObject D m hm))
      (L.uComponent_mul_self_of_smoothness_and_centre D m hm Smoothness ReductiveGroups)
  exact FiniteBooleanGroup.coordinates (C := ComponentGalois.Labels (K := AlgebraicClosure κ) (L.residualReducedKernelObject D m hm))

local instance nativeBinaryBitsDecidable : DecidableEq
    (ULift.{u} (Fin (L.uComponentBetaOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups) → Multiplicative (ZMod 2))) :=
  Classical.decEq _
local instance nativeBinaryBitsGroup : GrpObj (AffineEtaleReduction.affine (A := κ)
    (ULift.{u} (Fin (L.uComponentBetaOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups) → Multiplicative (ZMod 2)) → κ)) :=
  FiniteFunctionGroup.schemeGroup

def uBinaryComponentAlgEquivOfSmoothnessAndCentre :
    L.reducedKernelComponentInvariantAlgebra D m hm ≃ₐ[κ]
      (ULift.{u} (Fin (L.uComponentBetaOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups) → Multiplicative (ZMod 2)) → κ) :=
  ComponentGalois.reindexedAlgEquiv (K := AlgebraicClosure κ)
    (L.residualReducedKernelObject D m hm)
    (L.uComponent_coefficient_of_smoothness_and_centre D m hm Smoothness ReductiveGroups)
    (L.uComponentBinaryEquivOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups)

theorem uBinaryComponentAlgEquiv_value_of_smoothness_and_centre
    (f : L.reducedKernelComponentInvariantAlgebra D m hm)
    (b : ULift.{u} (Fin (L.uComponentBetaOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups) → Multiplicative (ZMod 2))) :
    algebraMap κ (AlgebraicClosure κ)
      (L.uBinaryComponentAlgEquivOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups f b) =
      f.val ((L.uComponentBinaryEquivOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups).symm b) :=
  ComponentGalois.reindexedAlgEquiv_value (K := AlgebraicClosure κ)
    (L.residualReducedKernelObject D m hm)
    (L.uComponent_coefficient_of_smoothness_and_centre D m hm Smoothness ReductiveGroups)
    (L.uComponentBinaryEquivOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups) f b

def uBinaryComponentSchemeIsoOfSmoothnessAndCentre :
    AffineEtaleReduction.affine (A := κ)
      (ULift.{u} (Fin (L.uComponentBetaOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups) → Multiplicative (ZMod 2)) → κ) ≅
      L.reducedKernelComponentInvariantScheme D m hm :=
  ComponentGalois.reindexedSchemeIso (K := AlgebraicClosure κ)
    (L.residualReducedKernelObject D m hm)
    (L.uComponent_coefficient_of_smoothness_and_centre D m hm Smoothness ReductiveGroups)
    (L.uComponentBinaryEquivOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups)

theorem uBinaryComponentSchemeIso_group_of_smoothness_and_centre :
    IsMonHom (L.uBinaryComponentSchemeIsoOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups).hom ∧
      IsMonHom (L.uBinaryComponentSchemeIsoOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups).inv := by
  have h := ComponentGalois.reindexedSchemeIso_isMonHom (K := AlgebraicClosure κ)
    (L.residualReducedKernelObject D m hm)
    (L.uComponent_coefficient_of_smoothness_and_centre D m hm Smoothness ReductiveGroups)
    (L.uComponentBinaryEquivOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups)
  letI : IsMonHom (L.uBinaryComponentSchemeIsoOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups).hom := h
  exact ⟨h,inferInstance⟩

theorem uComponent_card_of_smoothness_and_centre :
    Nat.card (ComponentGalois.Labels (K := AlgebraicClosure κ) (L.residualReducedKernelObject D m hm)) =
      2 ^ L.uComponentBetaOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups :=
by
  letI : CommGroup (ComponentGalois.Labels (K := AlgebraicClosure κ) (L.residualReducedKernelObject D m hm)) :=
    L.uComponentCommGroupOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups
  letI : AddCommGroup (Additive (ComponentGalois.Labels (K := AlgebraicClosure κ) (L.residualReducedKernelObject D m hm))) :=
    @Additive.addCommGroup _ (L.uComponentCommGroupOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups)
  letI : Module (ZMod 2) (Additive (ComponentGalois.Labels (K := AlgebraicClosure κ) (L.residualReducedKernelObject D m hm))) :=
    FiniteBooleanGroup.module (C := ComponentGalois.Labels (K := AlgebraicClosure κ) (L.residualReducedKernelObject D m hm))
      (L.uComponent_mul_self_of_smoothness_and_centre D m hm Smoothness ReductiveGroups)
  exact FiniteBooleanGroup.card (C := ComponentGalois.Labels (K := AlgebraicClosure κ) (L.residualReducedKernelObject D m hm))
end LocalDensityMass.BasedLattice
