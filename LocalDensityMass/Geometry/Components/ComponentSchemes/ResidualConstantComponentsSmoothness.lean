import LocalDensityMass.Geometry.Components.ComponentSchemes.ConstantComponentRecoveryCore
import LocalDensityMass.Geometry.Components.KernelComparison.ComponentSequenceSmoothnessAndCentre
import LocalDensityMass.Manuscript.Section04.ConstantComponentScheme

/-! The same H component quotient is a constant group
scheme, via the surjective ambient component arrow and Cho
constant coordinates. No residual constantness certificate is supplied. -/
noncomputable section
open Module CategoryTheory AlgebraicGeometry MonoidalCategory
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
local instance residualConstantHGroupSmoothness : GrpObj (L.residualProductTarget D) := L.residualProductGroup D
local instance residualConstantHAffineSmoothness : IsAffine (L.residualProductTarget D).left := (L.residualProduct_geometry D).1
local instance residualConstantHFTSmoothness : LocallyOfFiniteType (L.residualProductTarget D).hom := (L.residualProduct_geometry D).2
local instance residualConstantGLabelsSmoothness : Group (L.geometricComponentGroup D m) := L.componentGroupStructure D m
local instance residualConstantGFiniteSmoothness : Finite (L.geometricComponentGroup D m) := L.componentGroup_finite D m
local instance residualConstantGFintypeSmoothness : Fintype (L.geometricComponentGroup D m) := Fintype.ofFinite _
local instance residualConstantGDecidableSmoothness : DecidableEq (L.geometricComponentGroup D m) := Classical.decEq _
local instance residualConstantGTargetSmoothness : GrpObj (L.componentTargetObject D m) := L.componentTargetGroup D m
local instance residualConstantHTargetSmoothness : GrpObj (L.residualComponentObject D) := L.residualComponentGroup D
local instance residualConstantGFunctionsSmoothness : GrpObj (AffineEtaleReduction.affine (A := κ) (L.geometricComponentGroup D m → κ)) := FiniteFunctionGroup.schemeGroup

/-- Residue field constant group source covers the same residual
component quotient, through the retained right component arrow. -/
def residualConstantCover :
    AffineEtaleReduction.affine (A := κ) (L.geometricComponentGroup D m → κ) ⟶ L.residualComponentObject D :=
  (L.constantComponentSchemeIso D m hm).hom ≫ L.ambientComponentsToResidual D m hm

theorem residualConstantCover_isMonHom : IsMonHom (L.residualConstantCover D m hm) := by
  letI : IsMonHom (L.constantComponentSchemeIso D m hm).hom :=
    L.constantComponentSchemeIso_isMonHom D m hm
  letI := L.ambientComponentsToResidual_isMonHom D m hm
  dsimp only [residualConstantCover]
  exact CategoryTheory.instIsMonHomComp _ _

include Smoothness

theorem residualConstantCover_surjective_of_smoothness : Surjective (L.residualConstantCover D m hm).left := by
  letI := L.ambientComponentsToResidual_surjective_of_smoothness D m hm Smoothness
  change Surjective ((L.constantComponentSchemeIso D m hm).hom.left ≫
    (L.ambientComponentsToResidual D m hm).left)
  infer_instance

include hm in
/-- Every old residual component invariant coefficient lies in kappa, from constant cover, not from an action-fixedness premise. -/
theorem residualComponent_coefficient_of_smoothness
    (f : L.residualComponentAlgebra D)
    (c : ComponentGalois.Labels (K := AlgebraicClosure κ) (L.residualProductTarget D)) :
    ∃ a : κ, algebraMap κ (AlgebraicClosure κ) a = f.val c := by
  letI := L.residualConstantCover_surjective_of_smoothness D m hm Smoothness
  exact ComponentGalois.coefficients_of_constant_cover (L.residualProductTarget D)
    (L.residualConstantCover D m hm) f c

include hm in
/-- Entire old residual component Galois class action is now proved trivial. -/
theorem residualComponent_class_fixed_of_smoothness (σ : AlgebraicClosure κ ≃ₐ[κ] AlgebraicClosure κ)
    (c : ComponentGalois.Labels (K := AlgebraicClosure κ) (L.residualProductTarget D)) :
    ComponentGalois.componentMulEquiv (L.residualProductTarget D) σ c = c :=
  ComponentGalois.constant_class_fixed (K := AlgebraicClosure κ) (L.residualProductTarget D) (L.residualComponent_coefficient_of_smoothness D m hm Smoothness) σ c

/-- Residue field function coordinates with both entire inverses. -/
def residualConstantComponentAlgEquivOfSmoothness :
    L.residualComponentAlgebra D ≃ₐ[κ]
      (ComponentGalois.Labels (K := AlgebraicClosure κ) (L.residualProductTarget D) → κ) :=
  ComponentGalois.constantAlgEquiv (K := AlgebraicClosure κ) (L.residualProductTarget D) (L.residualComponent_coefficient_of_smoothness D m hm Smoothness)

theorem residualConstantComponentAlgEquiv_value_of_smoothness (f : L.residualComponentAlgebra D)
    (c : ComponentGalois.Labels (K := AlgebraicClosure κ) (L.residualProductTarget D)) :
    algebraMap κ (AlgebraicClosure κ) (L.residualConstantComponentAlgEquivOfSmoothness D m hm Smoothness f c) = f.val c :=
  ComponentGalois.constantCoordinates_value (K := AlgebraicClosure κ) (L.residualProductTarget D) (L.residualComponent_coefficient_of_smoothness D m hm Smoothness) f c

local instance residualConstantHLabelsSmoothness : Group (ComponentGalois.Labels (K := AlgebraicClosure κ) (L.residualProductTarget D)) :=
  Con.group (ComponentPointGroup.congruence (ComponentGalois.fibre (K := AlgebraicClosure κ) (L.residualProductTarget D)))
local instance residualConstantHFiniteSmoothness : Finite (ComponentGalois.Labels (K := AlgebraicClosure κ) (L.residualProductTarget D)) := GeometricComponentModel.labelsFinite _
local instance residualConstantHFintypeSmoothness : Fintype (ComponentGalois.Labels (K := AlgebraicClosure κ) (L.residualProductTarget D)) := Fintype.ofFinite _
local instance residualConstantHDecidableSmoothness : DecidableEq (ComponentGalois.Labels (K := AlgebraicClosure κ) (L.residualProductTarget D)) := Classical.decEq _
local instance residualConstantHFunctionsSmoothness : GrpObj (AffineEtaleReduction.affine (A := κ)
    (ComponentGalois.Labels (K := AlgebraicClosure κ) (L.residualProductTarget D) → κ)) := FiniteFunctionGroup.schemeGroup

/-- Residue field constant component scheme iso, indexed by H components. Dickson reindexing is a subsequent comparison. -/
def residualConstantComponentSchemeIsoOfSmoothness :
    AffineEtaleReduction.affine (A := κ)
      (ComponentGalois.Labels (K := AlgebraicClosure κ) (L.residualProductTarget D) → κ) ≅ L.residualComponentObject D :=
  ComponentGalois.constantSchemeIso (K := AlgebraicClosure κ) (L.residualProductTarget D) (L.residualComponent_coefficient_of_smoothness D m hm Smoothness)

theorem residualConstantComponentSchemeIso_group_of_smoothness :
    IsMonHom (L.residualConstantComponentSchemeIsoOfSmoothness D m hm Smoothness).hom ∧
      IsMonHom (L.residualConstantComponentSchemeIsoOfSmoothness D m hm Smoothness).inv :=
  ⟨ComponentGalois.constantSchemeIso_isMonHom (K := AlgebraicClosure κ) _ _,ComponentGalois.constantSchemeIso_inv_isMonHom (K := AlgebraicClosure κ) _ _⟩

end LocalDensityMass.BasedLattice
