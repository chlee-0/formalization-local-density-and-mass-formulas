import LocalDensityMass.Geometry.Components.ComponentSchemes.ResidualConstantComponentsSmoothness
import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ResidualComponentDicksonPoints

/-! Residue field finite-etale residual component group scheme coordinates,
indexed by positive even factors and matched with the Dickson point
map. Canonical source-reflection comparison and component sections are separate. -/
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
local instance dicksonSchemeHGroupSmoothness : GrpObj (L.residualProductTarget D) := L.residualProductGroup D
local instance dicksonSchemeHAffineSmoothness : IsAffine (L.residualProductTarget D).left := (L.residualProduct_geometry D).1
local instance dicksonSchemeHFTSmoothness : LocallyOfFiniteType (L.residualProductTarget D).hom := (L.residualProduct_geometry D).2
local instance dicksonSchemeHTargetSmoothness : GrpObj (L.residualComponentObject D) := L.residualComponentGroup D
local instance dicksonSchemeHAffineTargetSmoothness : GrpObj (AffineEtaleReduction.affine (A := κ) (L.residualComponentAlgebra D)) := L.residualComponentGroup D
local instance dicksonSchemeHLabelsSmoothness : Group (ComponentGalois.Labels (K := AlgebraicClosure κ) (L.residualProductTarget D)) :=
  Con.group (ComponentPointGroup.congruence (ComponentGalois.fibre (K := AlgebraicClosure κ) (L.residualProductTarget D)))

/-- The finite Dickson index uses an explicit universe lift for the kappa function algebra, retaining every finite bit value. -/
def residualDicksonIndexLift :
    ((i : ↑(L.evenResidualIndices D)) → Multiplicative (ZMod 2)) ≃*
      ULift.{u} ((i : ↑(L.evenResidualIndices D)) → Multiplicative (ZMod 2)) where
  toFun := ULift.up
  invFun := ULift.down
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

include Smoothness

/-- The residual classes are identified with Dickson coordinates
through component POINT groups and coefficient recovery. -/
def residualComponentLabelDicksonEquivOfSmoothness :
    ComponentGalois.Labels (K := AlgebraicClosure κ) (L.residualProductTarget D) ≃*
      ULift.{u} ((i : ↑(L.evenResidualIndices D)) → Multiplicative (ZMod 2)) :=
  (ComponentGalois.constantLabelPointsMulEquiv (K := AlgebraicClosure κ) (L.residualProductTarget D) (L.residualComponent_coefficient_of_smoothness D m hm Smoothness)).trans
    ((L.residualComponentDicksonPointsMulEquiv D).trans (L.residualDicksonIndexLift D))

/-- Component-point value of the reindexing. -/
theorem residualComponentLabelDicksonEquiv_apply_of_smoothness
    (c : ComponentGalois.Labels (K := AlgebraicClosure κ) (L.residualProductTarget D)) :
    L.residualComponentLabelDicksonEquivOfSmoothness D m hm Smoothness c =
      ULift.up (L.residualComponentDicksonPointsMulEquiv D
        (ComponentGalois.constantLabelPoint (L.residualProductTarget D) c)) := rfl

/-- Entire residue field algebra iso with the finite Dickson function
algebra. No scheme interpolation from point labels is used. -/
def residualDicksonComponentAlgEquivOfSmoothness : L.residualComponentAlgebra D ≃ₐ[κ]
    (ULift.{u} ((i : ↑(L.evenResidualIndices D)) → Multiplicative (ZMod 2)) → κ) :=
  ComponentGalois.reindexedAlgEquiv (K := AlgebraicClosure κ) (L.residualProductTarget D) (L.residualComponent_coefficient_of_smoothness D m hm Smoothness)
    (L.residualComponentLabelDicksonEquivOfSmoothness D m hm Smoothness)

theorem residualDicksonComponentAlgEquiv_value_of_smoothness (f : L.residualComponentAlgebra D)
    (ε : ULift.{u} ((i : ↑(L.evenResidualIndices D)) → Multiplicative (ZMod 2))) :
    algebraMap κ (AlgebraicClosure κ) (L.residualDicksonComponentAlgEquivOfSmoothness D m hm Smoothness f ε) =
      f.val ((L.residualComponentLabelDicksonEquivOfSmoothness D m hm Smoothness).symm ε) :=
  L.residualConstantComponentAlgEquiv_value_of_smoothness D m hm Smoothness f _

local instance dicksonSchemeBitsDecidableSmoothness : DecidableEq (ULift.{u} ((i : ↑(L.evenResidualIndices D)) → Multiplicative (ZMod 2))) := Classical.decEq _
local instance dicksonSchemeFunctionGroupSmoothness : GrpObj (AffineEtaleReduction.affine (A := κ)
    (ULift.{u} ((i : ↑(L.evenResidualIndices D)) → Multiplicative (ZMod 2)) → κ)) := FiniteFunctionGroup.schemeGroup

/-- The target has the complete constant function scheme
whose group law is the product of the positive-even Dickson bits. -/
def residualDicksonComponentSchemeIsoOfSmoothness : AffineEtaleReduction.affine (A := κ)
    (ULift.{u} ((i : ↑(L.evenResidualIndices D)) → Multiplicative (ZMod 2)) → κ) ≅ L.residualComponentObject D :=
  ComponentGalois.reindexedSchemeIso (K := AlgebraicClosure κ) (L.residualProductTarget D) (L.residualComponent_coefficient_of_smoothness D m hm Smoothness)
    (L.residualComponentLabelDicksonEquivOfSmoothness D m hm Smoothness)

theorem residualDicksonComponentSchemeIso_isMonHom_of_smoothness :
    IsMonHom (L.residualDicksonComponentSchemeIsoOfSmoothness D m hm Smoothness).hom :=
  ComponentGalois.reindexedSchemeIso_isMonHom (K := AlgebraicClosure κ) (L.residualProductTarget D) (L.residualComponent_coefficient_of_smoothness D m hm Smoothness)
    (L.residualComponentLabelDicksonEquivOfSmoothness D m hm Smoothness)

theorem residualDicksonComponentSchemeIso_inv_isMonHom_of_smoothness :
    IsMonHom (L.residualDicksonComponentSchemeIsoOfSmoothness D m hm Smoothness).inv := by
  letI := L.residualDicksonComponentSchemeIso_isMonHom_of_smoothness D m hm Smoothness
  infer_instance

/-- Every scheme test has the Dickson constant-coordinate
group equivalence, including nonaffine/nonreduced tests. -/
def residualDicksonComponentSchemePointsOfSmoothness (X : Over (NaiveOrthogonal.Base (A := κ))) :
    (X ⟶ AffineEtaleReduction.affine (A := κ)
      (ULift.{u} ((i : ↑(L.evenResidualIndices D)) → Multiplicative (ZMod 2)) → κ)) ≃*
      (X ⟶ L.residualComponentObject D) := by
  letI := L.residualDicksonComponentSchemeIso_isMonHom_of_smoothness D m hm Smoothness
  exact ScalarFiber.postIsoPoints (L.residualDicksonComponentSchemeIsoOfSmoothness D m hm Smoothness) X

theorem residualDicksonComponentSchemePoints_natural_of_smoothness
    {X Y : Over (NaiveOrthogonal.Base (A := κ))} (f : X ⟶ Y)
    (p : Y ⟶ AffineEtaleReduction.affine (A := κ)
      (ULift.{u} ((i : ↑(L.evenResidualIndices D)) → Multiplicative (ZMod 2)) → κ)) :
    L.residualDicksonComponentSchemePointsOfSmoothness D m hm Smoothness X (f ≫ p) =
      f ≫ L.residualDicksonComponentSchemePointsOfSmoothness D m hm Smoothness Y p := by
  change (f ≫ p) ≫ (L.residualDicksonComponentSchemeIsoOfSmoothness D m hm Smoothness).hom =
    f ≫ (p ≫ (L.residualDicksonComponentSchemeIsoOfSmoothness D m hm Smoothness).hom)
  exact Category.assoc _ _ _

/-- H→constant Dickson component map, with its entire source
projection triangle by construction. -/
def residualDicksonComponentProjectionOfSmoothness : L.residualProductTarget D ⟶
    AffineEtaleReduction.affine (A := κ)
      (ULift.{u} ((i : ↑(L.evenResidualIndices D)) → Multiplicative (ZMod 2)) → κ) :=
  L.residualComponentProjection D ≫ (L.residualDicksonComponentSchemeIsoOfSmoothness D m hm Smoothness).inv

theorem residualDicksonComponentProjection_isMonHom_of_smoothness : IsMonHom (L.residualDicksonComponentProjectionOfSmoothness D m hm Smoothness) := by
  letI := L.residualComponentProjection_isMonHom D
  letI := L.residualDicksonComponentSchemeIso_inv_isMonHom_of_smoothness D m hm Smoothness
  dsimp only [residualDicksonComponentProjectionOfSmoothness]
  infer_instance

/-- Entire H component triangle for the scheme iso. -/
theorem residualDicksonComponentProjection_triangle_of_smoothness :
    L.residualDicksonComponentProjectionOfSmoothness D m hm Smoothness ≫ (L.residualDicksonComponentSchemeIsoOfSmoothness D m hm Smoothness).hom =
      L.residualComponentProjection D := by
  rw [residualDicksonComponentProjectionOfSmoothness,Category.assoc,Iso.inv_hom_id,Category.comp_id]

omit Smoothness in
/-- The rank-coordinate evaluation, retaining the finite bits. -/
def residualDicksonPointEvaluation
    (p : AffineEtaleReduction.affine (A := κ) (AlgebraicClosure κ) ⟶ L.residualProductTarget D) :
    (ULift.{u} ((i : ↑(L.evenResidualIndices D)) → Multiplicative (ZMod 2)) → κ) →ₐ[κ] AlgebraicClosure κ :=
  (Algebra.ofId κ (AlgebraicClosure κ)).comp
    (Pi.evalAlgHom κ (fun _ => κ) (ULift.up (L.residualDicksonCoordinates D (AlgebraicClosure κ) p)))

/-- All finite-function coefficients of same H points agree with
factorwise Dickson rank coordinates on the canonical-closure test. -/
theorem residualDicksonComponentProjection_point_of_smoothness
    (p : AffineEtaleReduction.affine (A := κ) (AlgebraicClosure κ) ⟶ L.residualProductTarget D) :
    AffineEtaleReduction.coordinates
      (ULift.{u} ((i : ↑(L.evenResidualIndices D)) → Multiplicative (ZMod 2)) → κ)
      (p ≫ L.residualDicksonComponentProjectionOfSmoothness D m hm Smoothness) =
        L.residualDicksonPointEvaluation D p := by
  let H := L.residualProductTarget D
  let hr := L.residualComponent_coefficient_of_smoothness D m hm Smoothness
  obtain ⟨c,hc⟩ := (ComponentGalois.constantLabelPoint_bijective H hr).2
    (p ≫ L.residualComponentProjection D)
  have hec : L.residualComponentLabelDicksonEquivOfSmoothness D m hm Smoothness c = ULift.up (L.residualDicksonCoordinates D (AlgebraicClosure κ) p) := by
    rw [L.residualComponentLabelDicksonEquiv_apply_of_smoothness D m hm Smoothness,hc]
    exact congrArg ULift.up (L.residualComponentDicksonPointsMulEquiv_source D p)
  have h := ComponentGalois.reindexedSchemeIso_inverse_label H hr
    (L.residualComponentLabelDicksonEquivOfSmoothness D m hm Smoothness) c
  rw [hc,hec] at h
  change (p ≫ L.residualComponentProjection D) ≫ (L.residualDicksonComponentSchemeIsoOfSmoothness D m hm Smoothness).inv =
    AffineEtaleReduction.affineMap (L.residualDicksonPointEvaluation D p) at h
  rw [residualDicksonComponentProjectionOfSmoothness,← Category.assoc,h,AffineEtaleReduction.coordinates_affineMap]

/-- The same H0 inclusion has entire unit Dickson composite on all
tests, without reducedness or geometric-point hypotheses. -/
theorem residualIdentityInclusion_dickson_of_smoothness :
    L.residualIdentityInclusion D ≫ L.residualDicksonComponentProjectionOfSmoothness D m hm Smoothness = 1 := by
  letI := L.residualDicksonComponentSchemeIso_inv_isMonHom_of_smoothness D m hm Smoothness
  rw [residualDicksonComponentProjectionOfSmoothness,← Category.assoc,L.residualIdentityInclusion_component D,MonObj.one_comp]

end LocalDensityMass.BasedLattice
