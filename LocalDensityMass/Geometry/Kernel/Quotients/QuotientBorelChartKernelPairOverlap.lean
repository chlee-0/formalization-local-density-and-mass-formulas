import LocalDensityMass.Geometry.Kernel.SchemeKernel.ProjectiveChartKernelPairOverlap
import LocalDensityMass.Geometry.Kernel.Quotients.QuotientBorelChartKernelPair
import LocalDensityMass.Foundations.FlagVarieties.Charts.DomainOverlap
import LocalDensityMass.Foundations.FlagVarieties.Families.LineCharacter

/-! Compatibility of same chart kernel pairs on source overlaps.
The Away/Proj and semisimplicity gates are unchanged. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj TensorProduct
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
local instance borelChartOverlapCentralQGroup : GrpObj (L.identityRightInvariantObject D m hm) :=
  L.identityRightInvariantGroup D m hm
local instance borelChartOverlapCentralQAffine : IsAffine (L.identityRightInvariantObject D m hm).left :=
  (L.identityRightInvariantObject_geometry D m hm).1
local instance borelChartOverlapCentralQFT : LocallyOfFiniteType (L.identityRightInvariantObject D m hm).hom :=
  (L.identityRightInvariantObject_geometry D m hm).2

variable (K : Type u) [Field K] [Algebra κ K]
local instance borelChartOverlapFieldQGroup : GrpObj
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)) := Functor.grpObjObj
local instance borelChartOverlapFieldQAffine : IsAffine
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)).left :=
  (GeometricComponentModel.field_geometry (K := K) _).1
local instance borelChartOverlapFieldQFT : LocallyOfFiniteType
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)).hom :=
  (GeometricComponentModel.field_geometry (K := K) _).2

variable [IsAlgClosed K]





local instance borelChartOverlapInclusionMono : Mono (L.quotientFieldBorel D m hm K).inclusion := by
  constructor
  intro X p q h
  apply Over.OverMorphism.ext
  exact (cancel_mono (L.quotientFieldBorel D m hm K).inclusion.left).mp
    (congrArg (fun f => f.left) h)

/-- D(a_i*a_j), over the base. -/
abbrev quotientFieldBorelPairSource (i j : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :=
  RepresentationProjectiveCharts.orbitPairSource _ _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j

/-- Same old source restriction; its coordinate unit is derived internally. -/
def quotientFieldBorelPairLeftRestriction (i j : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :=
  RepresentationProjectiveCharts.orbitPairRestriction _ _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j i (RepresentationProjectiveCharts.orbitOverlap_left_unit _ (L.quotientFieldBorelLineBasis D m hm K) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j)

/-- Whole previous chart restricted to the same intersection. -/
def quotientFieldBorelPairLeftChart (i j : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :=
  RepresentationProjectiveCharts.orbitPairChart _ _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j i (RepresentationProjectiveCharts.orbitOverlap_left_unit _ (L.quotientFieldBorelLineBasis D m hm K) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j)

/-- Overlap source times Borel is the restricted-chart kernel pair. -/
def quotientFieldBorelPairKernelLeftIso (i j : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :=
  RepresentationProjectiveCharts.orbitPairKernelIso _ _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) _ _ (L.quotientFieldBorelProjectiveVector_primitive D m hm K) (L.quotientFieldBorelProjectiveOrbit_stabilizer D m hm K) i j i (RepresentationProjectiveCharts.orbitOverlap_left_unit _ (L.quotientFieldBorelLineBasis D m hm K) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j)

/-- Canonical restriction to the same previous single-chart kernel pair. -/
def quotientFieldBorelPairKernelLeftRestriction (i j : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :=
  RepresentationProjectiveCharts.orbitPairKernelRestriction _ _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j i (RepresentationProjectiveCharts.orbitOverlap_left_unit _ (L.quotientFieldBorelLineBasis D m hm K) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j)

/-- Same old source restriction; its coordinate unit is derived internally. -/
def quotientFieldBorelPairRightRestriction (i j : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :=
  RepresentationProjectiveCharts.orbitPairRestriction _ _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j j (RepresentationProjectiveCharts.orbitOverlap_right_unit _ (L.quotientFieldBorelLineBasis D m hm K) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j)

/-- Whole previous chart restricted to the same intersection. -/
def quotientFieldBorelPairRightChart (i j : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :=
  RepresentationProjectiveCharts.orbitPairChart _ _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j j (RepresentationProjectiveCharts.orbitOverlap_right_unit _ (L.quotientFieldBorelLineBasis D m hm K) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j)

/-- Overlap source times Borel is the restricted-chart kernel pair. -/
def quotientFieldBorelPairKernelRightIso (i j : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :=
  RepresentationProjectiveCharts.orbitPairKernelIso _ _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) _ _ (L.quotientFieldBorelProjectiveVector_primitive D m hm K) (L.quotientFieldBorelProjectiveOrbit_stabilizer D m hm K) i j j (RepresentationProjectiveCharts.orbitOverlap_right_unit _ (L.quotientFieldBorelLineBasis D m hm K) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j)

/-- Canonical restriction to the same previous single-chart kernel pair. -/
def quotientFieldBorelPairKernelRightRestriction (i j : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :=
  RepresentationProjectiveCharts.orbitPairKernelRestriction _ _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j j (RepresentationProjectiveCharts.orbitOverlap_right_unit _ (L.quotientFieldBorelLineBasis D m hm K) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j)

/-- Regular Borel right translation on the same source intersection. -/
def quotientFieldBorelPairRightAction (i j : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :=
  RepresentationProjectiveCharts.orbitPairRightAction _ _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) _ _ (L.quotientFieldBorelProjectiveVector_primitive D m hm K) (L.quotientFieldBorelProjectiveOrbit_stabilizer D m hm K) i j

/-- Both whole comparison squares with the previous chart kernel pairs. -/
theorem quotientFieldBorelPairKernel_squares (i j : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :
    (L.quotientFieldBorelPairLeftRestriction D m hm K i j ⊗ₘ 𝟙 (L.quotientFieldBorel D m hm K).object) ≫
      (L.quotientFieldBorelChartKernelPairIso D m hm K i).hom =
    (L.quotientFieldBorelPairKernelLeftIso D m hm K i j).hom ≫ L.quotientFieldBorelPairKernelLeftRestriction D m hm K i j ∧
    (L.quotientFieldBorelPairRightRestriction D m hm K i j ⊗ₘ 𝟙 (L.quotientFieldBorel D m hm K).object) ≫
      (L.quotientFieldBorelChartKernelPairIso D m hm K j).hom =
    (L.quotientFieldBorelPairKernelRightIso D m hm K i j).hom ≫ L.quotientFieldBorelPairKernelRightRestriction D m hm K i j :=
  ⟨RepresentationProjectiveCharts.orbitPairKernel_square _ _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) _ _ (L.quotientFieldBorelProjectiveVector_primitive D m hm K) (L.quotientFieldBorelProjectiveOrbit_stabilizer D m hm K) i j i (RepresentationProjectiveCharts.orbitOverlap_left_unit _ (L.quotientFieldBorelLineBasis D m hm K) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j),
    RepresentationProjectiveCharts.orbitPairKernel_square _ _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) _ _ (L.quotientFieldBorelProjectiveVector_primitive D m hm K) (L.quotientFieldBorelProjectiveOrbit_stabilizer D m hm K) i j j (RepresentationProjectiveCharts.orbitOverlap_right_unit _ (L.quotientFieldBorelLineBasis D m hm K) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j)⟩

/-- Both inverse comparison squares, without a new quotient premise. -/
theorem quotientFieldBorelPairKernel_inverse_squares (i j : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :
    L.quotientFieldBorelPairKernelLeftRestriction D m hm K i j ≫
      (L.quotientFieldBorelChartKernelPairIso D m hm K i).inv =
    (L.quotientFieldBorelPairKernelLeftIso D m hm K i j).inv ≫ (L.quotientFieldBorelPairLeftRestriction D m hm K i j ⊗ₘ 𝟙 (L.quotientFieldBorel D m hm K).object) ∧
    L.quotientFieldBorelPairKernelRightRestriction D m hm K i j ≫
      (L.quotientFieldBorelChartKernelPairIso D m hm K j).inv =
    (L.quotientFieldBorelPairKernelRightIso D m hm K i j).inv ≫ (L.quotientFieldBorelPairRightRestriction D m hm K i j ⊗ₘ 𝟙 (L.quotientFieldBorel D m hm K).object) :=
  ⟨RepresentationProjectiveCharts.orbitPairKernel_square_inverse _ _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) _ _ (L.quotientFieldBorelProjectiveVector_primitive D m hm K) (L.quotientFieldBorelProjectiveOrbit_stabilizer D m hm K) i j i (RepresentationProjectiveCharts.orbitOverlap_left_unit _ (L.quotientFieldBorelLineBasis D m hm K) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j),
    RepresentationProjectiveCharts.orbitPairKernel_square_inverse _ _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) _ _ (L.quotientFieldBorelProjectiveVector_primitive D m hm K) (L.quotientFieldBorelProjectiveOrbit_stabilizer D m hm K) i j j (RepresentationProjectiveCharts.orbitOverlap_right_unit _ (L.quotientFieldBorelLineBasis D m hm K) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j)⟩

/-- Both canonical projections for both restricted charts. -/
theorem quotientFieldBorelPairKernel_projections (i j : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :
    (L.quotientFieldBorelPairKernelLeftIso D m hm K i j).hom ≫ pullback.fst _ _ = fst _ _ ∧
    (L.quotientFieldBorelPairKernelLeftIso D m hm K i j).hom ≫ pullback.snd _ _ = L.quotientFieldBorelPairRightAction D m hm K i j ∧
    (L.quotientFieldBorelPairKernelRightIso D m hm K i j).hom ≫ pullback.fst _ _ = fst _ _ ∧
    (L.quotientFieldBorelPairKernelRightIso D m hm K i j).hom ≫ pullback.snd _ _ = L.quotientFieldBorelPairRightAction D m hm K i j :=
  ⟨RepresentationProjectiveCharts.orbitPairKernelIso_fst _ _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) _ _ (L.quotientFieldBorelProjectiveVector_primitive D m hm K) (L.quotientFieldBorelProjectiveOrbit_stabilizer D m hm K) i j i (RepresentationProjectiveCharts.orbitOverlap_left_unit _ (L.quotientFieldBorelLineBasis D m hm K) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j),
    RepresentationProjectiveCharts.orbitPairKernelIso_snd _ _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) _ _ (L.quotientFieldBorelProjectiveVector_primitive D m hm K) (L.quotientFieldBorelProjectiveOrbit_stabilizer D m hm K) i j i (RepresentationProjectiveCharts.orbitOverlap_left_unit _ (L.quotientFieldBorelLineBasis D m hm K) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j),
    RepresentationProjectiveCharts.orbitPairKernelIso_fst _ _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) _ _ (L.quotientFieldBorelProjectiveVector_primitive D m hm K) (L.quotientFieldBorelProjectiveOrbit_stabilizer D m hm K) i j j (RepresentationProjectiveCharts.orbitOverlap_right_unit _ (L.quotientFieldBorelLineBasis D m hm K) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j),
    RepresentationProjectiveCharts.orbitPairKernelIso_snd _ _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) _ _ (L.quotientFieldBorelProjectiveVector_primitive D m hm K) (L.quotientFieldBorelProjectiveOrbit_stabilizer D m hm K) i j j (RepresentationProjectiveCharts.orbitOverlap_right_unit _ (L.quotientFieldBorelLineBasis D m hm K) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j)⟩

/-- Both inverse Borel coordinates retain the p inverse times q difference. -/
theorem quotientFieldBorelPairKernel_difference (i j : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :
    (L.quotientFieldBorelPairKernelLeftIso D m hm K i j).inv ≫ (snd _ _ ≫ (L.quotientFieldBorel D m hm K).inclusion) =
      (pullback.fst (L.quotientFieldBorelPairLeftChart D m hm K i j) (L.quotientFieldBorelPairLeftChart D m hm K i j) ≫ RepresentationProjectiveCharts.orbitPairInclusion _ _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j)⁻¹ *
      (pullback.snd (L.quotientFieldBorelPairLeftChart D m hm K i j) (L.quotientFieldBorelPairLeftChart D m hm K i j) ≫ RepresentationProjectiveCharts.orbitPairInclusion _ _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j) ∧
    (L.quotientFieldBorelPairKernelRightIso D m hm K i j).inv ≫ (snd _ _ ≫ (L.quotientFieldBorel D m hm K).inclusion) =
      (pullback.fst (L.quotientFieldBorelPairRightChart D m hm K i j) (L.quotientFieldBorelPairRightChart D m hm K i j) ≫ RepresentationProjectiveCharts.orbitPairInclusion _ _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j)⁻¹ *
      (pullback.snd (L.quotientFieldBorelPairRightChart D m hm K i j) (L.quotientFieldBorelPairRightChart D m hm K i j) ≫ RepresentationProjectiveCharts.orbitPairInclusion _ _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j) :=
  ⟨RepresentationProjectiveCharts.orbitPairKernelIso_difference _ _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) _ _ (L.quotientFieldBorelProjectiveVector_primitive D m hm K) (L.quotientFieldBorelProjectiveOrbit_stabilizer D m hm K) i j i (RepresentationProjectiveCharts.orbitOverlap_left_unit _ (L.quotientFieldBorelLineBasis D m hm K) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j),
    RepresentationProjectiveCharts.orbitPairKernelIso_difference _ _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) _ _ (L.quotientFieldBorelProjectiveVector_primitive D m hm K) (L.quotientFieldBorelProjectiveOrbit_stabilizer D m hm K) i j j (RepresentationProjectiveCharts.orbitOverlap_right_unit _ (L.quotientFieldBorelLineBasis D m hm K) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j)⟩

/-- Change between the two restricted old chart kernel pairs. -/
def quotientFieldBorelPairKernelTransition (i j : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :=
  RepresentationProjectiveCharts.orbitPairKernelTransition _ _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) _ _ (L.quotientFieldBorelProjectiveVector_primitive D m hm K) (L.quotientFieldBorelProjectiveOrbit_stabilizer D m hm K) i j i j (RepresentationProjectiveCharts.orbitOverlap_left_unit _ (L.quotientFieldBorelLineBasis D m hm K) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j) (RepresentationProjectiveCharts.orbitOverlap_right_unit _ (L.quotientFieldBorelLineBasis D m hm K) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j)

/-- Change of chart preserves both canonical projections. -/
theorem quotientFieldBorelPairKernelTransition_projections (i j : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :
    (L.quotientFieldBorelPairKernelTransition D m hm K i j).hom ≫ pullback.fst _ _ = pullback.fst _ _ ∧
    (L.quotientFieldBorelPairKernelTransition D m hm K i j).hom ≫ pullback.snd _ _ = pullback.snd _ _ :=
  RepresentationProjectiveCharts.orbitPairKernelTransition_projections _ _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) _ _ (L.quotientFieldBorelProjectiveVector_primitive D m hm K) (L.quotientFieldBorelProjectiveOrbit_stabilizer D m hm K) i j i j (RepresentationProjectiveCharts.orbitOverlap_left_unit _ (L.quotientFieldBorelLineBasis D m hm K) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j) (RepresentationProjectiveCharts.orbitOverlap_right_unit _ (L.quotientFieldBorelLineBasis D m hm K) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j)

/-- The same Borel difference is independent of the old chart. -/
theorem quotientFieldBorelPairKernelTransition_inverse (i j : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :
    (L.quotientFieldBorelPairKernelTransition D m hm K i j).hom ≫ (L.quotientFieldBorelPairKernelRightIso D m hm K i j).inv =
      (L.quotientFieldBorelPairKernelLeftIso D m hm K i j).inv :=
  RepresentationProjectiveCharts.orbitPairKernelTransition_inverse _ _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) _ _ (L.quotientFieldBorelProjectiveVector_primitive D m hm K) (L.quotientFieldBorelProjectiveOrbit_stabilizer D m hm K) i j i j (RepresentationProjectiveCharts.orbitOverlap_left_unit _ (L.quotientFieldBorelLineBasis D m hm K) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j) (RepresentationProjectiveCharts.orbitOverlap_right_unit _ (L.quotientFieldBorelLineBasis D m hm K) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j)

/-- Both old target-open inclusions and exact whole transition. -/
theorem quotientFieldBorelPairChart_old_transition (i j : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :
    (L.quotientFieldBorelPairLeftChart D m hm K i j).left =
      L.quotientFieldBorelSourcePairLeftChart D m hm K i j ≫
        (RepresentationProjectiveCharts.localizationInclusion (k := K)
          (RepresentationProjectiveCharts.coordinate (k := K) i j)).left ∧
    (L.quotientFieldBorelPairRightChart D m hm K i j).left =
      L.quotientFieldBorelSourcePairRightChart D m hm K i j ≫
        (RepresentationProjectiveCharts.localizationInclusion (k := K)
          (RepresentationProjectiveCharts.coordinate (k := K) j i)).left ∧
    L.quotientFieldBorelSourcePairLeftChart D m hm K i j ≫
      (L.quotientFieldBorelOverlapIso D m hm K i j).hom.left =
    L.quotientFieldBorelSourcePairRightChart D m hm K i j :=
  RepresentationProjectiveCharts.orbitPairChart_old_transition _ _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j

end LocalDensityMass.BasedLattice
