import LocalDensityMass.Foundations.GroupSchemes.ProjectiveDomainOverlap
import LocalDensityMass.Foundations.FlagVarieties.Charts.ChartOpen
import LocalDensityMass.Foundations.FlagVarieties.Charts.ChartTransition

/-! Exact same Borel source-overlap restrictions and transition. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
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
local instance borelSourceOverlapCentralQGroup : GrpObj (L.identityRightInvariantObject D m hm) :=
  L.identityRightInvariantGroup D m hm
local instance borelSourceOverlapCentralQAffine : IsAffine (L.identityRightInvariantObject D m hm).left :=
  (L.identityRightInvariantObject_geometry D m hm).1
local instance borelSourceOverlapCentralQFT : LocallyOfFiniteType (L.identityRightInvariantObject D m hm).hom :=
  (L.identityRightInvariantObject_geometry D m hm).2

variable (K : Type u) [Field K] [Algebra κ K]
local instance borelSourceOverlapFieldQGroup : GrpObj
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)) := Functor.grpObjObj
local instance borelSourceOverlapFieldQAffine : IsAffine
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)).left :=
  (GeometricComponentModel.field_geometry (K := K) _).1
local instance borelSourceOverlapFieldQFT : LocallyOfFiniteType
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)).hom :=
  (GeometricComponentModel.field_geometry (K := K) _).2

variable [IsAlgClosed K]




/-- Source intersection on same true Q_K. -/
def quotientFieldBorelSourcePairOpen (i j : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :=
  RepresentationProjectiveCharts.orbitSourcePairOpen _
    (L.quotientFieldBorelLineBasis D m hm K)
    (L.quotientFieldBorelLineRepresentation D m hm K)
    (L.quotientFieldBorelProjectiveVector D m hm K) i j

/-- Source intersection iso with same earlier pair localization. -/
def quotientFieldBorelSourcePairIso (i j : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :=
  RepresentationProjectiveCharts.orbitSourcePairIso _
    (L.quotientFieldBorelLineBasis D m hm K)
    (L.quotientFieldBorelLineRepresentation D m hm K)
    (L.quotientFieldBorelProjectiveVector D m hm K) i j

/-- Same earlier left overlap chart map on intersection. -/
def quotientFieldBorelSourcePairLeftChart (i j : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :=
  RepresentationProjectiveCharts.orbitSourcePairChart _
    (L.quotientFieldBorelLineBasis D m hm K)
    (L.quotientFieldBorelLineRepresentation D m hm K)
    (L.quotientFieldBorelProjectiveVector D m hm K) i j

/-- Same earlier right overlap chart map on same intersection. -/
def quotientFieldBorelSourcePairRightChart (i j : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :=
  RepresentationProjectiveCharts.orbitSourcePairOppositeChart _
    (L.quotientFieldBorelLineBasis D m hm K)
    (L.quotientFieldBorelLineRepresentation D m hm K)
    (L.quotientFieldBorelProjectiveVector D m hm K) i j

/-- Source intersection, without an overlap certificate. -/
theorem quotientFieldBorelSourcePair_intersection (i j : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :
    L.quotientFieldBorelSourcePairOpen D m hm K i j =
    L.quotientFieldBorelChartOpen D m hm K i ⊓ L.quotientFieldBorelChartOpen D m hm K j :=
  RepresentationProjectiveCharts.orbitSourcePair_intersection _ _ _ _ i j

/-- Exact transition on source intersection. -/
theorem quotientFieldBorelSourcePair_transition (i j : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :
    L.quotientFieldBorelSourcePairLeftChart D m hm K i j ≫
      (L.quotientFieldBorelOverlapIso D m hm K i j).hom.left =
    L.quotientFieldBorelSourcePairRightChart D m hm K i j :=
  RepresentationProjectiveCharts.orbitSourcePair_transition _ _ _ _ i j

/-- Left restriction recovers same previous chart morphism. -/
theorem quotientFieldBorelSourcePair_left (i j : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)).left.homOfLE
      (RepresentationProjectiveCharts.orbitSourcePair_le _ (L.quotientFieldBorelLineBasis D m hm K)
        (L.quotientFieldBorelLineRepresentation D m hm K)
        (L.quotientFieldBorelProjectiveVector D m hm K) i j i
        (RepresentationProjectiveCharts.orbitOverlap_left_unit _ (L.quotientFieldBorelLineBasis D m hm K)
        (L.quotientFieldBorelLineRepresentation D m hm K)
        (L.quotientFieldBorelProjectiveVector D m hm K) i j)) ≫
      L.quotientFieldBorelOpenChartMorphism D m hm K i =
    L.quotientFieldBorelSourcePairLeftChart D m hm K i j ≫
      (RepresentationProjectiveCharts.localizationInclusion (k := K)
        (RepresentationProjectiveCharts.coordinate (k := K) i j)).left :=
  RepresentationProjectiveCharts.orbitSourcePair_chart_left _ _ _ _ i j

/-- Right restriction on same source. All coefficient units derived internally. -/
theorem quotientFieldBorelSourcePair_right (i j : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)).left.homOfLE
      (RepresentationProjectiveCharts.orbitSourcePair_le _ (L.quotientFieldBorelLineBasis D m hm K)
        (L.quotientFieldBorelLineRepresentation D m hm K)
        (L.quotientFieldBorelProjectiveVector D m hm K) i j j
        (RepresentationProjectiveCharts.orbitOverlap_right_unit _ (L.quotientFieldBorelLineBasis D m hm K)
        (L.quotientFieldBorelLineRepresentation D m hm K)
        (L.quotientFieldBorelProjectiveVector D m hm K) i j)) ≫
      L.quotientFieldBorelOpenChartMorphism D m hm K j =
    L.quotientFieldBorelSourcePairRightChart D m hm K i j ≫
      (RepresentationProjectiveCharts.localizationInclusion (k := K)
        (RepresentationProjectiveCharts.coordinate (k := K) j i)).left :=
  RepresentationProjectiveCharts.orbitSourcePair_chart_right _ _ _ _ i j

/-- Exact target-pair-open preimage on same chart. -/
theorem quotientFieldBorelSourcePair_preimage
    (i j : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :
    L.quotientFieldBorelOpenChartMorphism D m hm K i ⁻¹ᵁ
        PrimeSpectrum.basicOpen (RepresentationProjectiveCharts.coordinate (k := K) i j) =
    (L.quotientFieldBorelChartOpen D m hm K i).ι ⁻¹ᵁ
      L.quotientFieldBorelChartOpen D m hm K j :=
  RepresentationProjectiveCharts.orbitSourceOpenChart_preimage_pair _ _ _ _ i j

end LocalDensityMass.BasedLattice
