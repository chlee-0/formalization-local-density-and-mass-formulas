import LocalDensityMass.Foundations.AffineGeometry.Coordinates.ProjectiveChartOpenOrbit
import LocalDensityMass.Foundations.FlagVarieties.Charts.ProjectiveCharts

/-! Principal opens of same Borel orbit source and chart overlaps. -/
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
local instance borelOpenCentralQGroup : GrpObj (L.identityRightInvariantObject D m hm) :=
  L.identityRightInvariantGroup D m hm
local instance borelOpenCentralQAffine : IsAffine (L.identityRightInvariantObject D m hm).left :=
  (L.identityRightInvariantObject_geometry D m hm).1
local instance borelOpenCentralQFT : LocallyOfFiniteType (L.identityRightInvariantObject D m hm).hom :=
  (L.identityRightInvariantObject_geometry D m hm).2

variable (K : Type u) [Field K] [Algebra κ K]
local instance borelOpenFieldQGroup : GrpObj
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)) := Functor.grpObjObj
local instance borelOpenFieldQAffine : IsAffine
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)).left :=
  (GeometricComponentModel.field_geometry (K := K) _).1
local instance borelOpenFieldQFT : LocallyOfFiniteType
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)).hom :=
  (GeometricComponentModel.field_geometry (K := K) _).2

variable [IsAlgClosed K]




/-- Coefficient principal open on same Q_K. -/
def quotientFieldBorelChartOpen (i : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :=
  RepresentationProjectiveCharts.orbitSourceOpen _
    (L.quotientFieldBorelLineBasis D m hm K)
    (L.quotientFieldBorelLineRepresentation D m hm K)
    (L.quotientFieldBorelProjectiveVector D m hm K) i

/-- Both scheme maps identify same source open and old localization. -/
def quotientFieldBorelChartOpenIso (i : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :=
  RepresentationProjectiveCharts.orbitSourceOpenIso _
    (L.quotientFieldBorelLineBasis D m hm K)
    (L.quotientFieldBorelLineRepresentation D m hm K)
    (L.quotientFieldBorelProjectiveVector D m hm K) i

/-- Primitive vector derives the open cover internally. -/
theorem quotientFieldBorelChartOpen_cover :
    ⨆ i,L.quotientFieldBorelChartOpen D m hm K i = ⊤ :=
  RepresentationProjectiveCharts.orbitSourceOpen_cover _ _ _ _
    (L.quotientFieldBorelProjectiveVector_primitive D m hm K)

/-- Previous ratio chart map on the source open. -/
def quotientFieldBorelOpenChartMorphism (i : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :=
  RepresentationProjectiveCharts.orbitSourceOpenChart _
    (L.quotientFieldBorelLineBasis D m hm K)
    (L.quotientFieldBorelLineRepresentation D m hm K)
    (L.quotientFieldBorelProjectiveVector D m hm K) i

/-- Recover the same old localized chart morphism through the inverse. -/
theorem quotientFieldBorelOpenChart_recover (i : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :
    (L.quotientFieldBorelChartOpenIso D m hm K i).inv ≫
      L.quotientFieldBorelOpenChartMorphism D m hm K i =
    (L.quotientFieldBorelChartMorphism D m hm K i).left :=
  RepresentationProjectiveCharts.orbitSourceOpenChart_recover _ _ _ _ i

/-- Same quotient-chart pair localization is a principal open subscheme. -/
def quotientFieldBorelPairOpenIso (i j : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :=
  RepresentationProjectiveCharts.overlapOpenIso (k := K) i j

/-- Same quotient-chart triple localization is a product principal open. -/
def quotientFieldBorelTripleOpenIso (t : Fin 3 → Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) (p : Fin 3) :=
  RepresentationProjectiveCharts.tripleOpenIso (k := K) t p

/-- Exact principal-open restriction recovers same earlier triple-to-pair map. -/
theorem quotientFieldBorelOpen_restriction (t : Fin 3 → Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) (p q : Fin 3) :
    (L.quotientFieldBorelTripleOpenIso D m hm K t p).inv ≫
      ((AffineEtaleReduction.affine (A := K)
        (RepresentationProjectiveCharts.chartRing (k := K) (t p))).left).homOfLE
        (RepresentationProjectiveCharts.tripleOpen_le_pair t p q) =
    (AffineEtaleReduction.affineMap
      (RepresentationProjectiveCharts.tripleRestrictOverlap (k := K) t p q)).left ≫
      (L.quotientFieldBorelPairOpenIso D m hm K (t p) (t q)).inv :=
  RepresentationProjectiveCharts.tripleOpen_restriction t p q

end LocalDensityMass.BasedLattice
