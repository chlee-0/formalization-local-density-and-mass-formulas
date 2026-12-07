import LocalDensityMass.Foundations.GroupSchemes.ProjectiveChartTransitionOrbit
import LocalDensityMass.Foundations.FlagVarieties.Charts.ProjectiveCharts

/-! Same Borel affine overlap transitions and whole triangles. -/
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
local instance borelTransitionCentralQGroup : GrpObj (L.identityRightInvariantObject D m hm) :=
  L.identityRightInvariantGroup D m hm
local instance borelTransitionCentralQAffine : IsAffine (L.identityRightInvariantObject D m hm).left :=
  (L.identityRightInvariantObject_geometry D m hm).1
local instance borelTransitionCentralQFT : LocallyOfFiniteType (L.identityRightInvariantObject D m hm).hom :=
  (L.identityRightInvariantObject_geometry D m hm).2

variable (K : Type u) [Field K] [Algebra κ K]
local instance borelTransitionFieldQGroup : GrpObj
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)) := Functor.grpObjObj
local instance borelTransitionFieldQAffine : IsAffine
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)).left :=
  (GeometricComponentModel.field_geometry (K := K) _).1
local instance borelTransitionFieldQFT : LocallyOfFiniteType
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)).hom :=
  (GeometricComponentModel.field_geometry (K := K) _).2

variable [IsAlgClosed K]




/-- Same orbit coefficient PRODUCT localization, not an overlap certificate. -/
abbrev quotientFieldBorelOverlapSource
    (i j : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :=
  RepresentationProjectiveCharts.orbitOverlapRing _
    (L.quotientFieldBorelLineBasis D m hm K)
    (L.quotientFieldBorelLineRepresentation D m hm K)
    (L.quotientFieldBorelProjectiveVector D m hm K) i j

/-- Entire pair-overlap evaluation with internally derived units. -/
def quotientFieldBorelOverlapEvaluation
    (i j : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :=
  RepresentationProjectiveCharts.orbitOverlapEvaluation _
    (L.quotientFieldBorelLineBasis D m hm K)
    (L.quotientFieldBorelLineRepresentation D m hm K)
    (L.quotientFieldBorelProjectiveVector D m hm K) i j

/-- Opposite evaluation lands in the same product localization. -/
def quotientFieldBorelOppositeOverlapEvaluation
    (i j : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :=
  RepresentationProjectiveCharts.orbitOppositeOverlapEvaluation _
    (L.quotientFieldBorelLineBasis D m hm K)
    (L.quotientFieldBorelLineRepresentation D m hm K)
    (L.quotientFieldBorelProjectiveVector D m hm K) i j

/-- Affine overlap scheme isomorphism,both inverse maps derived. -/
def quotientFieldBorelOverlapIso
    (i j : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :=
  RepresentationProjectiveCharts.overlapSchemeIso (k := K) i j

/-- Whole coordinate-ring triangle, without a transition compatibility certificate. -/
theorem quotientFieldBorelOverlap_triangle
    (i j : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :
    (L.quotientFieldBorelOverlapEvaluation D m hm K i j).comp
      (RepresentationProjectiveCharts.transition (k := K) i j) =
    L.quotientFieldBorelOppositeOverlapEvaluation D m hm K i j :=
  RepresentationProjectiveCharts.orbitOverlap_triangle _ _ _ _ i j

/-- Same overlap maps commute with the affine scheme isomorphism. -/
theorem quotientFieldBorelOverlap_scheme_triangle
    (i j : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :
    AffineEtaleReduction.affineMap (L.quotientFieldBorelOverlapEvaluation D m hm K i j) ≫
      (L.quotientFieldBorelOverlapIso D m hm K i j).hom =
    AffineEtaleReduction.affineMap (L.quotientFieldBorelOppositeOverlapEvaluation D m hm K i j) :=
  RepresentationProjectiveCharts.orbitOverlap_scheme_triangle _ _ _ _ i j

/-- Entire overlap evaluation restricts the same prior chart morphism. -/
theorem quotientFieldBorelOverlap_restricts_chart
    (i j : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :
    (RepresentationProjectiveCharts.orbitOverlapLocalization _
      (L.quotientFieldBorelLineBasis D m hm K)
      (L.quotientFieldBorelLineRepresentation D m hm K)
      (L.quotientFieldBorelProjectiveVector D m hm K) i j).comp
      (AffineEtaleReduction.coordinates _ (L.quotientFieldBorelChartMorphism D m hm K i)) =
    (L.quotientFieldBorelOverlapEvaluation D m hm K i j).comp
      (IsScalarTower.toAlgHom K (RepresentationProjectiveCharts.chartRing (k := K) i)
        (RepresentationProjectiveCharts.overlapRing (k := K) i j)) := by
  rw [quotientFieldBorelChartMorphism,RepresentationProjectiveCharts.orbitChartMorphism,
    AffineEtaleReduction.coordinates_affineMap]
  exact RepresentationProjectiveCharts.orbitOverlap_restricts_chart _ _ _ _ i j

end LocalDensityMass.BasedLattice
