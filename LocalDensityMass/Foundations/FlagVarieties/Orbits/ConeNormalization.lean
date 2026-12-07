import LocalDensityMass.Foundations.LatticeTheory.ProjectiveConeNormalization
import LocalDensityMass.Foundations.FlagVarieties.Orbits.ConeCoherence

/-! Same true Q_K coordinate-open normalization.
The Away/Proj and semisimplicity gates are unchanged. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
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
local instance borelConeNormalizationCentralQGroup : GrpObj (L.identityRightInvariantObject D m hm) :=
  L.identityRightInvariantGroup D m hm
local instance borelConeNormalizationCentralQAffine : IsAffine (L.identityRightInvariantObject D m hm).left :=
  (L.identityRightInvariantObject_geometry D m hm).1
local instance borelConeNormalizationCentralQFT : LocallyOfFiniteType (L.identityRightInvariantObject D m hm).hom :=
  (L.identityRightInvariantObject_geometry D m hm).2

variable (K : Type u) [Field K] [Algebra κ K]
local instance borelConeNormalizationFieldQGroup : GrpObj
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)) := Functor.grpObjObj
local instance borelConeNormalizationFieldQAffine : IsAffine
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)).left :=
  (GeometricComponentModel.field_geometry (K := K) _).1
local instance borelConeNormalizationFieldQFT : LocallyOfFiniteType
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)).hom :=
  (GeometricComponentModel.field_geometry (K := K) _).2

variable [IsAlgClosed K]



/-- The same cone coordinate open, with full inputs retained. -/
abbrev quotientFieldBorelConeCoordinateChart
    (i : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :=
  RepresentationProjectiveCharts.coneCoordinateChart (L.quotientFieldBorelLineBasis D m hm K) i

/-- Open / GL1 times same old chart isomorphism. -/
def quotientFieldBorelConeCoordinateNormalizationIso
    (i : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :
    L.quotientFieldBorelConeCoordinateChart D m hm K i ≅
      Unitriangular.glObject K 1 ⊗ AffineEtaleReduction.affine (A := K)
        (RepresentationProjectiveCharts.chartRing (k := K) i) :=
  RepresentationProjectiveCharts.coneCoordinateNormalizationIso _ i

/-- LITERALLY the old coefficient source open, with its base-map. -/
abbrev quotientFieldBorelCoordinateSource
    (i : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :=
  RepresentationProjectiveCharts.orbitCoordinateSource
    (L.quotientFieldBorelLineBasis D m hm K) _
    (L.quotientFieldBorelLineRepresentation D m hm K)
    (L.quotientFieldBorelProjectiveVector D m hm K) i

/-- Whole cone orbit restriction, with no new primitive/unit premise. -/
def quotientFieldBorelCoordinateRestriction
    (i : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :
    L.quotientFieldBorelCoordinateSource D m hm K i ⟶
      L.quotientFieldBorelConeCoordinateChart D m hm K i :=
  RepresentationProjectiveCharts.orbitCoordinateRestriction _ _
    (L.quotientFieldBorelLineRepresentation D m hm K)
    (L.quotientFieldBorelProjectiveVector D m hm K) i

/-- The same whole orbit and inclusion. -/
theorem quotientFieldBorelCoordinateRestriction_triangle
    (i : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :
    L.quotientFieldBorelCoordinateRestriction D m hm K i ≫
      RepresentationProjectiveCharts.coneCoordinateInclusion
        (L.quotientFieldBorelLineBasis D m hm K) i =
    RepresentationProjectiveCharts.orbitCoordinateInclusion
      (L.quotientFieldBorelLineBasis D m hm K) _
      (L.quotientFieldBorelLineRepresentation D m hm K)
      (L.quotientFieldBorelProjectiveVector D m hm K) i ≫
        L.quotientFieldBorelConeOrbit D m hm K :=
  RepresentationProjectiveCharts.orbitCoordinateRestriction_triangle _ _ _ _ i

end LocalDensityMass.BasedLattice
