import LocalDensityMass.Foundations.GroupSchemes.ProjectiveConeChartRecovery
import LocalDensityMass.Foundations.FlagVarieties.Orbits.ConeNormalization
import LocalDensityMass.Foundations.FlagVarieties.Charts.ChartOpen

/-! Whole same source-chart recovery and local scalar quotient.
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
local instance borelConeRecoveryCentralQGroup : GrpObj (L.identityRightInvariantObject D m hm) :=
  L.identityRightInvariantGroup D m hm
local instance borelConeRecoveryCentralQAffine : IsAffine (L.identityRightInvariantObject D m hm).left :=
  (L.identityRightInvariantObject_geometry D m hm).1
local instance borelConeRecoveryCentralQFT : LocallyOfFiniteType (L.identityRightInvariantObject D m hm).hom :=
  (L.identityRightInvariantObject_geometry D m hm).2

variable (K : Type u) [Field K] [Algebra κ K]
local instance borelConeRecoveryFieldQGroup : GrpObj
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)) := Functor.grpObjObj
local instance borelConeRecoveryFieldQAffine : IsAffine
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)).left :=
  (GeometricComponentModel.field_geometry (K := K) _).1
local instance borelConeRecoveryFieldQFT : LocallyOfFiniteType
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)).hom :=
  (GeometricComponentModel.field_geometry (K := K) _).2

variable [IsAlgClosed K]



/-- Same source localization iso, now retaining its base map. -/
def quotientFieldBorelSourceIso
    (i : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :
    L.quotientFieldBorelCoordinateSource D m hm K i ≅
      AffineEtaleReduction.affine (A := K) (L.quotientFieldBorelChartLocalization D m hm K i) :=
  RepresentationProjectiveCharts.orbitSourceIso _ _
    (L.quotientFieldBorelLineRepresentation D m hm K)
    (L.quotientFieldBorelProjectiveVector D m hm K) i

/-- Entire old localization chart map, not only its ratios or field points. -/
theorem quotientFieldBorelNormalization_recover
    (i : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :
    (L.quotientFieldBorelSourceIso D m hm K i).inv ≫
      (L.quotientFieldBorelCoordinateRestriction D m hm K i ≫
        (L.quotientFieldBorelConeCoordinateNormalizationIso D m hm K i).hom ≫ snd _ _) =
      L.quotientFieldBorelChartMorphism D m hm K i :=
  RepresentationProjectiveCharts.orbitNormalization_recover _ _ _ _ i

/-- Exact previous whole source-open chart. -/
theorem quotientFieldBorelNormalization_eq_old
    (i : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :
    (L.quotientFieldBorelCoordinateRestriction D m hm K i ≫
      (L.quotientFieldBorelConeCoordinateNormalizationIso D m hm K i).hom ≫ snd _ _).left =
      L.quotientFieldBorelOpenChartMorphism D m hm K i :=
  RepresentationProjectiveCharts.orbitNormalization_eq_old _ _ _ _ i

/-- Regular scalar action on the same coordinate open. -/
def quotientFieldBorelCoordinateScalarAction
    (i : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :
    Unitriangular.glObject K 1 ⊗ L.quotientFieldBorelConeCoordinateChart D m hm K i ⟶
      L.quotientFieldBorelConeCoordinateChart D m hm K i :=
  RepresentationProjectiveCharts.coordinateScalarAction _ i

/-- Same quotient-chart projection in the normalization. -/
def quotientFieldBorelCoordinateProjection
    (i : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :
    L.quotientFieldBorelConeCoordinateChart D m hm K i ⟶
      AffineEtaleReduction.affine (A := K) (RepresentationProjectiveCharts.chartRing (k := K) i) :=
  RepresentationProjectiveCharts.coordinateProjection _ i

/-- The chart projection is invariant as an entire regular morphism. -/
theorem quotientFieldBorelCoordinateProjection_invariant
    (i : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :
    L.quotientFieldBorelCoordinateScalarAction D m hm K i ≫
      L.quotientFieldBorelCoordinateProjection D m hm K i =
    snd (Unitriangular.glObject K 1) (L.quotientFieldBorelConeCoordinateChart D m hm K i) ≫
      L.quotientFieldBorelCoordinateProjection D m hm K i :=
  RepresentationProjectiveCharts.coordinateProjection_invariant _ i

/-- Local scalar quotient universal property for every target scheme. -/
theorem quotientFieldBorelCoordinateProjection_quotient
    (i : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K)))
    (Z : Over (NaiveOrthogonal.Base (A := K)))
    (f : L.quotientFieldBorelConeCoordinateChart D m hm K i ⟶ Z)
    (hf : L.quotientFieldBorelCoordinateScalarAction D m hm K i ≫ f =
      snd (Unitriangular.glObject K 1) (L.quotientFieldBorelConeCoordinateChart D m hm K i) ≫ f) :
    ∃! g : AffineEtaleReduction.affine (A := K)
      (RepresentationProjectiveCharts.chartRing (k := K) i) ⟶ Z,
        L.quotientFieldBorelCoordinateProjection D m hm K i ≫ g = f :=
  RepresentationProjectiveCharts.coordinateProjection_quotient _ i Z f hf

end LocalDensityMass.BasedLattice
