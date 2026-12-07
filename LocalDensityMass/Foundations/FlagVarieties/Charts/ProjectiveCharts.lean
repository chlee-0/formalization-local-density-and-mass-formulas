import LocalDensityMass.Foundations.Representations.RepresentationProjectiveCharts
import LocalDensityMass.Foundations.FlagVarieties.Orbits.ProjectiveOrbit

/-! Same Borel localized quotient chart maps and exact common-chart fibres. -/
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
local instance borelAffineChartCentralQGroup : GrpObj (L.identityRightInvariantObject D m hm) :=
  L.identityRightInvariantGroup D m hm
local instance borelAffineChartCentralQAffine : IsAffine (L.identityRightInvariantObject D m hm).left :=
  (L.identityRightInvariantObject_geometry D m hm).1
local instance borelAffineChartCentralQFT : LocallyOfFiniteType (L.identityRightInvariantObject D m hm).hom :=
  (L.identityRightInvariantObject_geometry D m hm).2

variable (K : Type u) [Field K] [Algebra κ K]
local instance borelAffineChartFieldQGroup : GrpObj
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)) := Functor.grpObjObj
local instance borelAffineChartFieldQAffine : IsAffine
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)).left :=
  (GeometricComponentModel.field_geometry (K := K) _).1
local instance borelAffineChartFieldQFT : LocallyOfFiniteType
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)).hom :=
  (GeometricComponentModel.field_geometry (K := K) _).2

variable [IsAlgClosed K]



/-- Coefficient localization,on same true Q_K. -/
abbrev quotientFieldBorelChartLocalization
    (i : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :=
  RepresentationProjectiveCharts.coordinateLocalization _
    (L.quotientFieldBorelLineBasis D m hm K)
    (L.quotientFieldBorelLineRepresentation D m hm K)
    (L.quotientFieldBorelProjectiveVector D m hm K) i

/-- Scheme map to the quotient unit-coordinate affine chart.
No Proj identification or global gluing is asserted. -/
def quotientFieldBorelChartMorphism
    (i : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :
    AffineEtaleReduction.affine (A := K) (L.quotientFieldBorelChartLocalization D m hm K i) ⟶
    AffineEtaleReduction.affine (A := K) (RepresentationProjectiveCharts.chartRing (k := K) i) :=
  RepresentationProjectiveCharts.orbitChartMorphism _
    (L.quotientFieldBorelLineBasis D m hm K)
    (L.quotientFieldBorelLineRepresentation D m hm K)
    (L.quotientFieldBorelProjectiveVector D m hm K) i

/-- All quotient coordinates are the same localized orbit ratios. -/
theorem quotientFieldBorelChart_coordinate
    (i j : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :
    AffineEtaleReduction.coordinates _ (L.quotientFieldBorelChartMorphism D m hm K i)
      (RepresentationProjectiveCharts.coordinate (k := K) i j) =
    PrimitiveProjectiveChart.ratios (fun l => algebraMap _
      (L.quotientFieldBorelChartLocalization D m hm K i)
      (RepresentationOrbit.coefficients _
        (L.quotientFieldBorelLineBasis D m hm K)
        (L.quotientFieldBorelLineRepresentation D m hm K)
        (L.quotientFieldBorelProjectiveVector D m hm K) l)) i
        (IsLocalization.Away.algebraMap_isUnit _) j :=
  RepresentationProjectiveCharts.orbitChart_coordinate _ _ _ _ i j

theorem quotientFieldBorelChart_coordinate_self
    (i : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :
    AffineEtaleReduction.coordinates _ (L.quotientFieldBorelChartMorphism D m hm K i)
      (RepresentationProjectiveCharts.coordinate (k := K) i i) = 1 :=
  RepresentationProjectiveCharts.orbitChart_coordinate_self _ _ _ _ i

/-- Same Borel pair fibre is detected by ratios on ANY common unit chart.
The two unit hypotheses specify this chart;they are not Borel/stabilizer certificates. -/
theorem quotientFieldBorelChart_fibres
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (p q : X ⟶ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm))
    (i : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K)))
    (hp : IsUnit ((RepresentationOrbit.arrays _
      (L.quotientFieldBorelLineBasis D m hm K)
      (L.quotientFieldBorelLineRepresentation D m hm K) X p).matrix.mulVec
      (PrimitiveLine.extend _ (L.quotientFieldBorelProjectiveVector D m hm K)) i))
    (hq : IsUnit ((RepresentationOrbit.arrays _
      (L.quotientFieldBorelLineBasis D m hm K)
      (L.quotientFieldBorelLineRepresentation D m hm K) X q).matrix.mulVec
      (PrimitiveLine.extend _ (L.quotientFieldBorelProjectiveVector D m hm K)) i)) :
    PrimitiveProjectiveChart.ratios ((RepresentationOrbit.arrays _
      (L.quotientFieldBorelLineBasis D m hm K)
      (L.quotientFieldBorelLineRepresentation D m hm K) X p).matrix.mulVec
      (PrimitiveLine.extend _ (L.quotientFieldBorelProjectiveVector D m hm K))) i hp =
    PrimitiveProjectiveChart.ratios ((RepresentationOrbit.arrays _
      (L.quotientFieldBorelLineBasis D m hm K)
      (L.quotientFieldBorelLineRepresentation D m hm K) X q).matrix.mulVec
      (PrimitiveLine.extend _ (L.quotientFieldBorelProjectiveVector D m hm K))) i hq ↔
    ∃! b : X ⟶ (L.quotientFieldBorel D m hm K).object,
      b ≫ (L.quotientFieldBorel D m hm K).inclusion = q⁻¹*p := by
  exact (RepresentationProjectiveCharts.ratios_eq_iff_orbitClass_eq _ _ _ _
    (L.quotientFieldBorelProjectiveVector_primitive D m hm K) X p q i hp hq).trans
    (L.quotientFieldBorelProjectiveOrbit_fibres D m hm K X p q)
end LocalDensityMass.BasedLattice
