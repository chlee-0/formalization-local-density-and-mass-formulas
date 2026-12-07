import LocalDensityMass.Foundations.FlagVarieties.Families.FiniteFlagSeparated
import LocalDensityMass.Foundations.FlagVarieties.Charts.GraphSheaf
import LocalDensityMass.Foundations.FlagVarieties.GraphSheafTestChange

/-! Canonical test-change for same graph sheaves and their four split maps. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory TopologicalSpace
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
attribute [local instance] graphChartCentralQGroup graphChartCentralQAffine graphChartCentralQFT
variable (K : Type u) [Field K] [Algebra κ K]
attribute [local instance] graphChartFieldQGroup graphChartFieldQAffine graphChartFieldQFT
variable [IsAlgClosed K]


variable (W : Submodule K (L.quotientFieldBorelLineIndex D m hm K → K))
  (X Y : Over (NaiveOrthogonal.Base (A := K))) (f : Y ⟶ X)
  (q : X ⟶ L.quotientFieldSubspaceGraphChart D m hm K W)

/-- The same graph source after an arbitrary change of Scheme test. -/
def quotientFieldGraphSheafTestChangeIso :
    (Scheme.Modules.pullback f.left).obj (L.quotientFieldGraphSheaf D m hm K W X) ≅
      L.quotientFieldGraphSheaf D m hm K W Y :=
  SubspaceGraphChart.canonicalGraphSheafTestChangeIso f

/-- The same ambient carrier comparison is independent of W, basis and chart point. -/
def quotientFieldGraphCarrierSheafTestChangeIso :
    (Scheme.Modules.pullback f.left).obj (L.quotientFieldGraphCarrierSheaf D m hm K X) ≅
      L.quotientFieldGraphCarrierSheaf D m hm K Y :=
  SubspaceGraphChart.canonicalCarrierSheafTestChangeIso f

/-- The same right-block quotient on the new Scheme test. -/
def quotientFieldGraphQuotientSheafTestChangeIso :
    (Scheme.Modules.pullback f.left).obj (L.quotientFieldGraphQuotientSheaf D m hm K W X) ≅
      L.quotientFieldGraphQuotientSheaf D m hm K W Y :=
  SubspaceGraphChart.canonicalQuotientSheafTestChangeIso f

/-- The test-change comparison fixes the OLD whole graph embedding at f ≫ q. -/
theorem quotientFieldGraphSheafTestChange_inclusion :
    (Scheme.Modules.pullback f.left).map (L.quotientFieldGraphSheafInclusion D m hm K W X q) ≫
        (L.quotientFieldGraphCarrierSheafTestChangeIso D m hm K X Y f).hom =
      (L.quotientFieldGraphSheafTestChangeIso D m hm K W X Y f).hom ≫
        L.quotientFieldGraphSheafInclusion D m hm K W Y (f ≫ q) :=
  SubspaceGraphChart.canonicalGraphSheafTestChange_inclusion f
    (L.quotientFieldSubspaceGraphBasis D m hm K W) q

/-- The same comparison fixes the OLD whole quotient at f ≫ q as well. -/
theorem quotientFieldGraphSheafTestChange_projection :
    (Scheme.Modules.pullback f.left).map (L.quotientFieldGraphSheafProjection D m hm K W X q) ≫
        (L.quotientFieldGraphQuotientSheafTestChangeIso D m hm K W X Y f).hom =
      (L.quotientFieldGraphCarrierSheafTestChangeIso D m hm K X Y f).hom ≫
        L.quotientFieldGraphSheafProjection D m hm K W Y (f ≫ q) :=
  SubspaceGraphChart.canonicalGraphSheafTestChange_projection f
    (L.quotientFieldSubspaceGraphBasis D m hm K W) q

end LocalDensityMass.BasedLattice
