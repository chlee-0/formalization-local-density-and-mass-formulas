import LocalDensityMass.Foundations.FlagVarieties.Charts.GraphSheafTestChange
import LocalDensityMass.Foundations.FlagVarieties.GraphSheafTransitionTestChange

/-! Same whole graph sheaf transitions commute with test change. -/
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
  (U : Submodule K (L.quotientFieldBorelLineIndex D m hm K → K))
  (r : X ⟶ L.quotientFieldSubspaceGraphChart D m hm K U)

/-- Equality of entire scalar families survives every Scheme test change. -/
theorem quotientFieldGraphFamily_eq_precompose
    (h : L.quotientFieldSubspaceGraph D m hm K W X q =
      L.quotientFieldSubspaceGraph D m hm K U X r) :
    L.quotientFieldSubspaceGraph D m hm K W Y (f ≫ q) =
      L.quotientFieldSubspaceGraph D m hm K U Y (f ≫ r) :=
  SubspaceGraphChart.scalarGraph_eq_precompose _ _ f q r h

variable (h : L.quotientFieldSubspaceGraph D m hm K W X q =
  L.quotientFieldSubspaceGraph D m hm K U X r)

/-- The same old forward transition commutes with both test-change maps. -/
theorem quotientFieldGraphSheafIsoOfEq_testChange_hom :
    (Scheme.Modules.pullback f.left).map (L.quotientFieldGraphSheafIsoOfEq D m hm K W X q U r h).hom ≫
        (L.quotientFieldGraphSheafTestChangeIso D m hm K U X Y f).hom =
      (L.quotientFieldGraphSheafTestChangeIso D m hm K W X Y f).hom ≫
        (L.quotientFieldGraphSheafIsoOfEq D m hm K W Y (f ≫ q) U (f ≫ r)
          (L.quotientFieldGraphFamily_eq_precompose D m hm K W X Y f q U r h)).hom :=
  SubspaceGraphChart.graphSheafIsoOfEq_testChange_hom _ _ f q r h

/-- The inverse same old transition satisfies its whole test-change square. -/
theorem quotientFieldGraphSheafIsoOfEq_testChange_inv :
    (Scheme.Modules.pullback f.left).map (L.quotientFieldGraphSheafIsoOfEq D m hm K W X q U r h).inv ≫
        (L.quotientFieldGraphSheafTestChangeIso D m hm K W X Y f).hom =
      (L.quotientFieldGraphSheafTestChangeIso D m hm K U X Y f).hom ≫
        (L.quotientFieldGraphSheafIsoOfEq D m hm K W Y (f ≫ q) U (f ≫ r)
          (L.quotientFieldGraphFamily_eq_precompose D m hm K W X Y f q U r h)).inv :=
  SubspaceGraphChart.graphSheafIsoOfEq_testChange_inv _ _ f q r h

/-- Equality of whole Isos, for the same two graph descriptions. -/
theorem quotientFieldGraphSheafIsoOfEq_testChange :
    (Scheme.Modules.pullback f.left).mapIso (L.quotientFieldGraphSheafIsoOfEq D m hm K W X q U r h) ≪≫
        L.quotientFieldGraphSheafTestChangeIso D m hm K U X Y f =
      L.quotientFieldGraphSheafTestChangeIso D m hm K W X Y f ≪≫
        L.quotientFieldGraphSheafIsoOfEq D m hm K W Y (f ≫ q) U (f ≫ r)
          (L.quotientFieldGraphFamily_eq_precompose D m hm K W X Y f q U r h) :=
  SubspaceGraphChart.graphSheafIsoOfEq_testChange _ _ f q r h

/-- The same triple transition product is compatible with Scheme test change. -/
theorem quotientFieldGraphSheafIsoOfEq_testChange_triple
    (T : Submodule K (L.quotientFieldBorelLineIndex D m hm K → K))
    (s : X ⟶ L.quotientFieldSubspaceGraphChart D m hm K T)
    (h' : L.quotientFieldSubspaceGraph D m hm K U X r =
      L.quotientFieldSubspaceGraph D m hm K T X s) :
    (Scheme.Modules.pullback f.left).map
      ((L.quotientFieldGraphSheafIsoOfEq D m hm K W X q U r h).hom ≫
        (L.quotientFieldGraphSheafIsoOfEq D m hm K U X r T s h').hom) ≫
          (L.quotientFieldGraphSheafTestChangeIso D m hm K T X Y f).hom =
      (L.quotientFieldGraphSheafTestChangeIso D m hm K W X Y f).hom ≫
        (L.quotientFieldGraphSheafIsoOfEq D m hm K W Y (f ≫ q) U (f ≫ r)
          (L.quotientFieldGraphFamily_eq_precompose D m hm K W X Y f q U r h)).hom ≫
        (L.quotientFieldGraphSheafIsoOfEq D m hm K U Y (f ≫ r) T (f ≫ s)
          (L.quotientFieldGraphFamily_eq_precompose D m hm K U X Y f r T s h')).hom :=
  SubspaceGraphChart.graphSheafIsoOfEq_testChange_triple _ _ f q r h _ s h'

section OriginalChartOverlap
variable (c : Module.Basis
  (Fin (Module.finrank K W) ⊕ Fin (Module.finrank K (SubspaceGraphChart.complement W)))
  K (L.quotientFieldBorelLineIndex D m hm K → K))

/-- Same own-rank chart source sheaves have an old-overlap pullback Iso. -/
def quotientFieldGraphChartOverlapSheafIso :
    (Scheme.Modules.pullback (SubspaceGraphChart.overlapInclusion
      (SubspaceGraphChart.basisMatrix (L.quotientFieldSubspaceGraphBasis D m hm K W) c)).left).obj
        (L.quotientFieldGraphSheaf D m hm K W (L.quotientFieldSubspaceGraphChart D m hm K W)) ≅
      (Scheme.Modules.pullback (SubspaceGraphChart.overlapSender
        (SubspaceGraphChart.basisMatrix (L.quotientFieldSubspaceGraphBasis D m hm K W) c)).left).obj
          (L.quotientFieldGraphSheaf D m hm K W (L.quotientFieldSubspaceGraphChart D m hm K W)) :=
  SubspaceGraphChart.chartOverlapGraphSheafIso (L.quotientFieldSubspaceGraphBasis D m hm K W) c

/-- Forward chart-pullback transition retains the same whole carrier. -/
theorem quotientFieldGraphChartOverlapSheafIso_hom_inclusion :
    (Scheme.Modules.pullback (SubspaceGraphChart.overlapInclusion
      (SubspaceGraphChart.basisMatrix (L.quotientFieldSubspaceGraphBasis D m hm K W) c)).left).map
        (L.quotientFieldGraphSheafInclusion D m hm K W (L.quotientFieldSubspaceGraphChart D m hm K W) (𝟙 _)) ≫
        (SubspaceGraphChart.chartOverlapCarrierSheafIso (L.quotientFieldSubspaceGraphBasis D m hm K W) c).hom =
      (L.quotientFieldGraphChartOverlapSheafIso D m hm K W c).hom ≫
        (Scheme.Modules.pullback (SubspaceGraphChart.overlapSender
          (SubspaceGraphChart.basisMatrix (L.quotientFieldSubspaceGraphBasis D m hm K W) c)).left).map
            (SubspaceGraphChart.chartGraphSheafInclusion c) :=
  SubspaceGraphChart.chartOverlapGraphSheafIso_hom_inclusion (L.quotientFieldSubspaceGraphBasis D m hm K W) c

/-- The inverse chart-pullback transition also has its whole carrier triangle. -/
theorem quotientFieldGraphChartOverlapSheafIso_inv_inclusion :
    (Scheme.Modules.pullback (SubspaceGraphChart.overlapSender
      (SubspaceGraphChart.basisMatrix (L.quotientFieldSubspaceGraphBasis D m hm K W) c)).left).map
        (SubspaceGraphChart.chartGraphSheafInclusion c) ≫
        (SubspaceGraphChart.chartOverlapCarrierSheafIso (L.quotientFieldSubspaceGraphBasis D m hm K W) c).inv =
      (L.quotientFieldGraphChartOverlapSheafIso D m hm K W c).inv ≫
        (Scheme.Modules.pullback (SubspaceGraphChart.overlapInclusion
          (SubspaceGraphChart.basisMatrix (L.quotientFieldSubspaceGraphBasis D m hm K W) c)).left).map
            (L.quotientFieldGraphSheafInclusion D m hm K W (L.quotientFieldSubspaceGraphChart D m hm K W) (𝟙 _)) :=
  SubspaceGraphChart.chartOverlapGraphSheafIso_inv_inclusion (L.quotientFieldSubspaceGraphBasis D m hm K W) c
end OriginalChartOverlap

end LocalDensityMass.BasedLattice
