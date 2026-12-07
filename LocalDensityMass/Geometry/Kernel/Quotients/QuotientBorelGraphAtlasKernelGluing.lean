import LocalDensityMass.Foundations.FlagVarieties.Charts.GraphOpenPullbackCoherence
import LocalDensityMass.Geometry.Kernel.SchemeKernel.GraphAtlasKernelGluing

/-! Unconditional chart Isos and exact old overlaps for the same atlas. -/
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
open SubspaceGraphChart

variable (c : Module.Basis (Fin (Module.finrank K W) ⊕ Fin (Module.finrank K (complement W)))
  K (L.quotientFieldBorelLineIndex D m hm K → K))

/-- Same whole specialization, without a new premise. -/
theorem quotientFieldGraphAtlasCarrierChartIso_overlap :
    (Scheme.Modules.pullback (overlapInclusion (basisMatrix (L.quotientFieldSubspaceGraphBasis D m hm K W) c)).left).map
        (atlasCarrierChartIso (L.quotientFieldSubspaceGraphBasis D m hm K W)).inv ≫
      (nativePullbackSquareIsoStable (basisGluedChart c)
        (overlapInclusion (basisMatrix (L.quotientFieldSubspaceGraphBasis D m hm K W) c)).left (basisGluedChart (L.quotientFieldSubspaceGraphBasis D m hm K W))
        (overlapSender (basisMatrix (L.quotientFieldSubspaceGraphBasis D m hm K W) c)).left (atlasOverlapSquare (L.quotientFieldSubspaceGraphBasis D m hm K W) c).w).hom.app
          (atlasCarrierSheaf (k := K) (V := (L.quotientFieldBorelLineIndex D m hm K → K)) (I := Fin (Module.finrank K W)) (J := Fin (Module.finrank K (complement W)))) ≫
      (Scheme.Modules.pullback (overlapSender (basisMatrix (L.quotientFieldSubspaceGraphBasis D m hm K W) c)).left).map
        (atlasCarrierChartIso c).hom = (chartOverlapCarrierSheafIso (L.quotientFieldSubspaceGraphBasis D m hm K W) c).hom :=
  atlasCarrierChartIso_overlap (L.quotientFieldSubspaceGraphBasis D m hm K W) c

/-- Same whole specialization, without a new premise. -/
theorem quotientFieldGraphAtlasMixedTest_zero :
    atlasChartGraphIntoPulledCarrier (L.quotientFieldSubspaceGraphBasis D m hm K W) ≫
      (Scheme.Modules.pullback (basisGluedChart (L.quotientFieldSubspaceGraphBasis D m hm K W))).map (atlasChartTest c) = 0 :=
  atlasChartGraph_mixed_test_zero (L.quotientFieldSubspaceGraphBasis D m hm K W) c

/-- Same whole specialization, without a new premise. -/
theorem quotientFieldGraphAtlasChartTestsVanish :
    AtlasChartTestsVanish (L.quotientFieldSubspaceGraphBasis D m hm K W) :=
  atlasChartTestsVanish (L.quotientFieldSubspaceGraphBasis D m hm K W)

/-- Same whole specialization, without a new premise. -/
theorem quotientFieldGraphAtlasKernelChartMap_isIso :
    IsIso (L.quotientFieldGraphAtlasKernelChartMap D m hm K W) :=
  atlasKernelChartMap_isIso (L.quotientFieldSubspaceGraphBasis D m hm K W)

/-- The same old global kernel has the same local graph as its chart restriction. -/
def quotientFieldGraphAtlasKernelChartIso :
    (Scheme.Modules.pullback (L.quotientFieldGraphGluedChart D m hm K W)).obj
        (L.quotientFieldGraphAtlasKernelSheaf D m hm K W) ≅
      L.quotientFieldGraphSheaf D m hm K W
        (L.quotientFieldSubspaceGraphChart D m hm K W) :=
  atlasKernelChartIso (L.quotientFieldSubspaceGraphBasis D m hm K W)

/-- Exact old comparison or whole transition on the same own-rank chart. -/
theorem quotientFieldGraphAtlasKernelChartIso_hom :
    (L.quotientFieldGraphAtlasKernelChartIso D m hm K W).hom = L.quotientFieldGraphAtlasKernelChartMap D m hm K W :=
  atlasKernelChartIso_hom (L.quotientFieldSubspaceGraphBasis D m hm K W)

/-- Exact old comparison or whole transition on the same own-rank chart. -/
theorem quotientFieldGraphAtlasKernelChartIso_hom_inclusion :
    (L.quotientFieldGraphAtlasKernelChartIso D m hm K W).hom ≫ chartGraphSheafInclusion (L.quotientFieldSubspaceGraphBasis D m hm K W) =
      (Scheme.Modules.pullback (basisGluedChart (L.quotientFieldSubspaceGraphBasis D m hm K W))).map
        (L.quotientFieldGraphAtlasKernelInclusion D m hm K W) ≫
          (atlasCarrierChartIso (L.quotientFieldSubspaceGraphBasis D m hm K W)).hom :=
  atlasKernelChartIso_hom_inclusion (L.quotientFieldSubspaceGraphBasis D m hm K W)

/-- Exact old comparison or whole transition on the same own-rank chart. -/
theorem quotientFieldGraphAtlasKernelChartIso_inv_inclusion :
    (L.quotientFieldGraphAtlasKernelChartIso D m hm K W).inv ≫ (Scheme.Modules.pullback (basisGluedChart (L.quotientFieldSubspaceGraphBasis D m hm K W))).map
        (L.quotientFieldGraphAtlasKernelInclusion D m hm K W) =
      chartGraphSheafInclusion (L.quotientFieldSubspaceGraphBasis D m hm K W) ≫ (atlasCarrierChartIso (L.quotientFieldSubspaceGraphBasis D m hm K W)).inv :=
  atlasKernelChartIso_inv_inclusion (L.quotientFieldSubspaceGraphBasis D m hm K W)

/-- Exact old comparison or whole transition on the same own-rank chart. -/
theorem quotientFieldGraphAtlasKernelChartIso_overlap :
    ((Scheme.Modules.pullback (overlapInclusion (basisMatrix (L.quotientFieldSubspaceGraphBasis D m hm K W) c)).left).mapIso
        (L.quotientFieldGraphAtlasKernelChartIso D m hm K W)).symm ≪≫
      (nativePullbackSquareIsoStable (basisGluedChart c)
        (overlapInclusion (basisMatrix (L.quotientFieldSubspaceGraphBasis D m hm K W) c)).left (basisGluedChart (L.quotientFieldSubspaceGraphBasis D m hm K W))
        (overlapSender (basisMatrix (L.quotientFieldSubspaceGraphBasis D m hm K W) c)).left (atlasOverlapSquare (L.quotientFieldSubspaceGraphBasis D m hm K W) c).w).app
          (L.quotientFieldGraphAtlasKernelSheaf D m hm K W) ≪≫
      (Scheme.Modules.pullback (overlapSender (basisMatrix (L.quotientFieldSubspaceGraphBasis D m hm K W) c)).left).mapIso
        (atlasKernelChartIso c) = chartOverlapGraphSheafIso (L.quotientFieldSubspaceGraphBasis D m hm K W) c :=
  atlasKernelChartIso_overlap (L.quotientFieldSubspaceGraphBasis D m hm K W) c

end LocalDensityMass.BasedLattice
