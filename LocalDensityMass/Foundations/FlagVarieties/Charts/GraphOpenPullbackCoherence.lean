import LocalDensityMass.Foundations.FlagVarieties.Charts.GraphOpenBaseChange
import LocalDensityMass.Foundations.FlatDescent.OpenPullbackCoherence

/-! Exact Scheme mates and mixed-test overlap criterion for same graph atlas. -/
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

/-- The same base-change map is the Scheme-adjoint transpose. -/
theorem quotientFieldGraphAtlasOverlapOpenBaseChange_mate
    (c : Module.Basis (Fin (Module.finrank K W) ⊕ Fin (Module.finrank K (complement W)))
      K (L.quotientFieldBorelLineIndex D m hm K → K))
    (M : (L.quotientFieldSubspaceGraphChart D m hm K W).left.Modules) :
    letI : IsOpenImmersion (L.quotientFieldGraphGluedChart D m hm K W) :=
      L.quotientFieldGraphGluedChart_open D m hm K W
    letI : IsOpenImmersion
      (overlapSender (basisMatrix (L.quotientFieldSubspaceGraphBasis D m hm K W) c)).left :=
      basisOverlapSender_open (L.quotientFieldSubspaceGraphBasis D m hm K W) c
    (Scheme.Modules.pullbackPushforwardAdjunction
        (overlapInclusion (basisMatrix (L.quotientFieldSubspaceGraphBasis D m hm K W) c)).left).homEquiv _ _
      ((nativePullbackSquareIsoStable (basisGluedChart c)
          (overlapInclusion (basisMatrix (L.quotientFieldSubspaceGraphBasis D m hm K W) c)).left
          (L.quotientFieldGraphGluedChart D m hm K W)
          (overlapSender (basisMatrix (L.quotientFieldSubspaceGraphBasis D m hm K W) c)).left
          (atlasOverlapSquare (L.quotientFieldSubspaceGraphBasis D m hm K W) c).w).hom.app
            ((Scheme.Modules.pushforward (basisGluedChart c)).obj M) ≫
        (Scheme.Modules.pullback
          (overlapSender (basisMatrix (L.quotientFieldSubspaceGraphBasis D m hm K W) c)).left).map
            ((Scheme.Modules.pullbackPushforwardAdjunction (basisGluedChart c)).counit.app M)) =
      (nativeOpenSquare_pullbackPushforwardIsoStable
        (overlapInclusion (basisMatrix (L.quotientFieldSubspaceGraphBasis D m hm K W) c)).left
        (overlapSender (basisMatrix (L.quotientFieldSubspaceGraphBasis D m hm K W) c)).left
        (L.quotientFieldGraphGluedChart D m hm K W) (basisGluedChart c)
        (atlasOverlapSquare (L.quotientFieldSubspaceGraphBasis D m hm K W) c)).hom.app M := by
  letI := L.quotientFieldGraphGluedChart_open D m hm K W
  letI := basisGluedChart_open c
  letI := overlapInclusion_open (basisMatrix (L.quotientFieldSubspaceGraphBasis D m hm K W) c)
  letI := basisOverlapSender_open (L.quotientFieldSubspaceGraphBasis D m hm K W) c
  exact nativeOpenSquare_pullbackPushforwardIsoStable_mate
    (overlapInclusion (basisMatrix (L.quotientFieldSubspaceGraphBasis D m hm K W) c)).left
    (overlapSender (basisMatrix (L.quotientFieldSubspaceGraphBasis D m hm K W) c)).left
    (L.quotientFieldGraphGluedChart D m hm K W) (basisGluedChart c)
    (atlasOverlapSquare (L.quotientFieldSubspaceGraphBasis D m hm K W) c) M

/-- Whole equality to the same existing base-change Iso, retaining both maps. -/
theorem quotientFieldGraphAtlasOverlapOpenBaseChangeStable_eq
    (c : Module.Basis (Fin (Module.finrank K W) ⊕ Fin (Module.finrank K (complement W)))
      K (L.quotientFieldBorelLineIndex D m hm K → K)) :
    letI : IsOpenImmersion (L.quotientFieldGraphGluedChart D m hm K W) :=
      L.quotientFieldGraphGluedChart_open D m hm K W
    letI : IsOpenImmersion
      (overlapSender (basisMatrix (L.quotientFieldSubspaceGraphBasis D m hm K W) c)).left :=
      basisOverlapSender_open (L.quotientFieldSubspaceGraphBasis D m hm K W) c
    nativeOpenSquare_pullbackPushforwardIsoStable
        (overlapInclusion (basisMatrix (L.quotientFieldSubspaceGraphBasis D m hm K W) c)).left
        (overlapSender (basisMatrix (L.quotientFieldSubspaceGraphBasis D m hm K W) c)).left
        (L.quotientFieldGraphGluedChart D m hm K W) (basisGluedChart c)
        (atlasOverlapSquare (L.quotientFieldSubspaceGraphBasis D m hm K W) c) =
      L.quotientFieldGraphAtlasOverlapOpenBaseChangeIso D m hm K W c := by
  letI := L.quotientFieldGraphGluedChart_open D m hm K W
  letI := basisOverlapSender_open (L.quotientFieldSubspaceGraphBasis D m hm K W) c
  exact openSquare_pullbackPushforwardIsoStable_eq _ _ _ _ _

/-- Every mixed whole chart test vanishes IFF its exact overlap transpose does. -/
theorem quotientFieldGraphAtlasMixedTest_zero_iff
    (c : Module.Basis (Fin (Module.finrank K W) ⊕ Fin (Module.finrank K (complement W)))
      K (L.quotientFieldBorelLineIndex D m hm K → K)) :
    atlasChartGraphIntoPulledCarrier (L.quotientFieldSubspaceGraphBasis D m hm K W) ≫
        (Scheme.Modules.pullback (L.quotientFieldGraphGluedChart D m hm K W)).map
          (atlasChartTest c) = 0 ↔
      atlasMixedTestOverlapArrow (L.quotientFieldSubspaceGraphBasis D m hm K W) c = 0 :=
  atlasMixedTest_zero_iff (L.quotientFieldSubspaceGraphBasis D m hm K W) c

end LocalDensityMass.BasedLattice
