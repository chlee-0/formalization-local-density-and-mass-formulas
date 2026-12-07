import LocalDensityMass.Geometry.Kernel.Quotients.QuotientBorelGraphAtlasKernelLocal
import LocalDensityMass.Foundations.FlatDescent.OpenModuleBaseChange

/-! Open base change for same charts and whole quotient sheaves. -/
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

/-- The whole functor comparison on every own-rank atlas overlap. -/
def quotientFieldGraphAtlasOverlapOpenBaseChangeIso
    (c : Module.Basis (Fin (Module.finrank K W) ⊕ Fin (Module.finrank K (complement W)))
      K (L.quotientFieldBorelLineIndex D m hm K → K)) :
    Scheme.Modules.pushforward (basisGluedChart c) ⋙
        Scheme.Modules.pullback (L.quotientFieldGraphGluedChart D m hm K W) ≅
      Scheme.Modules.pullback
          (overlapSender (basisMatrix (L.quotientFieldSubspaceGraphBasis D m hm K W) c)).left ⋙
        Scheme.Modules.pushforward
          (overlapInclusion (basisMatrix (L.quotientFieldSubspaceGraphBasis D m hm K W) c)).left :=
  atlasOverlapOpenBaseChangeIso (L.quotientFieldSubspaceGraphBasis D m hm K W) c

/-- The entire quotient sheaf has this base-change Iso. -/
def quotientFieldGraphAtlasOverlapQuotientBaseChangeIso
    (c : Module.Basis (Fin (Module.finrank K W) ⊕ Fin (Module.finrank K (complement W)))
      K (L.quotientFieldBorelLineIndex D m hm K → K)) :
    (Scheme.Modules.pullback (L.quotientFieldGraphGluedChart D m hm K W)).obj
        ((Scheme.Modules.pushforward (basisGluedChart c)).obj
          (L.quotientFieldGraphQuotientSheaf D m hm K W
            (L.quotientFieldSubspaceGraphChart D m hm K W))) ≅
      (Scheme.Modules.pushforward
          (overlapInclusion (basisMatrix (L.quotientFieldSubspaceGraphBasis D m hm K W) c)).left).obj
        ((Scheme.Modules.pullback
          (overlapSender (basisMatrix (L.quotientFieldSubspaceGraphBasis D m hm K W) c)).left).obj
          (L.quotientFieldGraphQuotientSheaf D m hm K W
            (L.quotientFieldSubspaceGraphChart D m hm K W))) :=
  atlasOverlapQuotientBaseChangeIso (L.quotientFieldSubspaceGraphBasis D m hm K W) c

/-- The same old chart square and exact image opens satisfy the ring equation. -/
theorem quotientFieldGraphAtlasOverlap_ringMap
    (c : Module.Basis (Fin (Module.finrank K W) ⊕ Fin (Module.finrank K (complement W)))
      K (L.quotientFieldBorelLineIndex D m hm K → K))
    (U : (L.quotientFieldSubspaceGraphChart D m hm K W).left.Opens) :
    letI : IsOpenImmersion (L.quotientFieldGraphGluedChart D m hm K W) :=
      L.quotientFieldGraphGluedChart_open D m hm K W
    letI : IsOpenImmersion
      (overlapSender (basisMatrix (L.quotientFieldSubspaceGraphBasis D m hm K W) c)).left :=
      basisOverlapSender_open (L.quotientFieldSubspaceGraphBasis D m hm K W) c
    ((L.quotientFieldGraphGluedChart D m hm K W).appIso U).inv ≫
        (basisGluedChart c).app ((L.quotientFieldGraphGluedChart D m hm K W) ''ᵁ U) ≫
        (object K (Fin (Module.finrank K W)) (Fin (Module.finrank K (complement W)))).left.presheaf.map
          (eqToHom (L.quotientFieldGraphAtlasOverlap_image_preimage D m hm K W c U).symm).op =
      (overlapInclusion (basisMatrix (L.quotientFieldSubspaceGraphBasis D m hm K W) c)).left.app U ≫
        ((overlapSender (basisMatrix (L.quotientFieldSubspaceGraphBasis D m hm K W) c)).left.appIso
          ((overlapInclusion (basisMatrix (L.quotientFieldSubspaceGraphBasis D m hm K W) c)).left ⁻¹ᵁ U)).inv := by
  letI := L.quotientFieldGraphGluedChart_open D m hm K W
  letI := basisOverlapSender_open (L.quotientFieldSubspaceGraphBasis D m hm K W) c
  exact nativeOpenSquare_ringMap
    (overlapInclusion (basisMatrix (L.quotientFieldSubspaceGraphBasis D m hm K W) c)).left
    (overlapSender (basisMatrix (L.quotientFieldSubspaceGraphBasis D m hm K W) c)).left
    (L.quotientFieldGraphGluedChart D m hm K W) (basisGluedChart c)
    (atlasOverlapSquare (L.quotientFieldSubspaceGraphBasis D m hm K W) c) U

end LocalDensityMass.BasedLattice
