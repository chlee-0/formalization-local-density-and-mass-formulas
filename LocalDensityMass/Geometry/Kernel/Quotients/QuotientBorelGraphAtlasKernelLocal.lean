import LocalDensityMass.Geometry.Kernel.Quotients.QuotientBorelGraphAtlasKernel
import LocalDensityMass.Geometry.Kernel.SchemeKernel.GraphAtlasKernelLocal

/-! Same local kernel limits, exact Iso criterion, and unconditional overlap tests. -/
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

/-- The chosen old chart pullback preserves the whole global kernel fork. -/
def quotientFieldGraphAtlasKernelChartIsLimit :
    IsLimit ((KernelFork.ofι
      (L.quotientFieldGraphAtlasKernelInclusion D m hm K W)
      (show L.quotientFieldGraphAtlasKernelInclusion D m hm K W ≫
        atlasAllChartTest = 0 from kernel.condition _)).map
      (Scheme.Modules.pullback (L.quotientFieldGraphGluedChart D m hm K W))) :=
  atlasKernelChartIsLimit (L.quotientFieldSubspaceGraphBasis D m hm K W)

/-- The exact local Iso target is EQUIVALENT to all old restricted quotient tests. -/
theorem quotientFieldGraphAtlasKernelChartMap_isIso_iff :
    IsIso (L.quotientFieldGraphAtlasKernelChartMap D m hm K W) ↔
      ∀ c : Module.Basis (Fin (Module.finrank K W) ⊕ Fin (Module.finrank K (complement W)))
          K (L.quotientFieldBorelLineIndex D m hm K → K),
        atlasChartGraphIntoPulledCarrier (L.quotientFieldSubspaceGraphBasis D m hm K W) ≫
          (Scheme.Modules.pullback (L.quotientFieldGraphGluedChart D m hm K W)).map
            (atlasChartTest c) = 0 :=
  atlasKernelChartMap_isIso_iff (L.quotientFieldSubspaceGraphBasis D m hm K W)

/-- Conditional assembly only: the explicit all-test vanishing hypothesis is not discharged. -/
def quotientFieldGraphAtlasKernelChartIsoOfVanish
    (h : AtlasChartTestsVanish (L.quotientFieldSubspaceGraphBasis D m hm K W)) :
    (Scheme.Modules.pullback (L.quotientFieldGraphGluedChart D m hm K W)).obj
        (L.quotientFieldGraphAtlasKernelSheaf D m hm K W) ≅
      L.quotientFieldGraphSheaf D m hm K W
        (L.quotientFieldSubspaceGraphChart D m hm K W) :=
  atlasKernelChartIsoOfVanish (L.quotientFieldSubspaceGraphBasis D m hm K W) h

/-- The conditional Iso retains EXACTLY the same existing comparison map. -/
theorem quotientFieldGraphAtlasKernelChartIsoOfVanish_hom
    (h : AtlasChartTestsVanish (L.quotientFieldSubspaceGraphBasis D m hm K W)) :
    (L.quotientFieldGraphAtlasKernelChartIsoOfVanish D m hm K W h).hom =
      L.quotientFieldGraphAtlasKernelChartMap D m hm K W := rfl

/-- The conditional whole inverse triangle uses the same inclusion and entire carrier. -/
theorem quotientFieldGraphAtlasKernelChartIsoOfVanish_inv_inclusion
    (h : AtlasChartTestsVanish (L.quotientFieldSubspaceGraphBasis D m hm K W)) :
    (L.quotientFieldGraphAtlasKernelChartIsoOfVanish D m hm K W h).inv ≫
      (Scheme.Modules.pullback (L.quotientFieldGraphGluedChart D m hm K W)).map
        (L.quotientFieldGraphAtlasKernelInclusion D m hm K W) =
      L.quotientFieldGraphSheafInclusion D m hm K W
        (L.quotientFieldSubspaceGraphChart D m hm K W) (𝟙 _) ≫
          (atlasCarrierChartIso (L.quotientFieldSubspaceGraphBasis D m hm K W)).inv :=
  atlasKernelChartInverse_inclusion (L.quotientFieldSubspaceGraphBasis D m hm K W) h

/-- The chosen chart's SELF test vanishes without any new compatibility hypothesis. -/
theorem quotientFieldGraphAtlasKernel_self_test_zero :
    atlasChartGraphIntoPulledCarrier (L.quotientFieldSubspaceGraphBasis D m hm K W) ≫
      (Scheme.Modules.pullback (L.quotientFieldGraphGluedChart D m hm K W)).map
        (atlasChartTest (L.quotientFieldSubspaceGraphBasis D m hm K W)) = 0 :=
  atlasChartGraph_self_test_zero (L.quotientFieldSubspaceGraphBasis D m hm K W)

/-- On the entire old overlap, the first graph kills the second whole quotient. -/
theorem quotientFieldGraphAtlasOverlap_quotient_zero
    (c : Module.Basis (Fin (Module.finrank K W) ⊕ Fin (Module.finrank K (complement W)))
      K (L.quotientFieldBorelLineIndex D m hm K → K)) :
    (Scheme.Modules.pullback
      (overlapInclusion (basisMatrix (L.quotientFieldSubspaceGraphBasis D m hm K W) c)).left).map
      (L.quotientFieldGraphSheafInclusion D m hm K W
        (L.quotientFieldSubspaceGraphChart D m hm K W) (𝟙 _)) ≫
      (chartOverlapCarrierSheafIso (L.quotientFieldSubspaceGraphBasis D m hm K W) c).hom ≫
      (Scheme.Modules.pullback
        (overlapSender (basisMatrix (L.quotientFieldSubspaceGraphBasis D m hm K W) c)).left).map
        (chartGraphSheafProjection c) = 0 :=
  atlasOverlap_forward_quotient_zero (L.quotientFieldSubspaceGraphBasis D m hm K W) c

/-- Same old chart intersection gives exact image/preimage opens on the glued Z. -/
theorem quotientFieldGraphAtlasOverlap_image_preimage
    (c : Module.Basis (Fin (Module.finrank K W) ⊕ Fin (Module.finrank K (complement W)))
      K (L.quotientFieldBorelLineIndex D m hm K → K))
    (U : (L.quotientFieldSubspaceGraphChart D m hm K W).left.Opens) :
    letI : IsOpenImmersion (L.quotientFieldGraphGluedChart D m hm K W) :=
      L.quotientFieldGraphGluedChart_open D m hm K W
    letI : IsOpenImmersion
      (overlapSender (basisMatrix (L.quotientFieldSubspaceGraphBasis D m hm K W) c)).left :=
      basisOverlapSender_open (L.quotientFieldSubspaceGraphBasis D m hm K W) c
    (basisGluedChart c) ⁻¹ᵁ ((L.quotientFieldGraphGluedChart D m hm K W) ''ᵁ U) =
      (overlapSender (basisMatrix (L.quotientFieldSubspaceGraphBasis D m hm K W) c)).left ''ᵁ
        ((overlapInclusion (basisMatrix (L.quotientFieldSubspaceGraphBasis D m hm K W) c)).left ⁻¹ᵁ U) :=
  atlasOverlap_image_preimage (L.quotientFieldSubspaceGraphBasis D m hm K W) c U

end LocalDensityMass.BasedLattice
