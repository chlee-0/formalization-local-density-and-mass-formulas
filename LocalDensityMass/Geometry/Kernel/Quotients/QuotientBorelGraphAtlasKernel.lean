import LocalDensityMass.Geometry.Kernel.SchemeKernel.GraphAtlasKernel
import LocalDensityMass.Foundations.FlagVarieties.Charts.GraphAtlasTriple
import LocalDensityMass.Foundations.FlagVarieties.Charts.GraphSheaf

/-! Global atlas kernels and whole local lift criteria. -/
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

/-- A sheaf on the same glued graph Scheme, for every own-rank W. -/
abbrev quotientFieldGraphAtlasKernelSheaf :
    (L.quotientFieldGraphGlued D m hm K W).Modules :=
  atlasKernelSheaf (k := K) (I := Fin (Module.finrank K W))
    (J := Fin (Module.finrank K (complement W)))
    (V := L.quotientFieldBorelLineIndex D m hm K → K)

/-- The entire old carrier contains the exact global kernel. -/
def quotientFieldGraphAtlasKernelInclusion :
    L.quotientFieldGraphAtlasKernelSheaf D m hm K W ⟶
      L.quotientFieldGraphCarrierSheaf D m hm K
        (basisGluedOver (k := K) (I := Fin (Module.finrank K W))
          (J := Fin (Module.finrank K (complement W)))
          (V := L.quotientFieldBorelLineIndex D m hm K → K)) :=
  atlasKernelInclusion

/-- The same object is EXACTLY the kernel of all whole old basis-chart tests. -/
theorem quotientFieldGraphAtlasKernel_eq :
    L.quotientFieldGraphAtlasKernelSheaf D m hm K W =
      kernel (atlasAllChartTest (k := K) (I := Fin (Module.finrank K W))
        (J := Fin (Module.finrank K (complement W)))
        (V := L.quotientFieldBorelLineIndex D m hm K → K)) := rfl

/-- The global inclusion is a Mono for every rank. -/
theorem quotientFieldGraphAtlasKernelInclusion_mono :
    Mono (L.quotientFieldGraphAtlasKernelInclusion D m hm K W) :=
  atlasKernelInclusion_mono

/-- Every whole module-sheaf map lifts globally iff all own-rank chart graphs receive it. -/
theorem quotientFieldGraphAtlasKernel_local_lift_iff
    (M : (L.quotientFieldGraphGlued D m hm K W).Modules)
    (f : M ⟶ L.quotientFieldGraphCarrierSheaf D m hm K
      (basisGluedOver (k := K) (I := Fin (Module.finrank K W))
        (J := Fin (Module.finrank K (complement W)))
        (V := L.quotientFieldBorelLineIndex D m hm K → K))) :
    (∃! g : M ⟶ L.quotientFieldGraphAtlasKernelSheaf D m hm K W,
      g ≫ L.quotientFieldGraphAtlasKernelInclusion D m hm K W = f) ↔
      ∀ b : Module.Basis (Fin (Module.finrank K W) ⊕ Fin (Module.finrank K (complement W)))
          K (L.quotientFieldBorelLineIndex D m hm K → K),
        ∃! g : (Scheme.Modules.pullback (basisGluedChart b)).obj M ⟶
          L.quotientFieldGraphSheaf D m hm K W
            (L.quotientFieldSubspaceGraphChart D m hm K W),
          g ≫ chartGraphSheafInclusion b =
            (Scheme.Modules.pullback (basisGluedChart b)).map f ≫ (atlasCarrierChartIso b).hom :=
  atlasKernel_local_lift_iff M f

/-- The chart of same W receives the kernel's canonical whole map. -/
def quotientFieldGraphAtlasKernelChartMap :
    (Scheme.Modules.pullback (L.quotientFieldGraphGluedChart D m hm K W)).obj
        (L.quotientFieldGraphAtlasKernelSheaf D m hm K W) ⟶
      L.quotientFieldGraphSheaf D m hm K W
        (L.quotientFieldSubspaceGraphChart D m hm K W) :=
  atlasKernelChartMap (L.quotientFieldSubspaceGraphBasis D m hm K W)

/-- Both the inclusion and the entire carrier are retained in the local triangle. -/
theorem quotientFieldGraphAtlasKernelChartMap_inclusion :
    L.quotientFieldGraphAtlasKernelChartMap D m hm K W ≫
      L.quotientFieldGraphSheafInclusion D m hm K W
        (L.quotientFieldSubspaceGraphChart D m hm K W) (𝟙 _) =
      (Scheme.Modules.pullback (L.quotientFieldGraphGluedChart D m hm K W)).map
        (L.quotientFieldGraphAtlasKernelInclusion D m hm K W) ≫
          (atlasCarrierChartIso (L.quotientFieldSubspaceGraphBasis D m hm K W)).hom :=
  atlasKernelChartMap_inclusion (L.quotientFieldSubspaceGraphBasis D m hm K W)

/-- The canonical whole chart map is a Mono, without claiming it is an Iso. -/
theorem quotientFieldGraphAtlasKernelChartMap_mono :
    Mono (L.quotientFieldGraphAtlasKernelChartMap D m hm K W) :=
  atlasKernelChartMap_mono (L.quotientFieldSubspaceGraphBasis D m hm K W)

end LocalDensityMass.BasedLattice
