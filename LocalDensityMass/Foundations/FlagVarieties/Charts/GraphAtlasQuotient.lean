import LocalDensityMass.Geometry.Kernel.Quotients.QuotientBorelGraphAtlasKernelGluing
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.GraphAtlasQuotient

/-! Whole quotient and old own-rank local quotient descent on the same atlas. -/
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

open Module

/-- Exact cokernel of the same whole global graph inclusion. -/
abbrev quotientFieldGraphAtlasQuotientSheaf :
    (L.quotientFieldGraphGlued D m hm K W).Modules :=
  atlasQuotientSheaf (k := K) (I := Fin (Module.finrank K W)) (J := Fin (Module.finrank K (complement W))) (V := L.quotientFieldBorelLineIndex D m hm K → K)

/-- Exact whole quotient arrow for every own-rank W. -/
def quotientFieldGraphAtlasQuotientProjection :
    atlasCarrierSheaf (k := K) (I := Fin (Module.finrank K W)) (J := Fin (Module.finrank K (complement W))) (V := L.quotientFieldBorelLineIndex D m hm K → K) ⟶ L.quotientFieldGraphAtlasQuotientSheaf D m hm K W :=
  atlasQuotientProjection

/-- The same quotient projection is literally cokernel.π. -/
theorem quotientFieldGraphAtlasQuotientProjection_eq :
    L.quotientFieldGraphAtlasQuotientProjection D m hm K W =
      cokernel.π (L.quotientFieldGraphAtlasKernelInclusion D m hm K W) := rfl

/-- Same whole quotient specialization. No added compatibility premise. -/
theorem quotientFieldGraphAtlasQuotientProjection_epi :
    Epi (L.quotientFieldGraphAtlasQuotientProjection D m hm K W) :=
  atlasQuotientProjection_epi

/-- Same whole quotient specialization. No added compatibility premise. -/
theorem quotientFieldGraphAtlasQuotient_desc_iff
    (M : (basisGlued (k := K) (I := Fin (Module.finrank K W)) (J := Fin (Module.finrank K (complement W))) (V := (L.quotientFieldBorelLineIndex D m hm K → K))).Modules)
    (f : atlasCarrierSheaf (k := K) (V := (L.quotientFieldBorelLineIndex D m hm K → K)) (I := Fin (Module.finrank K W)) (J := Fin (Module.finrank K (complement W))) ⟶ M) :
    (∃! g : atlasQuotientSheaf (k := K) (V := (L.quotientFieldBorelLineIndex D m hm K → K)) (I := Fin (Module.finrank K W)) (J := Fin (Module.finrank K (complement W))) ⟶ M,
      atlasQuotientProjection ≫ g = f) ↔ atlasKernelInclusion ≫ f = 0 :=
  atlasQuotient_desc_iff M f

/-- Same whole quotient specialization. No added compatibility premise. -/
def quotientFieldGraphAtlasQuotientKernel :
    IsLimit (KernelFork.ofι (atlasKernelInclusion (k := K) (V := (L.quotientFieldBorelLineIndex D m hm K → K)) (I := Fin (Module.finrank K W)) (J := Fin (Module.finrank K (complement W))))
      (show atlasKernelInclusion ≫ atlasQuotientProjection = 0 from cokernel.condition _)) :=
  atlasQuotientKernel

/-- Same whole quotient specialization. No added compatibility premise. -/
def quotientFieldGraphAtlasQuotientPullbackIsColimit {X : Scheme.{u}}
    (f : X ⟶ basisGlued (k := K) (I := Fin (Module.finrank K W)) (J := Fin (Module.finrank K (complement W))) (V := (L.quotientFieldBorelLineIndex D m hm K → K))) :
    IsColimit ((CokernelCofork.ofπ
      (L.quotientFieldGraphAtlasQuotientProjection D m hm K W)
      (show atlasKernelInclusion ≫ atlasQuotientProjection = 0 from cokernel.condition _)).map
      (Scheme.Modules.pullback f)) :=
  atlasQuotientPullbackIsColimit f

/-- Same whole quotient specialization. No added compatibility premise. -/
def quotientFieldGraphAtlasQuotientChartIso  :
    (Scheme.Modules.pullback (basisGluedChart (L.quotientFieldSubspaceGraphBasis D m hm K W))).obj
        (L.quotientFieldGraphAtlasQuotientSheaf D m hm K W) ≅
      chartQuotientSheaf (k := K) (I := Fin (Module.finrank K W)) (J := Fin (Module.finrank K (complement W))) :=
  atlasQuotientChartIso (L.quotientFieldSubspaceGraphBasis D m hm K W)

/-- Same whole quotient specialization. No added compatibility premise. -/
theorem quotientFieldGraphAtlasQuotientChartIso_hom_projection  :
    (Scheme.Modules.pullback (basisGluedChart (L.quotientFieldSubspaceGraphBasis D m hm K W))).map
        (L.quotientFieldGraphAtlasQuotientProjection D m hm K W) ≫
      (L.quotientFieldGraphAtlasQuotientChartIso D m hm K W).hom = (atlasCarrierChartIso (L.quotientFieldSubspaceGraphBasis D m hm K W)).hom ≫ chartGraphSheafProjection (L.quotientFieldSubspaceGraphBasis D m hm K W) :=
  atlasQuotientChartIso_hom_projection (L.quotientFieldSubspaceGraphBasis D m hm K W)

/-- Same whole quotient specialization. No added compatibility premise. -/
theorem quotientFieldGraphAtlasQuotientChartIso_inv_projection  :
    (atlasCarrierChartIso (L.quotientFieldSubspaceGraphBasis D m hm K W)).hom ≫ chartGraphSheafProjection (L.quotientFieldSubspaceGraphBasis D m hm K W) ≫ (L.quotientFieldGraphAtlasQuotientChartIso D m hm K W).inv =
      (Scheme.Modules.pullback (basisGluedChart (L.quotientFieldSubspaceGraphBasis D m hm K W))).map
        (L.quotientFieldGraphAtlasQuotientProjection D m hm K W) :=
  atlasQuotientChartIso_inv_projection (L.quotientFieldSubspaceGraphBasis D m hm K W)

/-- Same whole quotient specialization. No added compatibility premise. -/
def quotientFieldGraphAtlasOverlapQuotientIso (c : Basis (Fin (Module.finrank K W) ⊕ Fin (Module.finrank K (complement W))) K (L.quotientFieldBorelLineIndex D m hm K → K)) :
    (Scheme.Modules.pullback (overlapInclusion (basisMatrix (L.quotientFieldSubspaceGraphBasis D m hm K W) c)).left).obj
        (chartQuotientSheaf (k := K) (I := Fin (Module.finrank K W)) (J := Fin (Module.finrank K (complement W)))) ≅
      (Scheme.Modules.pullback (overlapSender (basisMatrix (L.quotientFieldSubspaceGraphBasis D m hm K W) c)).left).obj
        (chartQuotientSheaf (k := K) (I := Fin (Module.finrank K W)) (J := Fin (Module.finrank K (complement W)))) :=
  chartOverlapQuotientSheafIso (L.quotientFieldSubspaceGraphBasis D m hm K W) c

/-- Same whole quotient specialization. No added compatibility premise. -/
theorem quotientFieldGraphAtlasOverlapQuotientIso_hom_projection (c : Basis (Fin (Module.finrank K W) ⊕ Fin (Module.finrank K (complement W))) K (L.quotientFieldBorelLineIndex D m hm K → K)) :
    (Scheme.Modules.pullback (overlapInclusion (basisMatrix (L.quotientFieldSubspaceGraphBasis D m hm K W) c)).left).map
        (chartGraphSheafProjection (L.quotientFieldSubspaceGraphBasis D m hm K W)) ≫ (L.quotientFieldGraphAtlasOverlapQuotientIso D m hm K W c).hom =
      (chartOverlapCarrierSheafIso (L.quotientFieldSubspaceGraphBasis D m hm K W) c).hom ≫
        (Scheme.Modules.pullback (overlapSender (basisMatrix (L.quotientFieldSubspaceGraphBasis D m hm K W) c)).left).map
          (chartGraphSheafProjection c) :=
  chartOverlapQuotientSheafIso_hom_projection (L.quotientFieldSubspaceGraphBasis D m hm K W) c

/-- Same whole quotient specialization. No added compatibility premise. -/
theorem quotientFieldGraphAtlasOverlapQuotientIso_inv_projection (c : Basis (Fin (Module.finrank K W) ⊕ Fin (Module.finrank K (complement W))) K (L.quotientFieldBorelLineIndex D m hm K → K)) :
    (Scheme.Modules.pullback (overlapSender (basisMatrix (L.quotientFieldSubspaceGraphBasis D m hm K W) c)).left).map
        (chartGraphSheafProjection c) ≫ (L.quotientFieldGraphAtlasOverlapQuotientIso D m hm K W c).inv =
      (chartOverlapCarrierSheafIso (L.quotientFieldSubspaceGraphBasis D m hm K W) c).inv ≫
        (Scheme.Modules.pullback (overlapInclusion (basisMatrix (L.quotientFieldSubspaceGraphBasis D m hm K W) c)).left).map
          (chartGraphSheafProjection (L.quotientFieldSubspaceGraphBasis D m hm K W)) :=
  chartOverlapQuotientSheafIso_inv_projection (L.quotientFieldSubspaceGraphBasis D m hm K W) c

/-- Same whole quotient specialization. No added compatibility premise. -/
theorem quotientFieldGraphAtlasOverlapQuotientIso_hom_eq (c : Basis (Fin (Module.finrank K W) ⊕ Fin (Module.finrank K (complement W))) K (L.quotientFieldBorelLineIndex D m hm K → K)) :
    (L.quotientFieldGraphAtlasOverlapQuotientIso D m hm K W c).hom =
      (Scheme.Modules.pullback (overlapInclusion (basisMatrix (L.quotientFieldSubspaceGraphBasis D m hm K W) c)).left).map (chartGraphSheafSection (L.quotientFieldSubspaceGraphBasis D m hm K W)) ≫
        (chartOverlapCarrierSheafIso (L.quotientFieldSubspaceGraphBasis D m hm K W) c).hom ≫
      (Scheme.Modules.pullback (overlapSender (basisMatrix (L.quotientFieldSubspaceGraphBasis D m hm K W) c)).left).map (chartGraphSheafProjection c) :=
  chartOverlapQuotientSheafIso_hom_eq (L.quotientFieldSubspaceGraphBasis D m hm K W) c

/-- Same whole quotient specialization. No added compatibility premise. -/
theorem quotientFieldGraphAtlasOverlapQuotientIso_inv_eq (c : Basis (Fin (Module.finrank K W) ⊕ Fin (Module.finrank K (complement W))) K (L.quotientFieldBorelLineIndex D m hm K → K)) :
    (L.quotientFieldGraphAtlasOverlapQuotientIso D m hm K W c).inv =
      (Scheme.Modules.pullback (overlapSender (basisMatrix (L.quotientFieldSubspaceGraphBasis D m hm K W) c)).left).map (chartGraphSheafSection c) ≫
        (chartOverlapCarrierSheafIso (L.quotientFieldSubspaceGraphBasis D m hm K W) c).inv ≫
      (Scheme.Modules.pullback (overlapInclusion (basisMatrix (L.quotientFieldSubspaceGraphBasis D m hm K W) c)).left).map (chartGraphSheafProjection (L.quotientFieldSubspaceGraphBasis D m hm K W)) :=
  chartOverlapQuotientSheafIso_inv_eq (L.quotientFieldSubspaceGraphBasis D m hm K W) c

/-- Same whole quotient specialization. No added compatibility premise. -/
theorem quotientFieldGraphAtlasPulledQuotientTransition_self 
    (X : Over (NaiveOrthogonal.Base (A := K))) (z : X ⟶ overlapObject (basisMatrix (L.quotientFieldSubspaceGraphBasis D m hm K W) (L.quotientFieldSubspaceGraphBasis D m hm K W))) :
    chartPulledQuotientTransition (L.quotientFieldSubspaceGraphBasis D m hm K W) (L.quotientFieldSubspaceGraphBasis D m hm K W) X z =
      chartQuotientPullbackCongr X
        (congrArg (fun v => z ≫ v) (basisSelfOverlap_sender (L.quotientFieldSubspaceGraphBasis D m hm K W)).symm) :=
  chartPulledQuotientTransition_self (L.quotientFieldSubspaceGraphBasis D m hm K W) X z

/-- Same whole quotient specialization. No added compatibility premise. -/
theorem quotientFieldGraphAtlasPulledQuotientTransition_cocycle (c d : Basis (Fin (Module.finrank K W) ⊕ Fin (Module.finrank K (complement W))) K (L.quotientFieldBorelLineIndex D m hm K → K))
    (X : Over (NaiveOrthogonal.Base (A := K))) (z : X ⟶ basisTripleObject (L.quotientFieldSubspaceGraphBasis D m hm K W) c d) :
    chartPulledQuotientTransition (L.quotientFieldSubspaceGraphBasis D m hm K W) c X (z ≫ pullback.fst _ _) ≪≫
      chartQuotientPullbackCongr X (chartTriple_middle (L.quotientFieldSubspaceGraphBasis D m hm K W) c d X z) ≪≫
      chartPulledQuotientTransition c d X (z ≫ pullback.snd _ _) =
    (chartQuotientPullbackCongr X (chartTriple_source (L.quotientFieldSubspaceGraphBasis D m hm K W) c d X z)).symm ≪≫
      chartPulledQuotientTransition (L.quotientFieldSubspaceGraphBasis D m hm K W) d X (z ≫ basisTripleComposition (L.quotientFieldSubspaceGraphBasis D m hm K W) c d) ≪≫
      chartQuotientPullbackCongr X (chartTriple_target (L.quotientFieldSubspaceGraphBasis D m hm K W) c d X z) :=
  chartPulledQuotientTransition_cocycle (L.quotientFieldSubspaceGraphBasis D m hm K W) c d X z

/-- Same whole quotient specialization. No added compatibility premise. -/
theorem quotientFieldGraphAtlasPulledQuotientTransition_intersection_cocycle (c d : Basis (Fin (Module.finrank K W) ⊕ Fin (Module.finrank K (complement W))) K (L.quotientFieldBorelLineIndex D m hm K → K))
    (X : Over (NaiveOrthogonal.Base (A := K))) (z : X ⟶ basisIntersectionObject (L.quotientFieldSubspaceGraphBasis D m hm K W) c d) :
    chartPulledQuotientTransition (L.quotientFieldSubspaceGraphBasis D m hm K W) c X (z ≫ pullback.fst _ _) ≪≫
      chartQuotientPullbackCongr X (chartIntersection_middle (L.quotientFieldSubspaceGraphBasis D m hm K W) c d X z) ≪≫
      chartPulledQuotientTransition c d X (z ≫ basisIntersectionNext (L.quotientFieldSubspaceGraphBasis D m hm K W) c d) =
    (chartQuotientPullbackCongr X (chartIntersection_source (L.quotientFieldSubspaceGraphBasis D m hm K W) c d X z)).symm ≪≫
      chartPulledQuotientTransition (L.quotientFieldSubspaceGraphBasis D m hm K W) d X (z ≫ pullback.snd _ _) ≪≫
      chartQuotientPullbackCongr X (chartIntersection_target (L.quotientFieldSubspaceGraphBasis D m hm K W) c d X z) :=
  chartPulledQuotientTransition_intersection_cocycle (L.quotientFieldSubspaceGraphBasis D m hm K W) c d X z

end LocalDensityMass.BasedLattice
