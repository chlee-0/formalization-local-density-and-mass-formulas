import LocalDensityMass.Foundations.FlagVarieties.SubspaceGraphAtlasTriple
import LocalDensityMass.Foundations.FlagVarieties.Charts.GraphOverlap

/-! Cartesian triples, cyclic cocycles and glued graph charts of
the same Chevalley carrier. No all-family/flag/projectivity claim. -/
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
attribute [local instance] graphChartCentralQGroup graphChartCentralQAffine graphChartCentralQFT
variable (K : Type u) [Field K] [Algebra κ K]
attribute [local instance] graphChartFieldQGroup graphChartFieldQAffine graphChartFieldQFT
variable [IsAlgClosed K]

variable (W : Submodule K (L.quotientFieldBorelLineIndex D m hm K → K))


variable (c : Module.Basis (Fin (Module.finrank K W) ⊕
  Fin (Module.finrank K (SubspaceGraphChart.complement W))) K
    (L.quotientFieldBorelLineIndex D m hm K → K))

variable (e : Module.Basis (Fin (Module.finrank K W) ⊕
  Fin (Module.finrank K (SubspaceGraphChart.complement W))) K
    (L.quotientFieldBorelLineIndex D m hm K → K))


/-- The diagonal overlap is the entire existing graph chart. -/
def quotientFieldGraphSelfOverlapIso :
    L.quotientFieldGraphOverlapObject D m hm K W
      (L.quotientFieldSubspaceGraphBasis D m hm K W) ≅
      L.quotientFieldSubspaceGraphChart D m hm K W :=
  SubspaceGraphChart.basisSelfOverlapIso (L.quotientFieldSubspaceGraphBasis D m hm K W)

theorem quotientFieldGraphSelfOverlap_sender :
    L.quotientFieldGraphOverlapSender D m hm K W
      (L.quotientFieldSubspaceGraphBasis D m hm K W) =
    L.quotientFieldGraphOverlapInclusion D m hm K W
      (L.quotientFieldSubspaceGraphBasis D m hm K W) :=
  SubspaceGraphChart.basisSelfOverlap_sender _

/-- The same same-source intersection, with no supplied family relation. -/
abbrev quotientFieldGraphIntersection :=
  SubspaceGraphChart.basisIntersectionObject (L.quotientFieldSubspaceGraphBasis D m hm K W) c e

/-- Both whole regular arrows and inverse laws compare the triple domains. -/
def quotientFieldGraphTripleIntersectionIso :
    L.quotientFieldGraphOverlapTriple D m hm K W c e ≅
      L.quotientFieldGraphIntersection D m hm K W c e :=
  SubspaceGraphChart.basisTripleIntersectionIso (L.quotientFieldSubspaceGraphBasis D m hm K W) c e

/-- Exact cartesian square over Spec K, for the old endpoint map. -/
theorem quotientFieldGraphTriple_cartesian :
    IsPullback (CategoryTheory.Limits.pullback.fst
      (L.quotientFieldGraphOverlapSender D m hm K W c)
      (SubspaceGraphChart.overlapInclusion (SubspaceGraphChart.basisMatrix c e)))
      (L.quotientFieldGraphOverlapComposition D m hm K W c e)
      (L.quotientFieldGraphOverlapInclusion D m hm K W c)
      (L.quotientFieldGraphOverlapInclusion D m hm K W e) :=
  SubspaceGraphChart.basisTriple_isPullback _ _ _

/-- The entire underlying Scheme square is cartesian as well. -/
theorem quotientFieldGraphTriple_scheme_cartesian :
    IsPullback (CategoryTheory.Limits.pullback.fst
      (L.quotientFieldGraphOverlapSender D m hm K W c)
      (SubspaceGraphChart.overlapInclusion (SubspaceGraphChart.basisMatrix c e))).left
      (L.quotientFieldGraphOverlapComposition D m hm K W c e).left
      (L.quotientFieldGraphOverlapInclusion D m hm K W c).left
      (L.quotientFieldGraphOverlapInclusion D m hm K W e).left :=
  SubspaceGraphChart.basisTriple_scheme_isPullback _ _ _

/-- Graph-chart gluing in the same representation carrier. -/
abbrev quotientFieldGraphGlued := SubspaceGraphChart.basisGlued
  (k := K) (I := Fin (Module.finrank K W))
  (J := Fin (Module.finrank K (SubspaceGraphChart.complement W)))
  (V := L.quotientFieldBorelLineIndex D m hm K → K)

def quotientFieldGraphGluedChart :
    (L.quotientFieldSubspaceGraphChart D m hm K W).left ⟶
      L.quotientFieldGraphGlued D m hm K W :=
  SubspaceGraphChart.basisGluedChart (L.quotientFieldSubspaceGraphBasis D m hm K W)

theorem quotientFieldGraphGluedChart_open :
    IsOpenImmersion (L.quotientFieldGraphGluedChart D m hm K W) :=
  SubspaceGraphChart.basisGluedChart_open _

/-- The entire pair overlap is the intersection of glued charts. -/
theorem quotientFieldGraphGluedChart_cartesian :
    IsPullback (L.quotientFieldGraphOverlapInclusion D m hm K W c).left
      ((L.quotientFieldGraphOverlapIso D m hm K W c).hom.left ≫
        (L.quotientFieldGraphOverlapReverseInclusion D m hm K W c).left)
      (L.quotientFieldGraphGluedChart D m hm K W) (SubspaceGraphChart.basisGluedChart c) :=
  SubspaceGraphChart.basisGluedChart_isPullback _ _

/-- All basis charts cover this glued scheme. Sheaf-family cover is separate. -/
theorem quotientFieldGraphGluedChart_cover
    (x : L.quotientFieldGraphGlued D m hm K W) :
    ∃ (c : Module.Basis (Fin (Module.finrank K W) ⊕
        Fin (Module.finrank K (SubspaceGraphChart.complement W))) K
          (L.quotientFieldBorelLineIndex D m hm K → K))
      (y : (L.quotientFieldSubspaceGraphChart D m hm K W).left),
        SubspaceGraphChart.basisGluedChart c y = x :=
  SubspaceGraphChart.basisGluedChart_jointly_surjective x

def quotientFieldGraphGluedBase : L.quotientFieldGraphGlued D m hm K W ⟶
    NaiveOrthogonal.Base (A := K) := SubspaceGraphChart.basisGluedBase

theorem quotientFieldGraphGluedChart_base :
    L.quotientFieldGraphGluedChart D m hm K W ≫
      L.quotientFieldGraphGluedBase D m hm K W =
        (L.quotientFieldSubspaceGraphChart D m hm K W).hom :=
  SubspaceGraphChart.basisGluedChart_base _

/-- The cyclic Scheme cocycle retains basis and both other bases. -/
theorem quotientFieldGraphScheme_cocycle :
    SubspaceGraphChart.basisSchemeRotate (L.quotientFieldSubspaceGraphBasis D m hm K W) c e ≫
      SubspaceGraphChart.basisSchemeRotate c e (L.quotientFieldSubspaceGraphBasis D m hm K W) ≫
      SubspaceGraphChart.basisSchemeRotate e (L.quotientFieldSubspaceGraphBasis D m hm K W) c = 𝟙 _ :=
  SubspaceGraphChart.basisSchemeRotate_cocycle _ _ _

/-- The chart retains its arrow into the glued object over Spec K. -/
def quotientFieldGraphGluedChartOver :
    L.quotientFieldSubspaceGraphChart D m hm K W ⟶
      SubspaceGraphChart.basisGluedOver
        (k := K) (I := Fin (Module.finrank K W))
        (J := Fin (Module.finrank K (SubspaceGraphChart.complement W)))
        (V := L.quotientFieldBorelLineIndex D m hm K → K) :=
  SubspaceGraphChart.basisGluedChartOver (L.quotientFieldSubspaceGraphBasis D m hm K W)

/-- Every Scheme's glued chart equality is exactly the entire old scalar-family relation. -/
theorem quotientFieldGraphGluedChart_eq_iff
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (q r : X ⟶ L.quotientFieldSubspaceGraphChart D m hm K W) :
    q ≫ L.quotientFieldGraphGluedChartOver D m hm K W =
      r ≫ SubspaceGraphChart.basisGluedChartOver c ↔
    L.quotientFieldSubspaceGraph D m hm K W X q =
      SubspaceGraphChart.scalarGraph c (NaiveOrthogonal.globalRing X) (SubspaceGraphChart.coordinates r) :=
  SubspaceGraphChart.basisGluedChart_eq_iff X _ c q r

end LocalDensityMass.BasedLattice

