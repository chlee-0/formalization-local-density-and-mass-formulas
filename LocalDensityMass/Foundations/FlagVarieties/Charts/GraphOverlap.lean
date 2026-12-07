import LocalDensityMass.Foundations.FlagVarieties.SubspaceGraphOverlap
import LocalDensityMass.Foundations.FlagVarieties.Charts.FlagGraphChart

/-! Basis overlaps of the subspace chart, and exact
transport of both old operator preservation equations. No glued flag scheme. -/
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

/-- Whole overlap from the internally supplied chart basis. -/
abbrev quotientFieldGraphOverlapObject :=
  SubspaceGraphChart.overlapObject (SubspaceGraphChart.basisMatrix
    (L.quotientFieldSubspaceGraphBasis D m hm K W) c)

abbrev quotientFieldGraphOverlapReverseObject :=
  SubspaceGraphChart.overlapObject (SubspaceGraphChart.basisMatrix c
    (L.quotientFieldSubspaceGraphBasis D m hm K W))

def quotientFieldGraphOverlapInclusion :
    L.quotientFieldGraphOverlapObject D m hm K W c ⟶
      L.quotientFieldSubspaceGraphChart D m hm K W :=
  SubspaceGraphChart.overlapInclusion _

def quotientFieldGraphOverlapReverseInclusion :
    L.quotientFieldGraphOverlapReverseObject D m hm K W c ⟶
      L.quotientFieldSubspaceGraphChart D m hm K W :=
  SubspaceGraphChart.overlapInclusion _

/-- Both entire domains, both regular inverses, with no supplied inverse matrix. -/
def quotientFieldGraphOverlapIso :
    L.quotientFieldGraphOverlapObject D m hm K W c ≅
      L.quotientFieldGraphOverlapReverseObject D m hm K W c :=
  SubspaceGraphChart.basisOverlapIso (L.quotientFieldSubspaceGraphBasis D m hm K W) c

theorem quotientFieldGraphOverlapInclusion_open :
    IsOpenImmersion (L.quotientFieldGraphOverlapInclusion D m hm K W c).left :=
  SubspaceGraphChart.overlapInclusion_open _

theorem quotientFieldGraphOverlapReverseInclusion_open :
    IsOpenImmersion (L.quotientFieldGraphOverlapReverseInclusion D m hm K W c).left :=
  SubspaceGraphChart.overlapInclusion_open _

/-- Every Scheme identifies the entire same scalar graph on both charts. -/
theorem quotientFieldGraphOverlap_family
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (z : X ⟶ L.quotientFieldGraphOverlapObject D m hm K W c) :
    L.quotientFieldSubspaceGraph D m hm K W X
      (z ≫ L.quotientFieldGraphOverlapInclusion D m hm K W c) =
    SubspaceGraphChart.scalarGraph c (NaiveOrthogonal.globalRing X)
      (SubspaceGraphChart.coordinates (z ≫ (L.quotientFieldGraphOverlapIso D m hm K W c).hom ≫
        L.quotientFieldGraphOverlapReverseInclusion D m hm K W c)) := by
  dsimp only [quotientFieldSubspaceGraph,quotientFieldGraphOverlapInclusion,
    quotientFieldGraphOverlapIso,quotientFieldGraphOverlapReverseInclusion]
  simpa only [SubspaceGraphChart.basisOverlapIso,SubspaceGraphChart.overlapIso] using
    SubspaceGraphChart.basisOverlap_family (L.quotientFieldSubspaceGraphBasis D m hm K W) c X z

/-- Both old operators have the same whole preservation condition on the overlap. -/
theorem quotientFieldGraphOverlap_preserves_iff
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (z : X ⟶ L.quotientFieldGraphOverlapObject D m hm K W c)
    (p : X ⟶ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)) (d : Bool) :
    (∀ v ∈ L.quotientFieldSubspaceGraph D m hm K W X
      (z ≫ L.quotientFieldGraphOverlapInclusion D m hm K W c),
      L.quotientFieldFlagOperator D m hm K X p d v ∈
        L.quotientFieldSubspaceGraph D m hm K W X
          (z ≫ L.quotientFieldGraphOverlapInclusion D m hm K W c)) ↔
    (∀ v ∈ SubspaceGraphChart.scalarGraph c (NaiveOrthogonal.globalRing X)
      (SubspaceGraphChart.coordinates (z ≫ (L.quotientFieldGraphOverlapIso D m hm K W c).hom ≫
        L.quotientFieldGraphOverlapReverseInclusion D m hm K W c)),
      L.quotientFieldFlagOperator D m hm K X p d v ∈
        SubspaceGraphChart.scalarGraph c (NaiveOrthogonal.globalRing X)
          (SubspaceGraphChart.coordinates (z ≫ (L.quotientFieldGraphOverlapIso D m hm K W c).hom ≫
            L.quotientFieldGraphOverlapReverseInclusion D m hm K W c))) := by
  rw [L.quotientFieldGraphOverlap_family D m hm K W c X z]

/-- The reverse arrow retains the entire same family as well. -/
theorem quotientFieldGraphOverlap_reverse_family
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (z : X ⟶ L.quotientFieldGraphOverlapReverseObject D m hm K W c) :
    SubspaceGraphChart.scalarGraph c (NaiveOrthogonal.globalRing X)
      (SubspaceGraphChart.coordinates (z ≫ L.quotientFieldGraphOverlapReverseInclusion D m hm K W c)) =
    L.quotientFieldSubspaceGraph D m hm K W X
      (z ≫ (L.quotientFieldGraphOverlapIso D m hm K W c).inv ≫
        L.quotientFieldGraphOverlapInclusion D m hm K W c) := by
  dsimp only [quotientFieldSubspaceGraph,quotientFieldGraphOverlapInclusion,
    quotientFieldGraphOverlapIso,quotientFieldGraphOverlapReverseInclusion]
  simpa only [SubspaceGraphChart.basisOverlapIso,SubspaceGraphChart.overlapIso] using
    SubspaceGraphChart.basisOverlap_family c (L.quotientFieldSubspaceGraphBasis D m hm K W) X z

/-- The sender to the other chart, with its exact old coefficient map. -/
def quotientFieldGraphOverlapSender :
    L.quotientFieldGraphOverlapObject D m hm K W c ⟶
      L.quotientFieldSubspaceGraphChart D m hm K W :=
  SubspaceGraphChart.overlapSender _

/-- Exact every-Scheme relation: whole families agree iff the UNIQUE overlap lift exists. -/
theorem quotientFieldGraphOverlap_lift_iff
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (q r : X ⟶ L.quotientFieldSubspaceGraphChart D m hm K W) :
    (∃! z : X ⟶ L.quotientFieldGraphOverlapObject D m hm K W c,
      z ≫ L.quotientFieldGraphOverlapInclusion D m hm K W c = q ∧
        z ≫ L.quotientFieldGraphOverlapSender D m hm K W c = r) ↔
    L.quotientFieldSubspaceGraph D m hm K W X q =
      SubspaceGraphChart.scalarGraph c (NaiveOrthogonal.globalRing X) (SubspaceGraphChart.coordinates r) :=
  SubspaceGraphChart.overlap_family_lift_iff (L.quotientFieldSubspaceGraphBasis D m hm K W) c X q r

/-- Both old operators' finite preservation coefficients agree across the overlap. -/
theorem quotientFieldGraphOverlap_coefficients_iff
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (z : X ⟶ L.quotientFieldGraphOverlapObject D m hm K W c)
    (p : X ⟶ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)) (d : Bool) :
    (∀ i j, SubspaceGraphChart.scalarQuotient
      (L.quotientFieldSubspaceGraphBasis D m hm K W) (NaiveOrthogonal.globalRing X)
      (SubspaceGraphChart.coordinates (z ≫ L.quotientFieldGraphOverlapInclusion D m hm K W c))
      (L.quotientFieldFlagOperator D m hm K X p d
        (SubspaceGraphChart.scalarEmbedding (L.quotientFieldSubspaceGraphBasis D m hm K W)
          (NaiveOrthogonal.globalRing X)
          (SubspaceGraphChart.coordinates (z ≫ L.quotientFieldGraphOverlapInclusion D m hm K W c))
          (Pi.single i 1))) j = 0) ↔
    (∀ i j, SubspaceGraphChart.scalarQuotient c (NaiveOrthogonal.globalRing X)
      (SubspaceGraphChart.coordinates (z ≫ (L.quotientFieldGraphOverlapIso D m hm K W c).hom ≫
        L.quotientFieldGraphOverlapReverseInclusion D m hm K W c))
      (L.quotientFieldFlagOperator D m hm K X p d
        (SubspaceGraphChart.scalarEmbedding c (NaiveOrthogonal.globalRing X)
          (SubspaceGraphChart.coordinates (z ≫ (L.quotientFieldGraphOverlapIso D m hm K W c).hom ≫
            L.quotientFieldGraphOverlapReverseInclusion D m hm K W c)) (Pi.single i 1))) j = 0) := by
  rw [← SubspaceGraphChart.preserves_iff,← SubspaceGraphChart.preserves_iff]
  exact L.quotientFieldGraphOverlap_preserves_iff D m hm K W c X z p d

variable (e : Module.Basis (Fin (Module.finrank K W) ⊕
  Fin (Module.finrank K (SubspaceGraphChart.complement W))) K
    (L.quotientFieldBorelLineIndex D m hm K → K))

/-- The triple for basis, c and e, not a point-space replacement. -/
abbrev quotientFieldGraphOverlapTriple :=
  SubspaceGraphChart.basisTripleObject (L.quotientFieldSubspaceGraphBasis D m hm K W) c e

/-- Whole regular endpoint map on the same triple domain. -/
def quotientFieldGraphOverlapComposition :
    L.quotientFieldGraphOverlapTriple D m hm K W c e ⟶
      L.quotientFieldGraphOverlapObject D m hm K W e :=
  SubspaceGraphChart.basisTripleComposition (L.quotientFieldSubspaceGraphBasis D m hm K W) c e

/-- Both exact triple projection equations are retained. -/
theorem quotientFieldGraphOverlapComposition_triangles :
    L.quotientFieldGraphOverlapComposition D m hm K W c e ≫
      L.quotientFieldGraphOverlapInclusion D m hm K W e =
        CategoryTheory.Limits.pullback.fst _ _ ≫ L.quotientFieldGraphOverlapInclusion D m hm K W c ∧
    L.quotientFieldGraphOverlapComposition D m hm K W c e ≫
      L.quotientFieldGraphOverlapSender D m hm K W e =
        CategoryTheory.Limits.pullback.snd _ _ ≫ SubspaceGraphChart.overlapSender (SubspaceGraphChart.basisMatrix c e) :=
  ⟨SubspaceGraphChart.basisTripleComposition_source _ _ _,SubspaceGraphChart.basisTripleComposition_target _ _ _⟩

end LocalDensityMass.BasedLattice
