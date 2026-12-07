import LocalDensityMass.Foundations.FlagVarieties.SubspaceGraphIncidence
import LocalDensityMass.Foundations.FlagVarieties.Charts.GraphStabilizer

/-! Different-rank closed graph-chart incidence in same Chevalley carrier. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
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

variable (W U : Submodule K (L.quotientFieldBorelLineIndex D m hm K → K))

/-- Product of the two same charts, with their block dimensions. -/
abbrev quotientFieldGraphIncidenceProduct :=
  SubspaceGraphChart.incidenceProduct (k := K)
    (I := Fin (Module.finrank K W)) (J := Fin (Module.finrank K (SubspaceGraphChart.complement W)))
    (I' := Fin (Module.finrank K U)) (J' := Fin (Module.finrank K (SubspaceGraphChart.complement U)))

/-- Same pair of bases gives whole finite incidence ideal. -/
def quotientFieldGraphIncidenceIdeal :=
  SubspaceGraphChart.incidenceIdeal (L.quotientFieldSubspaceGraphBasis D m hm K W)
    (L.quotientFieldSubspaceGraphBasis D m hm K U)

/-- Entire closed incidence scheme in same chart product. -/
abbrev quotientFieldGraphIncidenceObject :=
  SubspaceGraphChart.incidenceObject (L.quotientFieldSubspaceGraphBasis D m hm K W)
    (L.quotientFieldSubspaceGraphBasis D m hm K U)

def quotientFieldGraphIncidenceInclusion :
    L.quotientFieldGraphIncidenceObject D m hm K W U ⟶
      L.quotientFieldGraphIncidenceProduct D m hm K W U :=
  SubspaceGraphChart.incidenceInclusion (L.quotientFieldSubspaceGraphBasis D m hm K W)
    (L.quotientFieldSubspaceGraphBasis D m hm K U)

theorem quotientFieldGraphIncidenceInclusion_closed :
    IsClosedImmersion (L.quotientFieldGraphIncidenceInclusion D m hm K W U).left :=
  SubspaceGraphChart.incidenceInclusion_closed _ _

/-- Every Scheme UNIQUE whole incidence lift iff entire same graph-family inclusion. -/
theorem quotientFieldGraphIncidence_lift_iff
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (p : X ⟶ L.quotientFieldGraphIncidenceProduct D m hm K W U) :
    (∃! q : X ⟶ L.quotientFieldGraphIncidenceObject D m hm K W U,
      q ≫ L.quotientFieldGraphIncidenceInclusion D m hm K W U = p) ↔
    L.quotientFieldSubspaceGraph D m hm K W X (p ≫ fst _ _) ≤
      L.quotientFieldSubspaceGraph D m hm K U X (p ≫ snd _ _) :=
  SubspaceGraphChart.incidence_lift_iff _ _ X p

/-- Subspace inclusion gives a whole zero-pair incidence lift on every Scheme. -/
theorem quotientFieldGraphIncidence_zero
    (hWU : W ≤ U) (X : Over (NaiveOrthogonal.Base (A := K))) :
    ∃! q : X ⟶ L.quotientFieldGraphIncidenceObject D m hm K W U,
      q ≫ L.quotientFieldGraphIncidenceInclusion D m hm K W U =
        lift (SubspaceGraphChart.point X 0) (SubspaceGraphChart.point X 0) := by
  apply (L.quotientFieldGraphIncidence_lift_iff D m hm K W U X _).mpr
  simp only [lift_fst,lift_snd]
  rw [L.quotientFieldSubspaceGraph_zero,L.quotientFieldSubspaceGraph_zero]
  exact SubspaceGraphChart.scalarInclusion_mono W U hWU _

/-- Whole incidence persists on every scheme pullback test. -/
theorem quotientFieldGraphIncidence_precompose
    {X Y : Over (NaiveOrthogonal.Base (A := K))} (f : Y ⟶ X)
    (p : X ⟶ L.quotientFieldSubspaceGraphChart D m hm K W)
    (q : X ⟶ L.quotientFieldSubspaceGraphChart D m hm K U)
    (h : L.quotientFieldSubspaceGraph D m hm K W X p ≤
      L.quotientFieldSubspaceGraph D m hm K U X q) :
    L.quotientFieldSubspaceGraph D m hm K W Y (f ≫ p) ≤
      L.quotientFieldSubspaceGraph D m hm K U Y (f ≫ q) :=
  SubspaceGraphChart.incidence_precompose _ _ f p q h

/-- Both operators preserve AND reflect entire incidence in same scalar carrier. -/
theorem quotientFieldGraphIncidence_operator_iff
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (g : X ⟶ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)) (d : Bool)
    (P Q : Submodule (NaiveOrthogonal.globalRing X) (NaiveOrthogonal.globalRing X ⊗[K]
      (L.quotientFieldBorelLineIndex D m hm K → K))) :
    P.map (L.quotientFieldFlagOperator D m hm K X g d) ≤
      Q.map (L.quotientFieldFlagOperator D m hm K X g d) ↔ P ≤ Q := by
  apply SubspaceGraphChart.graph_image_le_iff
  intro x y h
  have hi := L.quotientFieldFlagOperator_inverse D m hm K X g d
  have he := congrArg (L.quotientFieldFlagOperator D m hm K X g (!d)) h
  have hx := congrArg (fun f => f x) hi
  have hy := congrArg (fun f => f y) hi
  exact hx.symm.trans (he.trans hy)

/-- Whole receiving families on pivot pieces have EXACTLY the old incidence,
for both operators and possibly different ranks/receiving bases. -/
theorem quotientFieldGraphInputPivot_incidence_iff
    (b : L.quotientFieldGraphInputBasis D m hm K W)
    (c : L.quotientFieldGraphInputBasis D m hm K U) (d : Bool)
    (σ : L.quotientFieldGraphCoordinatePerm D m hm K W)
    (τ : L.quotientFieldGraphCoordinatePerm D m hm K U)
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (p : X ⟶ L.quotientFieldGraphInputPivotObject D m hm K W b d σ)
    (q : X ⟶ L.quotientFieldGraphInputPivotObject D m hm K U c d τ)
    (hg : p ≫ L.quotientFieldGraphInputPivotInclusion D m hm K W b d σ ≫ fst _ _ =
      q ≫ L.quotientFieldGraphInputPivotInclusion D m hm K U c d τ ≫ fst _ _) :
    SubspaceGraphChart.scalarGraph (L.quotientFieldGraphCoordinateBasis D m hm K W σ)
      (NaiveOrthogonal.globalRing X) (SubspaceGraphChart.coordinates
        (p ≫ L.quotientFieldGraphInputPivotSender D m hm K W b d σ)) ≤
    SubspaceGraphChart.scalarGraph (L.quotientFieldGraphCoordinateBasis D m hm K U τ)
      (NaiveOrthogonal.globalRing X) (SubspaceGraphChart.coordinates
        (q ≫ L.quotientFieldGraphInputPivotSender D m hm K U c d τ)) ↔
    SubspaceGraphChart.scalarGraph b (NaiveOrthogonal.globalRing X) (SubspaceGraphChart.coordinates
      (p ≫ L.quotientFieldGraphInputPivotInclusion D m hm K W b d σ ≫ snd _ _)) ≤
    SubspaceGraphChart.scalarGraph c (NaiveOrthogonal.globalRing X) (SubspaceGraphChart.coordinates
      (q ≫ L.quotientFieldGraphInputPivotInclusion D m hm K U c d τ ≫ snd _ _)) := by
  rw [← L.quotientFieldGraphInputPivotSender_image D m hm K W b d σ X p,
    ← L.quotientFieldGraphInputPivotSender_image D m hm K U c d τ X q,hg]
  exact L.quotientFieldGraphIncidence_operator_iff D m hm K X _ d _ _

/-- Regular inverse comparison of whole chart-incidence restrictions,
when both old glued family maps agree. -/
def quotientFieldGraphIncidenceRestrictionIso
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (b : L.quotientFieldGraphInputBasis D m hm K W)
    (c : L.quotientFieldGraphInputBasis D m hm K U)
    (p q : X ⟶ L.quotientFieldGraphIncidenceProduct D m hm K W U)
    (hb : (p ≫ fst _ _) ≫ SubspaceGraphChart.basisGluedChartOver
      (L.quotientFieldSubspaceGraphBasis D m hm K W) =
      (q ≫ fst _ _) ≫ SubspaceGraphChart.basisGluedChartOver b)
    (hc : (p ≫ snd _ _) ≫ SubspaceGraphChart.basisGluedChartOver
      (L.quotientFieldSubspaceGraphBasis D m hm K U) =
      (q ≫ snd _ _) ≫ SubspaceGraphChart.basisGluedChartOver c) :
    pullback (L.quotientFieldGraphIncidenceInclusion D m hm K W U) p ≅
      SubspaceGraphChart.incidenceRestriction b c X q :=
  SubspaceGraphChart.incidenceRestrictionIso _ _ X b c p q hb hc

theorem quotientFieldGraphIncidenceRestrictionIso_projections
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (b : L.quotientFieldGraphInputBasis D m hm K W)
    (c : L.quotientFieldGraphInputBasis D m hm K U)
    (p q : X ⟶ L.quotientFieldGraphIncidenceProduct D m hm K W U)
    (hb : (p ≫ fst _ _) ≫ SubspaceGraphChart.basisGluedChartOver
      (L.quotientFieldSubspaceGraphBasis D m hm K W) =
      (q ≫ fst _ _) ≫ SubspaceGraphChart.basisGluedChartOver b)
    (hc : (p ≫ snd _ _) ≫ SubspaceGraphChart.basisGluedChartOver
      (L.quotientFieldSubspaceGraphBasis D m hm K U) =
      (q ≫ snd _ _) ≫ SubspaceGraphChart.basisGluedChartOver c) :
    (L.quotientFieldGraphIncidenceRestrictionIso D m hm K W U X b c p q hb hc).hom ≫
      pullback.snd _ _ = pullback.snd _ _ ∧
    (L.quotientFieldGraphIncidenceRestrictionIso D m hm K W U X b c p q hb hc).inv ≫
      pullback.snd _ _ = pullback.snd _ _ :=
  SubspaceGraphChart.incidenceRestrictionIso_projections _ _ X b c p q hb hc

/-- Closed incidence lifts are equivalent before and after both old pivot senders. -/
theorem quotientFieldGraphInputPivot_incidence_lift_iff
    (b : L.quotientFieldGraphInputBasis D m hm K W)
    (c : L.quotientFieldGraphInputBasis D m hm K U) (d : Bool)
    (σ : L.quotientFieldGraphCoordinatePerm D m hm K W)
    (τ : L.quotientFieldGraphCoordinatePerm D m hm K U)
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (p : X ⟶ L.quotientFieldGraphInputPivotObject D m hm K W b d σ)
    (q : X ⟶ L.quotientFieldGraphInputPivotObject D m hm K U c d τ)
    (hg : p ≫ L.quotientFieldGraphInputPivotInclusion D m hm K W b d σ ≫ fst _ _ =
      q ≫ L.quotientFieldGraphInputPivotInclusion D m hm K U c d τ ≫ fst _ _) :
    (∃! z : X ⟶ SubspaceGraphChart.incidenceObject
      (L.quotientFieldGraphCoordinateBasis D m hm K W σ)
      (L.quotientFieldGraphCoordinateBasis D m hm K U τ),
      z ≫ SubspaceGraphChart.incidenceInclusion _ _ = lift
        (p ≫ L.quotientFieldGraphInputPivotSender D m hm K W b d σ)
        (q ≫ L.quotientFieldGraphInputPivotSender D m hm K U c d τ)) ↔
    (∃! z : X ⟶ SubspaceGraphChart.incidenceObject b c,
      z ≫ SubspaceGraphChart.incidenceInclusion b c = lift
        (p ≫ L.quotientFieldGraphInputPivotInclusion D m hm K W b d σ ≫ snd _ _)
        (q ≫ L.quotientFieldGraphInputPivotInclusion D m hm K U c d τ ≫ snd _ _)) := by
  rw [SubspaceGraphChart.incidence_lift_iff,SubspaceGraphChart.incidence_lift_iff]
  simp only [lift_fst,lift_snd]
  exact L.quotientFieldGraphInputPivot_incidence_iff D m hm K W U b c d σ τ X p q hg

end LocalDensityMass.BasedLattice
