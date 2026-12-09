import LocalDensityMass.Foundations.FlagVarieties.SubspaceGraphIncidenceGlue
import LocalDensityMass.Foundations.FlagVarieties.Charts.GraphIncidence
import LocalDensityMass.Foundations.FlagVarieties.Charts.GraphStabilizer

/-! Whole closed incidence over same varying-rank graph schemes. -/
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

/-- All input bases of same carrier, with two block dimensions. -/
abbrev quotientFieldGlobalIncidenceBasisPair :=
  SubspaceGraphChart.incidenceBasisPair (k := K) (V := (L.quotientFieldBorelLineIndex D m hm K → K))
    (I := Fin (Module.finrank K W)) (J := Fin (Module.finrank K (SubspaceGraphChart.complement W)))
    (I' := Fin (Module.finrank K U)) (J' := Fin (Module.finrank K (SubspaceGraphChart.complement U)))

/-- Same product of TWO existing graph schemes. -/
abbrev quotientFieldGlobalIncidenceAmbient :=
  SubspaceGraphChart.incidenceAmbient (k := K) (V := (L.quotientFieldBorelLineIndex D m hm K → K))
    (I := Fin (Module.finrank K W)) (J := Fin (Module.finrank K (SubspaceGraphChart.complement W)))
    (I' := Fin (Module.finrank K U)) (J' := Fin (Module.finrank K (SubspaceGraphChart.complement U)))

/-- Gluing datum of same whole closed incidence charts. -/
abbrev quotientFieldGlobalIncidenceGlueData :=
  SubspaceGraphChart.incidenceGlueData (k := K) (V := (L.quotientFieldBorelLineIndex D m hm K → K))
    (I := Fin (Module.finrank K W)) (J := Fin (Module.finrank K (SubspaceGraphChart.complement W)))
    (I' := Fin (Module.finrank K U)) (J' := Fin (Module.finrank K (SubspaceGraphChart.complement U)))

/-- Whole glued incidence scheme. -/
abbrev quotientFieldGlobalIncidenceScheme :=
  SubspaceGraphChart.incidenceGlued (k := K) (V := (L.quotientFieldBorelLineIndex D m hm K → K))
    (I := Fin (Module.finrank K W)) (J := Fin (Module.finrank K (SubspaceGraphChart.complement W)))
    (I' := Fin (Module.finrank K U)) (J' := Fin (Module.finrank K (SubspaceGraphChart.complement U)))

/-- Same global incidence retains base-field structure. -/
abbrev quotientFieldGlobalIncidenceOver :=
  SubspaceGraphChart.incidenceGluedOver (k := K) (V := (L.quotientFieldBorelLineIndex D m hm K → K))
    (I := Fin (Module.finrank K W)) (J := Fin (Module.finrank K (SubspaceGraphChart.complement W)))
    (I' := Fin (Module.finrank K U)) (J' := Fin (Module.finrank K (SubspaceGraphChart.complement U)))

/-- Whole closed inclusion into same product of old varying-rank graph schemes. -/
def quotientFieldGlobalIncidenceInclusion : L.quotientFieldGlobalIncidenceOver D m hm K W U ⟶ L.quotientFieldGlobalIncidenceAmbient D m hm K W U :=
  SubspaceGraphChart.incidenceGluedInclusionOver

theorem quotientFieldGlobalIncidenceInclusion_closed :
    IsClosedImmersion (L.quotientFieldGlobalIncidenceInclusion D m hm K W U).left :=
  SubspaceGraphChart.incidenceGluedInclusion_closed

theorem quotientFieldGlobalIncidenceInclusion_mono :
    Mono (L.quotientFieldGlobalIncidenceInclusion D m hm K W U) :=
  SubspaceGraphChart.incidenceGluedInclusionOver_mono

/-- All basis incidence charts of the global scheme. -/
def quotientFieldGlobalIncidenceChart
    (bc : L.quotientFieldGlobalIncidenceBasisPair D m hm K W U) :
    (SubspaceGraphChart.incidenceObject bc.1 bc.2).left ⟶
      L.quotientFieldGlobalIncidenceScheme D m hm K W U :=
  SubspaceGraphChart.incidenceGluedChart bc

theorem quotientFieldGlobalIncidenceChart_open
    (bc : L.quotientFieldGlobalIncidenceBasisPair D m hm K W U) :
    IsOpenImmersion (L.quotientFieldGlobalIncidenceChart D m hm K W U bc) :=
  SubspaceGraphChart.incidenceGluedChart_open bc

/-- Open whole incidence charts cover all points of same global scheme. -/
theorem quotientFieldGlobalIncidenceChart_cover
    (x : L.quotientFieldGlobalIncidenceScheme D m hm K W U) :
    ∃ bc, ∃ y, L.quotientFieldGlobalIncidenceChart D m hm K W U bc y = x :=
  SubspaceGraphChart.incidenceGluedChart_cover x

/-- Every whole global test factors iff all chart pullbacks have whole old lifts. -/
theorem quotientFieldGlobalIncidence_lift_local_iff (T : Scheme.{u})
    (f : T ⟶ (L.quotientFieldGlobalIncidenceAmbient D m hm K W U).left) :
    (∃! z : T ⟶ L.quotientFieldGlobalIncidenceScheme D m hm K W U,
      z ≫ (L.quotientFieldGlobalIncidenceInclusion D m hm K W U).left = f) ↔
      (∀ (Y : Scheme.{u}) (t : Y ⟶ T)
        (bc : L.quotientFieldGlobalIncidenceBasisPair D m hm K W U)
        (p : Y ⟶ (L.quotientFieldGraphIncidenceProduct D m hm K W U).left),
        p ≫ (SubspaceGraphChart.incidenceChartMap bc).left = t ≫ f →
          ∃ z : Y ⟶ (SubspaceGraphChart.incidenceObject bc.1 bc.2).left,
            z ≫ (SubspaceGraphChart.incidenceInclusion bc.1 bc.2).left = p) :=
  SubspaceGraphChart.incidenceGlued_lift_local_iff T f

/-- Whole incidence chart maps regularly to same global incidence. -/
def quotientFieldGlobalIncidenceOwnChart :
    L.quotientFieldGraphIncidenceObject D m hm K W U ⟶ L.quotientFieldGlobalIncidenceOver D m hm K W U :=
  SubspaceGraphChart.incidenceGluedChartOver
    (L.quotientFieldSubspaceGraphBasis D m hm K W,L.quotientFieldSubspaceGraphBasis D m hm K U)

/-- Same pair of graph charts into global ambient product. -/
def quotientFieldGlobalIncidenceOwnAmbient :
    L.quotientFieldGraphIncidenceProduct D m hm K W U ⟶ L.quotientFieldGlobalIncidenceAmbient D m hm K W U :=
  SubspaceGraphChart.incidenceChartMap
    (L.quotientFieldSubspaceGraphBasis D m hm K W,L.quotientFieldSubspaceGraphBasis D m hm K U)

theorem quotientFieldGlobalIncidenceOwnChart_triangle :
    L.quotientFieldGlobalIncidenceOwnChart D m hm K W U ≫ L.quotientFieldGlobalIncidenceInclusion D m hm K W U =
      L.quotientFieldGraphIncidenceInclusion D m hm K W U ≫ L.quotientFieldGlobalIncidenceOwnAmbient D m hm K W U :=
  SubspaceGraphChart.incidenceGluedChartOver_triangle _

/-- Whole Scheme cartesian square. No uniform pivot or pointwise surrogate. -/
theorem quotientFieldGlobalIncidenceOwnChart_square :
    IsPullback (L.quotientFieldGlobalIncidenceOwnChart D m hm K W U).left
      (L.quotientFieldGraphIncidenceInclusion D m hm K W U).left
      (L.quotientFieldGlobalIncidenceInclusion D m hm K W U).left (L.quotientFieldGlobalIncidenceOwnAmbient D m hm K W U).left :=
  SubspaceGraphChart.incidenceGluedChart_square _

/-- Every Scheme OWN-chart test has UNIQUE whole global lift iff entire scalar inclusion. -/
theorem quotientFieldGlobalIncidence_lift_iff
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (p : X ⟶ L.quotientFieldGraphIncidenceProduct D m hm K W U) :
    (∃! q : X ⟶ L.quotientFieldGlobalIncidenceOver D m hm K W U,
      q ≫ L.quotientFieldGlobalIncidenceInclusion D m hm K W U = p ≫ L.quotientFieldGlobalIncidenceOwnAmbient D m hm K W U) ↔
    L.quotientFieldSubspaceGraph D m hm K W X (p ≫ fst _ _) ≤
      L.quotientFieldSubspaceGraph D m hm K U X (p ≫ snd _ _) :=
  SubspaceGraphChart.incidenceGlued_lift_iff _ X p

/-- Every Scheme zero pair of W≤U has a UNIQUE whole global incidence lift. -/
theorem quotientFieldGlobalIncidence_zero (hWU : W ≤ U)
    (X : Over (NaiveOrthogonal.Base (A := K))) :
    ∃! q : X ⟶ L.quotientFieldGlobalIncidenceOver D m hm K W U,
      q ≫ L.quotientFieldGlobalIncidenceInclusion D m hm K W U =
        lift (L.quotientFieldGraphBasepoint D m hm K W X)
          (L.quotientFieldGraphBasepoint D m hm K U X) := by
  obtain ⟨q,hq,_⟩ := L.quotientFieldGraphIncidence_zero D m hm K W U hWU X
  letI := L.quotientFieldGlobalIncidenceInclusion_mono D m hm K W U
  have hz : (q ≫ L.quotientFieldGlobalIncidenceOwnChart D m hm K W U) ≫ L.quotientFieldGlobalIncidenceInclusion D m hm K W U =
      lift (L.quotientFieldGraphBasepoint D m hm K W X)
        (L.quotientFieldGraphBasepoint D m hm K U X) := by
    rw [Category.assoc,L.quotientFieldGlobalIncidenceOwnChart_triangle,← Category.assoc,hq]
    simp only [quotientFieldGlobalIncidenceOwnAmbient,SubspaceGraphChart.incidenceChartMap,
      quotientFieldGraphBasepoint]
    apply CartesianMonoidalCategory.hom_ext <;>
      simp only [Category.assoc,tensorHom_fst,tensorHom_snd,lift_fst,lift_snd]
    · rw [← Category.assoc,lift_fst]
    · rw [← Category.assoc,lift_snd]
  exact ⟨q ≫ L.quotientFieldGlobalIncidenceOwnChart D m hm K W U,hz,fun t ht =>
    (cancel_mono (L.quotientFieldGlobalIncidenceInclusion D m hm K W U)).mp (ht.trans hz.symm)⟩

end LocalDensityMass.BasedLattice
