import LocalDensityMass.Foundations.GroupSchemes.MonoAtlasGlue
import LocalDensityMass.Lattice.SubspaceGraphInputBasis

/-! Gluing of whole incidence charts over same existing varying-rank graph schemes. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module MonoidalCategory CartesianMonoidalCategory
universe u
namespace LocalDensityMass.SubspaceGraphChart
attribute [local instance] Over.cartesianMonoidalCategory basisGluedChartOver_open incidenceInclusion_closed incidenceInclusion_mono
variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]
  {I J I' J' : Type} [Fintype I] [Fintype J] [Fintype I'] [Fintype J']
  [DecidableEq I] [DecidableEq J] [DecidableEq I'] [DecidableEq J']

abbrev incidenceBasisPair := Basis (I ⊕ J) k V × Basis (I' ⊕ J') k V

/-- Same product of the TWO already glued graph schemes. -/
abbrev incidenceAmbient :=
  basisGluedOver (k := k) (I := I) (J := J) (V := V) ⊗
    basisGluedOver (k := k) (I := I') (J := J') (V := V)

def incidenceChartMap (bc : incidenceBasisPair (k := k) (I := I) (J := J) (I' := I') (J' := J') (V := V)) :
    incidenceProduct (k := k) (I := I) (J := J) (I' := I') (J' := J') ⟶
      incidenceAmbient (k := k) (I := I) (J := J) (I' := I') (J' := J') (V := V) :=
  basisGluedChartOver bc.1 ⊗ₘ basisGluedChartOver bc.2

theorem incidenceChartMap_open (bc : incidenceBasisPair (k := k) (I := I) (J := J) (I' := I') (J' := J') (V := V)) :
    IsOpenImmersion (incidenceChartMap bc).left := by
  rw [incidenceChartMap,Over.tensorHom_left]
  exact MorphismProperty.pullbackMap (P := @IsOpenImmersion)
    (basisGluedChartOver_open bc.1) (basisGluedChartOver_open bc.2)
    (basisGluedChartOver bc.1).w.symm (basisGluedChartOver bc.2).w.symm
attribute [local instance] incidenceChartMap_open

/-- A Scheme lift through the same whole Over Mono is exactly the whole unique Over lift. -/
theorem incidence_scheme_lift_iff {B : Scheme.{u}} {X P Z : Over B} (j : Z ⟶ P) [Mono j] (p : X ⟶ P) :
    (∃ q : X.left ⟶ Z.left, q ≫ j.left = p.left) ↔ (∃! q : X ⟶ Z, q ≫ j = p) := by
  constructor
  · rintro ⟨q,hq⟩
    let t : X ⟶ Z := Over.homMk q (by rw [← j.w,← Category.assoc,hq,p.w])
    have ht : t ≫ j = p := Over.OverMorphism.ext hq
    exact ⟨t,ht,fun z hz => (cancel_mono j).mp (hz.trans ht.symm)⟩
  · rintro ⟨q,hq,_⟩
    exact ⟨q.left,congrArg (fun f => f.left) hq⟩

/-- All-Scheme compatibility over same product, with no global chart lift assumed. -/
theorem incidenceChart_compat (T : Scheme.{u})
    (bc de : incidenceBasisPair (k := k) (I := I) (J := J) (I' := I') (J' := J') (V := V))
    (p q : T ⟶ (incidenceProduct (k := k) (I := I) (J := J) (I' := I') (J' := J')).left)
    (h : p ≫ (incidenceChartMap bc).left = q ≫ (incidenceChartMap de).left) :
    (∃ z : T ⟶ (incidenceObject bc.1 bc.2).left, z ≫ (incidenceInclusion bc.1 bc.2).left = p) ↔
      (∃ z : T ⟶ (incidenceObject de.1 de.2).left, z ≫ (incidenceInclusion de.1 de.2).left = q) := by
  let X := Over.mk (p ≫ (incidenceProduct (k := k) (I := I) (J := J) (I' := I') (J' := J')).hom)
  let p' : X ⟶ incidenceProduct (k := k) (I := I) (J := J) (I' := I') (J' := J') := Over.homMk p rfl
  have hw : q ≫ (incidenceProduct (k := k) (I := I) (J := J) (I' := I') (J' := J')).hom = X.hom := by
    rw [← (incidenceChartMap de).w,← Category.assoc,← h,Category.assoc,(incidenceChartMap bc).w]
    rfl
  let q' : X ⟶ incidenceProduct (k := k) (I := I) (J := J) (I' := I') (J' := J') := Over.homMk q hw
  have he : p' ≫ incidenceChartMap bc = q' ≫ incidenceChartMap de := Over.OverMorphism.ext h
  have hb : (p' ≫ fst _ _) ≫ basisGluedChartOver bc.1 = (q' ≫ fst _ _) ≫ basisGluedChartOver de.1 := by
    simpa only [incidenceChartMap,Category.assoc,tensorHom_fst] using congrArg (fun z => z ≫ fst _ _) he
  have hc : (p' ≫ snd _ _) ≫ basisGluedChartOver bc.2 = (q' ≫ snd _ _) ≫ basisGluedChartOver de.2 := by
    simpa only [incidenceChartMap,Category.assoc,tensorHom_snd] using congrArg (fun z => z ≫ snd _ _) he
  letI := incidenceInclusion_mono bc.1 bc.2
  letI := incidenceInclusion_mono de.1 de.2
  exact (incidence_scheme_lift_iff (incidenceInclusion bc.1 bc.2) p').trans
    ((incidence_glued_compatible bc.1 bc.2 X de.1 de.2 p' q' hb hc).trans
      (incidence_scheme_lift_iff (incidenceInclusion de.1 de.2) q').symm)

/-- Scheme.GlueData for the whole incidence charts. -/
def incidenceGlueData : Scheme.GlueData.{u} :=
  ClosedAtlasGlue.glueData
    (fun _ : incidenceBasisPair (k := k) (I := I) (J := J) (I' := I') (J' := J') (V := V) => (incidenceProduct (k := k) (I := I) (J := J) (I' := I') (J' := J')).left)
    (fun bc => (incidenceObject bc.1 bc.2).left)
    (fun bc => (incidenceChartMap bc).left) (fun bc => (incidenceInclusion bc.1 bc.2).left)
    incidenceChart_compat

/-- The global incidence scheme obtained from the OLD whole closed chart pieces. -/
def incidenceGlued : Scheme := (incidenceGlueData (k := k) (I := I) (J := J) (I' := I') (J' := J') (V := V)).glued

def incidenceGluedChart (bc : incidenceBasisPair (k := k) (I := I) (J := J) (I' := I') (J' := J') (V := V)) :
    (incidenceObject bc.1 bc.2).left ⟶ incidenceGlued (k := k) (I := I) (J := J) (I' := I') (J' := J') (V := V) :=
  (incidenceGlueData (k := k) (I := I) (J := J) (I' := I') (J' := J') (V := V)).ι bc

theorem incidenceGluedChart_open (bc : incidenceBasisPair (k := k) (I := I) (J := J) (I' := I') (J' := J') (V := V)) :
    IsOpenImmersion (incidenceGluedChart bc) := Scheme.GlueData.ι_isOpenImmersion _ _

/-- Open cover of the whole glued incidence scheme. -/
theorem incidenceGluedChart_cover (x : incidenceGlued (k := k) (I := I) (J := J) (I' := I') (J' := J') (V := V)) :
    ∃ bc, ∃ y, incidenceGluedChart bc y = x := Scheme.GlueData.ι_jointly_surjective _ x

/-- The whole regular incidence morphism into same product of OLD graph schemes. -/
def incidenceGluedInclusion : incidenceGlued (k := k) (I := I) (J := J) (I' := I') (J' := J') (V := V) ⟶
    (incidenceAmbient (k := k) (I := I) (J := J) (I' := I') (J' := J') (V := V)).left :=
  ClosedAtlasGlue.toAmbient _ _ _ _ incidenceChart_compat

theorem incidenceGluedChart_triangle (bc : incidenceBasisPair (k := k) (I := I) (J := J) (I' := I') (J' := J') (V := V)) :
    incidenceGluedChart bc ≫ incidenceGluedInclusion =
      (incidenceInclusion bc.1 bc.2).left ≫ (incidenceChartMap bc).left :=
  ClosedAtlasGlue.chart_toAmbient _ _ _ _ incidenceChart_compat bc

/-- Same base-field structure is retained on the glued incidence scheme. -/
def incidenceGluedOver : Over (NaiveOrthogonal.Base (A := k)) := Over.mk
  (incidenceGluedInclusion (k := k) (I := I) (J := J) (I' := I') (J' := J') (V := V) ≫
    (incidenceAmbient (k := k) (I := I) (J := J) (I' := I') (J' := J') (V := V)).hom)

def incidenceGluedInclusionOver : incidenceGluedOver (k := k) (I := I) (J := J) (I' := I') (J' := J') (V := V) ⟶
    incidenceAmbient (k := k) (I := I) (J := J) (I' := I') (J' := J') (V := V) :=
  Over.homMk incidenceGluedInclusion rfl

/-- The whole global incidence map is a Mono into same product, not a pointwise relation. -/
theorem incidenceGluedInclusion_mono : Mono (incidenceGluedInclusion (k := k) (I := I) (J := J) (I' := I') (J' := J') (V := V)) :=
  ClosedAtlasGlue.toAmbient_mono _ _ _ _ incidenceChart_compat

/-- Every OLD whole closed incidence chart is a global incidence preimage square. -/
theorem incidenceGluedChart_square (bc : incidenceBasisPair (k := k) (I := I) (J := J) (I' := I') (J' := J') (V := V)) :
    IsPullback (incidenceGluedChart bc) (incidenceInclusion bc.1 bc.2).left
      incidenceGluedInclusion (incidenceChartMap bc).left :=
  ClosedAtlasGlue.chart_square _ _ _ _ incidenceChart_compat bc

/-- Product charts cover all points of same product, using base changes. -/
theorem incidenceChartMap_cover
    (x : (incidenceAmbient (k := k) (I := I) (J := J) (I' := I') (J' := J') (V := V)).left) :
    ∃ bc, ∃ y, (incidenceChartMap bc).left y = x := by
  obtain ⟨b,c,y,hy⟩ := OpenProductAtlas.product_cover
    (fun _ : Basis (I ⊕ J) k V => object k I J)
    (fun _ : Basis (I' ⊕ J') k V => object k I' J')
    (fun b => basisGluedChartOver b) (fun c => basisGluedChartOver c)
    basisGluedChart_jointly_surjective basisGluedChart_jointly_surjective x
  exact ⟨(b,c),y,hy⟩

/-- Whole global incidence is ACTUALLY closed in same product. -/
theorem incidenceGluedInclusion_closed :
    IsClosedImmersion (incidenceGluedInclusion (k := k) (I := I) (J := J) (I' := I') (J' := J') (V := V)) :=
  ClosedAtlasGlue.toAmbient_closed _ _ _ _ incidenceChart_compat incidenceChartMap_cover
    (fun bc => incidenceInclusion_closed bc.1 bc.2)

/-- Every global Scheme test has unique whole lift iff all chart pullbacks have old incidence lifts. -/
theorem incidenceGlued_lift_local_iff (T : Scheme.{u})
    (f : T ⟶ (incidenceAmbient (k := k) (I := I) (J := J) (I' := I') (J' := J') (V := V)).left) :
    (∃! z : T ⟶ incidenceGlued (k := k) (I := I) (J := J) (I' := I') (J' := J') (V := V),
      z ≫ incidenceGluedInclusion = f) ↔
      (∀ (Y : Scheme.{u}) (t : Y ⟶ T)
        (bc : incidenceBasisPair (k := k) (I := I) (J := J) (I' := I') (J' := J') (V := V))
        (p : Y ⟶ (incidenceProduct (k := k) (I := I) (J := J) (I' := I') (J' := J')).left),
        p ≫ (incidenceChartMap bc).left = t ≫ f →
          ∃ z : Y ⟶ (incidenceObject bc.1 bc.2).left, z ≫ (incidenceInclusion bc.1 bc.2).left = p) :=
  ClosedAtlasGlue.lift_local_iff _ _ _ _ incidenceChart_compat incidenceChartMap_cover T f

/-- OLD whole closed incidence chart as a regular map over same field. -/
def incidenceGluedChartOver
    (bc : incidenceBasisPair (k := k) (I := I) (J := J) (I' := I') (J' := J') (V := V)) :
    incidenceObject bc.1 bc.2 ⟶ incidenceGluedOver (k := k) (I := I) (J := J) (I' := I') (J' := J') (V := V) :=
  Over.homMk (incidenceGluedChart bc) (by
    change incidenceGluedChart bc ≫ incidenceGluedInclusion ≫ _ = _
    rw [← Category.assoc,incidenceGluedChart_triangle,Category.assoc,(incidenceChartMap bc).w,
      (incidenceInclusion bc.1 bc.2).w])

theorem incidenceGluedChartOver_triangle
    (bc : incidenceBasisPair (k := k) (I := I) (J := J) (I' := I') (J' := J') (V := V)) :
    incidenceGluedChartOver bc ≫ incidenceGluedInclusionOver =
      incidenceInclusion bc.1 bc.2 ≫ incidenceChartMap bc :=
  Over.OverMorphism.ext (incidenceGluedChart_triangle bc)

theorem incidenceGluedInclusionOver_mono :
    Mono (incidenceGluedInclusionOver (k := k) (I := I) (J := J) (I' := I') (J' := J') (V := V)) := by
  letI := incidenceGluedInclusion_mono (k := k) (I := I) (J := J) (I' := I') (J' := J') (V := V)
  apply (Over.forget _).mono_of_mono_map
  exact incidenceGluedInclusion_mono

/-- Every Scheme chart test has a UNIQUE whole global lift exactly for entire scalar inclusion. -/
theorem incidenceGlued_lift_iff
    (bc : incidenceBasisPair (k := k) (I := I) (J := J) (I' := I') (J' := J') (V := V))
    (X : Over (NaiveOrthogonal.Base (A := k)))
    (p : X ⟶ incidenceProduct (k := k) (I := I) (J := J) (I' := I') (J' := J')) :
    (∃! z : X ⟶ incidenceGluedOver (k := k) (I := I) (J := J) (I' := I') (J' := J') (V := V),
      z ≫ incidenceGluedInclusionOver = p ≫ incidenceChartMap bc) ↔
    scalarGraph bc.1 (NaiveOrthogonal.globalRing X) (coordinates (p ≫ fst _ _)) ≤
      scalarGraph bc.2 (NaiveOrthogonal.globalRing X) (coordinates (p ≫ snd _ _)) := by
  letI := incidenceGluedInclusionOver_mono (k := k) (I := I) (J := J) (I' := I') (J' := J') (V := V)
  rw [← incidence_lift_iff bc.1 bc.2 X p]
  constructor
  · rintro ⟨z,hz,_⟩
    let q := OrbitAtlasRelation.chartLift (incidenceGluedChartOver bc)
      (incidenceInclusion bc.1 bc.2) incidenceGluedInclusionOver (incidenceChartMap bc)
      (incidenceGluedChart_square bc) z p hz
    have hq : q ≫ incidenceInclusion bc.1 bc.2 = p :=
      (OrbitAtlasRelation.chartLift_projections _ _ _ _ _ _ _ _).2
    exact ⟨q,hq,fun t ht => (cancel_mono (incidenceInclusion bc.1 bc.2)).mp (ht.trans hq.symm)⟩
  · rintro ⟨q,hq,_⟩
    have hz : (q ≫ incidenceGluedChartOver bc) ≫ incidenceGluedInclusionOver = p ≫ incidenceChartMap bc := by
      rw [Category.assoc,incidenceGluedChartOver_triangle,← Category.assoc,hq]
    exact ⟨q ≫ incidenceGluedChartOver bc,hz,fun z he =>
      (cancel_mono incidenceGluedInclusionOver).mp (he.trans hz.symm)⟩

end LocalDensityMass.SubspaceGraphChart
