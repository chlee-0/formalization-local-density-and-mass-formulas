import LocalDensityMass.Foundations.Representations.IncidenceActionDescent
import LocalDensityMass.Foundations.FlagVarieties.Charts.GraphIncidenceGlue

/-! Restriction of same old whole regular action to same global incidence. -/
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


attribute [local instance] quotientFieldGraphInputPivotInclusion_open
  quotientFieldGlobalIncidenceInclusion_mono SubspaceGraphChart.incidenceChartMap_open

/-- Same group, retained on the whole field base. -/
abbrev quotientFieldIncidenceGroup :=
  (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
    (L.identityRightInvariantObject D m hm)

/-- Simultaneous action of the TWO same old graph transforms on their product. -/
def quotientFieldIncidenceAmbientTransform (d : Bool) :
    (L.quotientFieldIncidenceGroup D m hm K) ⊗
      L.quotientFieldGlobalIncidenceAmbient D m hm K W U ⟶
      L.quotientFieldGlobalIncidenceAmbient D m hm K W U :=
  lift (lift (fst _ _) (snd _ _ ≫ fst _ _) ≫ L.quotientFieldGraphGlobalTransform D m hm K W d)
    (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ L.quotientFieldGraphGlobalTransform D m hm K U d)

/-- A whole old graph transform on ANY input chart is the same global regular map. -/
theorem quotientFieldIncidenceGraph_chart
    (b : L.quotientFieldGraphInputBasis D m hm K W) (d : Bool)
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (g : X ⟶ L.quotientFieldIncidenceGroup D m hm K)
    (v : X ⟶ L.quotientFieldSubspaceGraphChart D m hm K W)
    (z : X ⟶ SubspaceGraphChart.basisGluedOver (k := K)
      (I := Fin (Module.finrank K W)) (J := Fin (Module.finrank K (SubspaceGraphChart.complement W)))
      (V := L.quotientFieldBorelLineIndex D m hm K → K))
    (hv : v ≫ SubspaceGraphChart.basisGluedChartOver b = z) :
    lift g v ≫ L.quotientFieldGraphInputTransform D m hm K W b d =
      lift g z ≫ L.quotientFieldGraphGlobalTransform D m hm K W d := by
  rw [← L.quotientFieldGraphGlobalTransform_chart D m hm K W b d,← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc,quotientFieldGraphGlobalChartInput,lift_fst]
  · simp only [Category.assoc,quotientFieldGraphGlobalChartInput,lift_snd]
    rw [← Category.assoc,lift_snd,hv]

/-- Both whole old transforms preserve incidence on every input-chart test. -/
theorem quotientFieldIncidenceChart_factor
    (bc : L.quotientFieldGlobalIncidenceBasisPair D m hm K W U) (d : Bool)
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (g : X ⟶ L.quotientFieldIncidenceGroup D m hm K)
    (p : X ⟶ L.quotientFieldGraphIncidenceProduct D m hm K W U)
    (hp : SubspaceGraphChart.scalarGraph bc.1 (NaiveOrthogonal.globalRing X)
        (SubspaceGraphChart.coordinates (p ≫ fst _ _)) ≤
      SubspaceGraphChart.scalarGraph bc.2 (NaiveOrthogonal.globalRing X)
        (SubspaceGraphChart.coordinates (p ≫ snd _ _))) :
    ∃! z : X ⟶ L.quotientFieldGlobalIncidenceOver D m hm K W U,
      z ≫ L.quotientFieldGlobalIncidenceInclusion D m hm K W U =
        lift (lift g (p ≫ fst _ _) ≫ L.quotientFieldGraphInputTransform D m hm K W bc.1 d)
          (lift g (p ≫ snd _ _) ≫ L.quotientFieldGraphInputTransform D m hm K U bc.2 d) := by
  let PW := L.quotientFieldGraphInputPivotObject D m hm K W bc.1 d
  let jW := L.quotientFieldGraphInputPivotInclusion D m hm K W bc.1 d
  let cW := L.quotientFieldGraphInputPivot_cover D m hm K W bc.1 d
  let PU := L.quotientFieldGraphInputPivotObject D m hm K U bc.2 d
  let jU := L.quotientFieldGraphInputPivotInclusion D m hm K U bc.2 d
  let cU := L.quotientFieldGraphInputPivot_cover D m hm K U bc.2 d
  let x := lift g (p ≫ fst _ _)
  let y := lift g (p ≫ snd _ _)
  apply GraphChartMorphismDescent.factor_of_two_maps PW jW cW PU jU cU
    (L.quotientFieldGlobalIncidenceInclusion D m hm K W U) _ x y
  intro T σ τ a b f ha hb
  have hag := congrArg (fun z => z ≫ fst _ _) ha
  have hbg := congrArg (fun z => z ≫ fst _ _) hb
  have hax := congrArg (fun z => z ≫ snd _ _) ha
  have hby := congrArg (fun z => z ≫ snd _ _) hb
  simp only [x,y,Category.assoc,lift_fst,lift_snd] at hag hbg hax hby
  dsimp only [jW,jU] at hag hbg hax hby
  have hg : a ≫ jW σ ≫ fst _ _ = b ≫ jU τ ≫ fst _ _ := hag.trans hbg.symm
  have hin := SubspaceGraphChart.incidence_precompose bc.1 bc.2 f (p ≫ fst _ _) (p ≫ snd _ _) hp
  have hi := (L.quotientFieldGraphInputPivot_incidence_iff D m hm K W U bc.1 bc.2 d σ τ T a b hg).mpr
    (by simpa only [hax,hby] using hin)
  let r := lift (a ≫ L.quotientFieldGraphInputPivotSender D m hm K W bc.1 d σ)
    (b ≫ L.quotientFieldGraphInputPivotSender D m hm K U bc.2 d τ)
  let rc := (L.quotientFieldGraphCoordinateBasis D m hm K W σ,
    L.quotientFieldGraphCoordinateBasis D m hm K U τ)
  obtain ⟨z,hz,_⟩ := (SubspaceGraphChart.incidenceGlued_lift_iff rc T r).mpr
    (by simpa only [r,lift_fst,lift_snd] using hi)
  refine ⟨z,?_⟩
  change z ≫ SubspaceGraphChart.incidenceGluedInclusionOver = _
  rw [hz]
  apply CartesianMonoidalCategory.hom_ext
  · simp only [SubspaceGraphChart.incidenceChartMap,Category.assoc,tensorHom_fst]
    rw [← Category.assoc,show r ≫ fst _ _ = _ from lift_fst _ _,Category.assoc]
    have h := L.quotientFieldGraphInputTransform_tests D m hm K W bc.1 d T σ a
    rw [ha] at h
    simpa only [Category.assoc,comp_lift,lift_fst] using h.symm
  · simp only [SubspaceGraphChart.incidenceChartMap,Category.assoc,tensorHom_snd]
    rw [← Category.assoc,show r ≫ snd _ _ = _ from lift_snd _ _,Category.assoc]
    have h := L.quotientFieldGraphInputTransform_tests D m hm K U bc.2 d T τ b
    rw [hb] at h
    simpa only [Category.assoc,comp_lift,lift_snd] using h.symm

/-- Both old whole regular maps restrict on every global incidence test, with no global chart choice. -/
theorem quotientFieldIncidence_factor (d : Bool)
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (g : X ⟶ L.quotientFieldIncidenceGroup D m hm K)
    (z : X ⟶ L.quotientFieldGlobalIncidenceOver D m hm K W U) :
    ∃! t : X ⟶ L.quotientFieldGlobalIncidenceOver D m hm K W U,
      t ≫ L.quotientFieldGlobalIncidenceInclusion D m hm K W U =
        lift (lift g (z ≫ L.quotientFieldGlobalIncidenceInclusion D m hm K W U ≫ fst _ _) ≫
          L.quotientFieldGraphGlobalTransform D m hm K W d)
        (lift g (z ≫ L.quotientFieldGlobalIncidenceInclusion D m hm K W U ≫ snd _ _) ≫
          L.quotientFieldGraphGlobalTransform D m hm K U d) := by
  let P := fun _ : L.quotientFieldGlobalIncidenceBasisPair D m hm K W U =>
    L.quotientFieldGraphIncidenceProduct D m hm K W U
  let j := fun bc : L.quotientFieldGlobalIncidenceBasisPair D m hm K W U =>
    SubspaceGraphChart.incidenceChartMap bc
  let cover := SubspaceGraphChart.incidenceChartMap_cover (k := K)
    (V := L.quotientFieldBorelLineIndex D m hm K → K)
    (I := Fin (Module.finrank K W)) (J := Fin (Module.finrank K (SubspaceGraphChart.complement W)))
    (I' := Fin (Module.finrank K U)) (J' := Fin (Module.finrank K (SubspaceGraphChart.complement U)))
  let inc := L.quotientFieldGlobalIncidenceInclusion D m hm K W U
  apply OrbitAtlasRelation.factorOver_of_cover inc _
    (GraphChartMorphismDescent.testCover P j cover X (z ≫ inc))
  intro bc
  change L.quotientFieldGlobalIncidenceBasisPair D m hm K W U at bc
  let Y := GraphChartMorphismDescent.testPiece P j cover X (z ≫ inc) bc
  let e := GraphChartMorphismDescent.testInclusion P j cover X (z ≫ inc) bc
  let p := GraphChartMorphismDescent.testToOpen P j cover X (z ≫ inc) bc
  have ht : p ≫ j bc = e ≫ z ≫ inc := GraphChartMorphismDescent.testToOpen_fac P j cover X (z ≫ inc) bc
  let q := OrbitAtlasRelation.chartLift (SubspaceGraphChart.incidenceGluedChartOver bc)
    (SubspaceGraphChart.incidenceInclusion bc.1 bc.2) inc (j bc)
    (SubspaceGraphChart.incidenceGluedChart_square bc) (e ≫ z) p
    (by simpa only [Category.assoc] using ht.symm)
  have hq : q ≫ SubspaceGraphChart.incidenceInclusion bc.1 bc.2 = p :=
    (OrbitAtlasRelation.chartLift_projections _ _ _ _ _ _ _ _).2
  letI := SubspaceGraphChart.incidenceInclusion_mono bc.1 bc.2
  have hin := (SubspaceGraphChart.incidence_lift_iff bc.1 bc.2 Y p).mp
    ⟨q,hq,fun r hr => (cancel_mono (SubspaceGraphChart.incidenceInclusion bc.1 bc.2)).mp (hr.trans hq.symm)⟩
  obtain ⟨t,ht',_⟩ := L.quotientFieldIncidenceChart_factor D m hm K W U bc d Y (e ≫ g) p hin
  refine ⟨t,?_⟩
  change t ≫ L.quotientFieldGlobalIncidenceInclusion D m hm K W U = e ≫ _
  rw [ht']
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc,lift_fst]
    have hp : (p ≫ fst _ _) ≫ SubspaceGraphChart.basisGluedChartOver bc.1 =
        e ≫ z ≫ inc ≫ fst _ _ := by
      have h := congrArg (fun f => f ≫ fst _ _) ht
      change (p ≫ (SubspaceGraphChart.basisGluedChartOver bc.1 ⊗ₘ SubspaceGraphChart.basisGluedChartOver bc.2)) ≫ fst _ _ = (e ≫ z ≫ inc) ≫ fst _ _ at h
      simpa only [Category.assoc,tensorHom_fst] using h
    rw [L.quotientFieldIncidenceGraph_chart D m hm K W bc.1 d Y (e ≫ g) (p ≫ fst _ _) _ hp]
    change lift (e ≫ g) (e ≫ z ≫ inc ≫ fst _ _) ≫ L.quotientFieldGraphGlobalTransform D m hm K W d =
      e ≫ lift g (z ≫ inc ≫ fst _ _) ≫ L.quotientFieldGraphGlobalTransform D m hm K W d
    simpa only [Category.assoc] using congrArg
      (fun f => f ≫ L.quotientFieldGraphGlobalTransform D m hm K W d)
      (comp_lift e g (z ≫ inc ≫ fst _ _)).symm
  · simp only [Category.assoc,lift_snd]
    have hp : (p ≫ snd _ _) ≫ SubspaceGraphChart.basisGluedChartOver bc.2 =
        e ≫ z ≫ inc ≫ snd _ _ := by
      have h := congrArg (fun f => f ≫ snd _ _) ht
      change (p ≫ (SubspaceGraphChart.basisGluedChartOver bc.1 ⊗ₘ SubspaceGraphChart.basisGluedChartOver bc.2)) ≫ snd _ _ = (e ≫ z ≫ inc) ≫ snd _ _ at h
      simpa only [Category.assoc,tensorHom_snd] using h
    rw [L.quotientFieldIncidenceGraph_chart D m hm K U bc.2 d Y (e ≫ g) (p ≫ snd _ _) _ hp]
    change lift (e ≫ g) (e ≫ z ≫ inc ≫ snd _ _) ≫ L.quotientFieldGraphGlobalTransform D m hm K U d =
      e ≫ lift g (z ≫ inc ≫ snd _ _) ≫ L.quotientFieldGraphGlobalTransform D m hm K U d
    simpa only [Category.assoc] using congrArg
      (fun f => f ≫ L.quotientFieldGraphGlobalTransform D m hm K U d)
      (comp_lift e g (z ≫ inc ≫ snd _ _)).symm
/-- Same whole group times same global incidence. -/
abbrev quotientFieldIncidenceParameter := L.quotientFieldIncidenceGroup D m hm K ⊗
  L.quotientFieldGlobalIncidenceOver D m hm K W U

/-- Whole regular restriction of both OLD graph operators. -/
def quotientFieldIncidenceTransform (d : Bool) :
    L.quotientFieldIncidenceParameter D m hm K W U ⟶
      L.quotientFieldGlobalIncidenceOver D m hm K W U :=
  (L.quotientFieldIncidence_factor D m hm K W U d _ (fst _ _) (snd _ _)).choose

/-- Exact whole inclusion triangle for the regular restriction. -/
theorem quotientFieldIncidenceTransform_triangle (d : Bool) :
    L.quotientFieldIncidenceTransform D m hm K W U d ≫
      L.quotientFieldGlobalIncidenceInclusion D m hm K W U =
    lift (lift (fst _ _) (snd _ _ ≫ L.quotientFieldGlobalIncidenceInclusion D m hm K W U ≫ fst _ _) ≫
      L.quotientFieldGraphGlobalTransform D m hm K W d)
      (lift (fst _ _) (snd _ _ ≫ L.quotientFieldGlobalIncidenceInclusion D m hm K W U ≫ snd _ _) ≫
      L.quotientFieldGraphGlobalTransform D m hm K U d) :=
  (L.quotientFieldIncidence_factor D m hm K W U d _ (fst _ _) (snd _ _)).choose_spec.1

/-- Every Scheme retains both exact whole graph values of same operators. -/
theorem quotientFieldIncidenceTransform_tests (d : Bool)
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (g : X ⟶ L.quotientFieldIncidenceGroup D m hm K)
    (z : X ⟶ L.quotientFieldGlobalIncidenceOver D m hm K W U) :
    (lift g z ≫ L.quotientFieldIncidenceTransform D m hm K W U d) ≫
      L.quotientFieldGlobalIncidenceInclusion D m hm K W U =
    lift (lift g (z ≫ L.quotientFieldGlobalIncidenceInclusion D m hm K W U ≫ fst _ _) ≫
      L.quotientFieldGraphGlobalTransform D m hm K W d)
      (lift g (z ≫ L.quotientFieldGlobalIncidenceInclusion D m hm K W U ≫ snd _ _) ≫
      L.quotientFieldGraphGlobalTransform D m hm K U d) := by
  have h := congrArg (fun f => lift g z ≫ f)
    (L.quotientFieldIncidenceTransform_triangle D m hm K W U d)
  simpa only [← Category.assoc,comp_lift,lift_fst,lift_snd] using h

/-- Both old graph projections of the whole incidence action on every Scheme. -/
theorem quotientFieldIncidenceTransform_components (d : Bool)
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (g : X ⟶ L.quotientFieldIncidenceGroup D m hm K)
    (z : X ⟶ L.quotientFieldGlobalIncidenceOver D m hm K W U) :
    lift g z ≫ L.quotientFieldIncidenceTransform D m hm K W U d ≫
      L.quotientFieldGlobalIncidenceInclusion D m hm K W U ≫ fst _ _ =
      lift g (z ≫ L.quotientFieldGlobalIncidenceInclusion D m hm K W U ≫ fst _ _) ≫
        L.quotientFieldGraphGlobalTransform D m hm K W d ∧
    lift g z ≫ L.quotientFieldIncidenceTransform D m hm K W U d ≫
      L.quotientFieldGlobalIncidenceInclusion D m hm K W U ≫ snd _ _ =
      lift g (z ≫ L.quotientFieldGlobalIncidenceInclusion D m hm K W U ≫ snd _ _) ≫
        L.quotientFieldGraphGlobalTransform D m hm K U d := by
  have h := L.quotientFieldIncidenceTransform_tests D m hm K W U d X g z
  constructor
  · simpa only [Category.assoc,lift_fst] using congrArg (fun f => f ≫ fst _ _) h
  · simpa only [Category.assoc,lift_snd] using congrArg (fun f => f ≫ snd _ _) h

/-- Both whole restrictions satisfy the old identity law on every Scheme. -/
theorem quotientFieldIncidenceTransform_one (d : Bool)
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (z : X ⟶ L.quotientFieldGlobalIncidenceOver D m hm K W U) :
    lift 1 z ≫ L.quotientFieldIncidenceTransform D m hm K W U d = z := by
  apply (cancel_mono (L.quotientFieldGlobalIncidenceInclusion D m hm K W U)).mp
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc,(L.quotientFieldIncidenceTransform_components D m hm K W U d X 1 z).1,
      L.quotientFieldGraphGlobalTransform_one_tests]
  · simp only [Category.assoc,(L.quotientFieldIncidenceTransform_components D m hm K W U d X 1 z).2,
      L.quotientFieldGraphGlobalTransform_one_tests]

/-- Whole incidence restrictions have exactly both operator multiplication orders. -/
theorem quotientFieldIncidenceTransform_ordered_mul (d : Bool)
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (g h : X ⟶ L.quotientFieldIncidenceGroup D m hm K)
    (z : X ⟶ L.quotientFieldGlobalIncidenceOver D m hm K W U) :
    lift g (lift h z ≫ L.quotientFieldIncidenceTransform D m hm K W U d) ≫
      L.quotientFieldIncidenceTransform D m hm K W U d =
    lift (if d then h*g else g*h) z ≫ L.quotientFieldIncidenceTransform D m hm K W U d := by
  apply (cancel_mono (L.quotientFieldGlobalIncidenceInclusion D m hm K W U)).mp
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc]
    simp only [Category.assoc,(L.quotientFieldIncidenceTransform_components D m hm K W U d X g _).1,
      (L.quotientFieldIncidenceTransform_components D m hm K W U d X h z).1,
      (L.quotientFieldIncidenceTransform_components D m hm K W U d X _ z).1]
    exact L.quotientFieldGraphGlobalTransform_ordered_mul D m hm K W d X g h _
  · simp only [Category.assoc]
    simp only [Category.assoc,(L.quotientFieldIncidenceTransform_components D m hm K W U d X g _).2,
      (L.quotientFieldIncidenceTransform_components D m hm K W U d X h z).2,
      (L.quotientFieldIncidenceTransform_components D m hm K W U d X _ z).2]
    exact L.quotientFieldGraphGlobalTransform_ordered_mul D m hm K U d X g h _

/-- Both entire incidence transforms are inverses for same group parameter. -/
theorem quotientFieldIncidenceTransform_inverse (d : Bool)
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (g : X ⟶ L.quotientFieldIncidenceGroup D m hm K)
    (z : X ⟶ L.quotientFieldGlobalIncidenceOver D m hm K W U) :
    lift g (lift g z ≫ L.quotientFieldIncidenceTransform D m hm K W U d) ≫
      L.quotientFieldIncidenceTransform D m hm K W U (!d) = z := by
  apply (cancel_mono (L.quotientFieldGlobalIncidenceInclusion D m hm K W U)).mp
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc]
    simp only [Category.assoc,(L.quotientFieldIncidenceTransform_components D m hm K W U (!d) X g _).1,
      (L.quotientFieldIncidenceTransform_components D m hm K W U d X g z).1]
    simpa only [lift_fst,lift_snd] using L.quotientFieldGraphGlobalTransform_inverse_tests D m hm K W d X
      (lift g (z ≫ L.quotientFieldGlobalIncidenceInclusion D m hm K W U ≫ fst _ _))
  · simp only [Category.assoc]
    simp only [Category.assoc,(L.quotientFieldIncidenceTransform_components D m hm K W U (!d) X g _).2,
      (L.quotientFieldIncidenceTransform_components D m hm K W U d X g z).2]
    simpa only [lift_fst,lift_snd] using L.quotientFieldGraphGlobalTransform_inverse_tests D m hm K U d X
      (lift g (z ≫ L.quotientFieldGlobalIncidenceInclusion D m hm K W U ≫ snd _ _))
/-- The forward restriction has the left-action multiplication law. -/
theorem quotientFieldIncidenceTransform_mul
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (g h : X ⟶ L.quotientFieldIncidenceGroup D m hm K)
    (z : X ⟶ L.quotientFieldGlobalIncidenceOver D m hm K W U) :
    lift (g*h) z ≫ L.quotientFieldIncidenceTransform D m hm K W U false =
      lift g (lift h z ≫ L.quotientFieldIncidenceTransform D m hm K W U false) ≫
        L.quotientFieldIncidenceTransform D m hm K W U false :=
  (L.quotientFieldIncidenceTransform_ordered_mul D m hm K W U false X g h z).symm

/-- The OLD backward restriction equals forward at same inverse group parameter. -/
theorem quotientFieldIncidenceTransform_group_inverse
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (g : X ⟶ L.quotientFieldIncidenceGroup D m hm K)
    (z : X ⟶ L.quotientFieldGlobalIncidenceOver D m hm K W U) :
    lift g z ≫ L.quotientFieldIncidenceTransform D m hm K W U true =
      lift g⁻¹ z ≫ L.quotientFieldIncidenceTransform D m hm K W U false := by
  apply (cancel_mono (L.quotientFieldGlobalIncidenceInclusion D m hm K W U)).mp
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc]
    simp only [Category.assoc,(L.quotientFieldIncidenceTransform_components D m hm K W U true X g z).1,
      (L.quotientFieldIncidenceTransform_components D m hm K W U false X g⁻¹ z).1]
    exact L.quotientFieldGraphGlobalTransform_group_inverse D m hm K W X g _
  · simp only [Category.assoc]
    simp only [Category.assoc,(L.quotientFieldIncidenceTransform_components D m hm K W U true X g z).2,
      (L.quotientFieldIncidenceTransform_components D m hm K W U false X g⁻¹ z).2]
    exact L.quotientFieldGraphGlobalTransform_group_inverse D m hm K U X g _

/-- Whole regular map fixing same group parameter. -/
def quotientFieldIncidencePairTransform (d : Bool) :
    L.quotientFieldIncidenceParameter D m hm K W U ⟶
      L.quotientFieldIncidenceParameter D m hm K W U :=
  lift (fst _ _) (L.quotientFieldIncidenceTransform D m hm K W U d)

theorem quotientFieldIncidencePairTransform_inverse (d : Bool) :
    L.quotientFieldIncidencePairTransform D m hm K W U d ≫
      L.quotientFieldIncidencePairTransform D m hm K W U (!d) = 𝟙 _ := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [quotientFieldIncidencePairTransform,Category.assoc,lift_fst,Category.id_comp]
  · have h := L.quotientFieldIncidenceTransform_inverse D m hm K W U d
      (L.quotientFieldIncidenceParameter D m hm K W U) (fst _ _) (snd _ _)
    simpa only [quotientFieldIncidencePairTransform,Category.assoc,lift_snd,lift_fst_snd,
      Category.id_comp] using h

/-- Whole-product Iso; both regular arrows use same whole restrictions. -/
def quotientFieldIncidencePairIso :
    L.quotientFieldIncidenceParameter D m hm K W U ≅
      L.quotientFieldIncidenceParameter D m hm K W U where
  hom := L.quotientFieldIncidencePairTransform D m hm K W U false
  inv := L.quotientFieldIncidencePairTransform D m hm K W U true
  hom_inv_id := L.quotientFieldIncidencePairTransform_inverse D m hm K W U false
  inv_hom_id := L.quotientFieldIncidencePairTransform_inverse D m hm K W U true

/-- Unitor diagram for same regular incidence action. -/
theorem quotientFieldIncidenceAction_unitor :
    (η[L.quotientFieldIncidenceGroup D m hm K] ▷
      L.quotientFieldGlobalIncidenceOver D m hm K W U) ≫
      L.quotientFieldIncidenceTransform D m hm K W U false = (λ_ _).hom :=
  RepresentationProjectiveCharts.cartesianAction_unit_diagram _ _ _
    (L.quotientFieldIncidenceTransform_one D m hm K W U false _ (𝟙 _))

/-- Associator/multiplication diagram on the entire group product. -/
theorem quotientFieldIncidenceAction_associator :
    (μ[L.quotientFieldIncidenceGroup D m hm K] ▷
      L.quotientFieldGlobalIncidenceOver D m hm K W U) ≫
      L.quotientFieldIncidenceTransform D m hm K W U false =
    (α_ _ _ _).hom ≫ ((L.quotientFieldIncidenceGroup D m hm K) ◁
      L.quotientFieldIncidenceTransform D m hm K W U false) ≫
      L.quotientFieldIncidenceTransform D m hm K W U false :=
  RepresentationProjectiveCharts.cartesianAction_associator_diagram _ _ _
    (L.quotientFieldIncidenceTransform_mul D m hm K W U)
/-- Every Scheme exact simultaneous OLD whole graph values in same ambient product. -/
theorem quotientFieldIncidenceAmbientTransform_tests (d : Bool)
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (g : X ⟶ L.quotientFieldIncidenceGroup D m hm K)
    (v : X ⟶ L.quotientFieldGlobalIncidenceAmbient D m hm K W U) :
    lift g v ≫ L.quotientFieldIncidenceAmbientTransform D m hm K W U d =
      lift (lift g (v ≫ fst _ _) ≫ L.quotientFieldGraphGlobalTransform D m hm K W d)
        (lift g (v ≫ snd _ _) ≫ L.quotientFieldGraphGlobalTransform D m hm K U d) :=
  GraphChartMorphismDescent.simultaneous_tests _ _ g v

/-- The closed inclusion is equivariant for both OLD regular operators. -/
theorem quotientFieldIncidenceTransform_equivariant (d : Bool) :
    L.quotientFieldIncidenceTransform D m hm K W U d ≫
      L.quotientFieldGlobalIncidenceInclusion D m hm K W U =
    (𝟙 (L.quotientFieldIncidenceGroup D m hm K) ⊗ₘ
      L.quotientFieldGlobalIncidenceInclusion D m hm K W U) ≫
      L.quotientFieldIncidenceAmbientTransform D m hm K W U d := by
  have hp : lift (fst (L.quotientFieldIncidenceGroup D m hm K)
        (L.quotientFieldGlobalIncidenceOver D m hm K W U))
      (snd _ _ ≫ L.quotientFieldGlobalIncidenceInclusion D m hm K W U) =
      (𝟙 (L.quotientFieldIncidenceGroup D m hm K) ⊗ₘ
        L.quotientFieldGlobalIncidenceInclusion D m hm K W U) := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp only [lift_fst,lift_snd,tensorHom_fst,tensorHom_snd,Category.comp_id]
  rw [L.quotientFieldIncidenceTransform_triangle,← hp]
  simpa only [Category.assoc] using
    (L.quotientFieldIncidenceAmbientTransform_tests D m hm K W U d
      (L.quotientFieldIncidenceParameter D m hm K W U) (fst _ _)
      (snd _ _ ≫ L.quotientFieldGlobalIncidenceInclusion D m hm K W U)).symm

/-- Both old simultaneous ambient maps are inverses on entire arbitrary Scheme tests. -/
theorem quotientFieldIncidenceAmbientTransform_inverse (d : Bool)
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (g : X ⟶ L.quotientFieldIncidenceGroup D m hm K)
    (v : X ⟶ L.quotientFieldGlobalIncidenceAmbient D m hm K W U) :
    lift g (lift g v ≫ L.quotientFieldIncidenceAmbientTransform D m hm K W U d) ≫
      L.quotientFieldIncidenceAmbientTransform D m hm K W U (!d) = v := by
  rw [L.quotientFieldIncidenceAmbientTransform_tests,L.quotientFieldIncidenceAmbientTransform_tests]
  apply CartesianMonoidalCategory.hom_ext
  · simp only [lift_fst]
    simpa only [lift_fst,lift_snd] using L.quotientFieldGraphGlobalTransform_inverse_tests D m hm K W d X
      (lift g (v ≫ fst _ _))
  · simp only [lift_snd]
    simpa only [lift_fst,lift_snd] using L.quotientFieldGraphGlobalTransform_inverse_tests D m hm K U d X
      (lift g (v ≫ snd _ _))

/-- Every whole global incidence lift exists uniquely before iff after EITHER old operator. -/
theorem quotientFieldIncidenceAmbientTransform_lift_iff (d : Bool)
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (g : X ⟶ L.quotientFieldIncidenceGroup D m hm K)
    (v : X ⟶ L.quotientFieldGlobalIncidenceAmbient D m hm K W U) :
    (∃! z : X ⟶ L.quotientFieldGlobalIncidenceOver D m hm K W U,
      z ≫ L.quotientFieldGlobalIncidenceInclusion D m hm K W U =
        lift g v ≫ L.quotientFieldIncidenceAmbientTransform D m hm K W U d) ↔
    (∃! z : X ⟶ L.quotientFieldGlobalIncidenceOver D m hm K W U,
      z ≫ L.quotientFieldGlobalIncidenceInclusion D m hm K W U = v) := by
  have he : ∀ (b : Bool) (z : X ⟶ L.quotientFieldGlobalIncidenceOver D m hm K W U),
      (lift g z ≫ L.quotientFieldIncidenceTransform D m hm K W U b) ≫
        L.quotientFieldGlobalIncidenceInclusion D m hm K W U =
      lift g (z ≫ L.quotientFieldGlobalIncidenceInclusion D m hm K W U) ≫
        L.quotientFieldIncidenceAmbientTransform D m hm K W U b := by
    intro b z
    rw [L.quotientFieldIncidenceTransform_tests,L.quotientFieldIncidenceAmbientTransform_tests]
    simp only [Category.assoc]
  constructor
  · rintro ⟨z,hz,_⟩
    have ht := he (!d) z
    rw [hz,L.quotientFieldIncidenceAmbientTransform_inverse] at ht
    exact ⟨_,ht,fun t ht' => (cancel_mono
      (L.quotientFieldGlobalIncidenceInclusion D m hm K W U)).mp (ht'.trans ht.symm)⟩
  · rintro ⟨z,hz,_⟩
    have ht := he d z
    rw [hz] at ht
    exact ⟨_,ht,fun t ht' => (cancel_mono
      (L.quotientFieldGlobalIncidenceInclusion D m hm K W U)).mp (ht'.trans ht.symm)⟩

/-- Both whole-product inverse arrows fix same group projection EXACTLY. -/
theorem quotientFieldIncidencePairIso_fst :
    (L.quotientFieldIncidencePairIso D m hm K W U).hom ≫ fst _ _ = fst _ _ ∧
      (L.quotientFieldIncidencePairIso D m hm K W U).inv ≫ fst _ _ = fst _ _ :=
  ⟨lift_fst _ _,lift_fst _ _⟩

end LocalDensityMass.BasedLattice
