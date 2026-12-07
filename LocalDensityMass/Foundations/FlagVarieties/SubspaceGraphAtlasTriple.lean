import LocalDensityMass.Foundations.FlagVarieties.SubspaceGraphOverlap
import LocalDensityMass.Foundations.GroupSchemes.ProjectiveTargetGlue

/-! Self-overlap and cartesian triple comparisons for the existing graph
charts. All arrows are whole regular morphisms. No sheaf-family cover is assumed. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module
universe u
namespace LocalDensityMass.SubspaceGraphChart
variable {k : Type u} [Field k] {I J : Type}
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {V : Type u} [AddCommGroup V] [Module k V]

/-- Standard categorical cancellation, kept abstract before instantiating chart pullbacks. -/
theorem maps_inverse_of_mono_projection {C : Type*} [Category C] {X Y Z : C}
    (f : X ⟶ Y) (g : Y ⟶ X) (p : X ⟶ Z) (q : Y ⟶ Z) [Mono p]
    (hf : f ≫ q = p) (hg : g ≫ p = q) : f ≫ g = 𝟙 _ := by
  apply (cancel_mono p).mp
  rw [Category.assoc,hg,hf,Category.id_comp]

/-- Equality into the overlap is detected by its open chart inclusion. -/
theorem overlap_hom_ext (M : Matrix (I ⊕ J) (I ⊕ J) k)
    {X : Over (NaiveOrthogonal.Base (A := k))} {f g : X ⟶ overlapObject M}
    (h : f ≫ overlapInclusion M = g ≫ overlapInclusion M) : f = g := by
  letI := overlapInclusion_open M
  letI : Mono (overlapInclusion M).left := inferInstance
  apply Over.OverMorphism.ext
  exact (cancel_mono (overlapInclusion M).left).mp (congrArg (fun t => t.left) h)

variable (b c : Basis (I ⊕ J) k V)

/-- The two whole scalar families of each overlap. -/
theorem overlap_family (X : Over (NaiveOrthogonal.Base (A := k)))
    (z : X ⟶ overlapObject (basisMatrix b c)) :
    scalarGraph b (NaiveOrthogonal.globalRing X) (coordinates (z ≫ overlapInclusion (basisMatrix b c))) =
    scalarGraph c (NaiveOrthogonal.globalRing X) (coordinates (z ≫ overlapSender (basisMatrix b c))) := by
  rw [overlapSender_coordinates]
  exact scalarGraph_basis_change b c _ _ (overlap_test_unit _ X z)

/-- The whole regular lift represented by equality of entire graph families. -/
def familyLift (X : Over (NaiveOrthogonal.Base (A := k)))
    (q r : X ⟶ object k I J)
    (h : scalarGraph b (NaiveOrthogonal.globalRing X) (coordinates q) =
      scalarGraph c (NaiveOrthogonal.globalRing X) (coordinates r)) :
    X ⟶ overlapObject (basisMatrix b c) :=
  Classical.choose ((overlap_family_lift_iff b c X q r).mpr h)

theorem familyLift_source (X : Over (NaiveOrthogonal.Base (A := k)))
    (q r : X ⟶ object k I J) (h) :
    familyLift b c X q r h ≫ overlapInclusion (basisMatrix b c) = q :=
  (Classical.choose_spec ((overlap_family_lift_iff b c X q r).mpr h)).1.1

theorem familyLift_target (X : Over (NaiveOrthogonal.Base (A := k)))
    (q r : X ⟶ object k I J) (h) :
    familyLift b c X q r h ≫ overlapSender (basisMatrix b c) = r :=
  (Classical.choose_spec ((overlap_family_lift_iff b c X q r).mpr h)).1.2

/-- The diagonal domain is the entire old chart, by its lift. -/
def basisSelfOverlapIso : overlapObject (basisMatrix b b) ≅ object k I J where
  hom := overlapInclusion (basisMatrix b b)
  inv := familyLift b b (object k I J) (𝟙 _) (𝟙 _) rfl
  hom_inv_id := by
    apply overlap_hom_ext
    rw [Category.assoc,familyLift_source,Category.comp_id,Category.id_comp]
  inv_hom_id := familyLift_source b b _ _ _ _

/-- Both self-overlap projections are the same regular morphism. -/
theorem basisSelfOverlap_sender : overlapSender (basisMatrix b b) = overlapInclusion (basisMatrix b b) := by
  apply hom_ext
  apply scalarGraph_injective b (NaiveOrthogonal.globalRing (overlapObject (basisMatrix b b)))
  have h := overlap_family b b (overlapObject (basisMatrix b b)) (𝟙 _)
  simpa only [Category.id_comp] using h.symm

/-- The diagonal transition itself is the identity. -/
theorem basisOverlap_self : (basisOverlapIso b b).hom = 𝟙 _ := by
  apply overlap_hom_ext
  change overlapTransition (basisMatrix b b) (basisMatrix b b) (basisMatrix_inverse b b) ≫ _ = _
  rw [overlapTransition_fac,basisSelfOverlap_sender,Category.id_comp]

variable (e : Basis (I ⊕ J) k V)

/-- The same-source intersection of two old overlap domains. -/
abbrev basisIntersectionObject := pullback
  (overlapInclusion (basisMatrix b c)) (overlapInclusion (basisMatrix b e))

/-- The middle-to-last whole family relation on the same-source intersection. -/
theorem basisIntersection_family :
    scalarGraph c (NaiveOrthogonal.globalRing (basisIntersectionObject b c e))
      (coordinates (pullback.fst _ _ ≫ overlapSender (basisMatrix b c))) =
    scalarGraph e (NaiveOrthogonal.globalRing (basisIntersectionObject b c e))
      (coordinates (pullback.snd _ _ ≫ overlapSender (basisMatrix b e))) := by
  have hbc := overlap_family b c (basisIntersectionObject b c e) (pullback.fst _ _)
  have hbe := overlap_family b e (basisIntersectionObject b c e) (pullback.snd _ _)
  rw [pullback.condition] at hbc
  exact hbc.symm.trans hbe

/-- The missing whole middle overlap factor, constructed from the pair relation. -/
def basisIntersectionNext : basisIntersectionObject b c e ⟶ overlapObject (basisMatrix c e) :=
  familyLift c e _ (pullback.fst _ _ ≫ overlapSender (basisMatrix b c))
    (pullback.snd _ _ ≫ overlapSender (basisMatrix b e)) (basisIntersection_family b c e)

theorem basisIntersectionNext_source :
    basisIntersectionNext b c e ≫ overlapInclusion (basisMatrix c e) =
      pullback.fst _ _ ≫ overlapSender (basisMatrix b c) := familyLift_source _ _ _ _ _ _

theorem basisIntersectionNext_target :
    basisIntersectionNext b c e ≫ overlapSender (basisMatrix c e) =
      pullback.snd _ _ ≫ overlapSender (basisMatrix b e) := familyLift_target _ _ _ _ _ _

/-- The regular arrow from composable overlaps to same-source intersections. -/
def basisTripleToIntersection : basisTripleObject b c e ⟶ basisIntersectionObject b c e :=
  pullback.lift (pullback.fst _ _) (basisTripleComposition b c e)
    (basisTripleComposition_source b c e).symm

/-- Its whole inverse arrow, retaining the middle overlap. -/
def basisIntersectionToTriple : basisIntersectionObject b c e ⟶ basisTripleObject b c e :=
  pullback.lift (pullback.fst _ _) (basisIntersectionNext b c e)
    (basisIntersectionNext_source b c e).symm

theorem basisTripleToIntersection_fst : basisTripleToIntersection b c e ≫ pullback.fst _ _ =
    pullback.fst _ _ := pullback.lift_fst _ _ _

theorem basisTripleToIntersection_snd : basisTripleToIntersection b c e ≫ pullback.snd _ _ =
    basisTripleComposition b c e := pullback.lift_snd _ _ _

theorem basisIntersectionToTriple_fst : basisIntersectionToTriple b c e ≫ pullback.fst _ _ =
    pullback.fst _ _ := pullback.lift_fst _ _ _

theorem basisIntersectionToTriple_snd : basisIntersectionToTriple b c e ≫ pullback.snd _ _ =
    basisIntersectionNext b c e := pullback.lift_snd _ _ _

/-- Both whole inverse laws use the pullback projections and open Monos. -/
theorem basisTripleToIntersection_inverse :
    basisTripleToIntersection b c e ≫ basisIntersectionToTriple b c e = 𝟙 _ := by
  letI := overlapInclusion_open (basisMatrix c e)
  letI : Mono (overlapInclusion (basisMatrix c e)).left := inferInstance
  letI : Mono (overlapInclusion (basisMatrix c e)) := Over.mono_of_mono_left _
  exact maps_inverse_of_mono_projection _ _ _ _
    (basisTripleToIntersection_fst b c e) (basisIntersectionToTriple_fst b c e)

theorem basisIntersectionToTriple_inverse :
    basisIntersectionToTriple b c e ≫ basisTripleToIntersection b c e = 𝟙 _ := by
  letI := overlapInclusion_open (basisMatrix b e)
  letI : Mono (overlapInclusion (basisMatrix b e)).left := inferInstance
  letI : Mono (overlapInclusion (basisMatrix b e)) := Over.mono_of_mono_left _
  exact maps_inverse_of_mono_projection _ _ _ _
    (basisIntersectionToTriple_fst b c e) (basisTripleToIntersection_fst b c e)

/-- Both regular arrows and inverse laws on the entire old triple domains. -/
def basisTripleIntersectionIso : basisTripleObject b c e ≅ basisIntersectionObject b c e where
  hom := basisTripleToIntersection b c e
  inv := basisIntersectionToTriple b c e
  hom_inv_id := basisTripleToIntersection_inverse b c e
  inv_hom_id := basisIntersectionToTriple_inverse b c e

/-- The inverse comparison retains the entire endpoint overlap. -/
theorem basisIntersectionToTriple_composition :
    basisIntersectionToTriple b c e ≫ basisTripleComposition b c e = pullback.snd _ _ := by
  rw [← basisTripleToIntersection_snd,← Category.assoc,basisIntersectionToTriple_inverse,Category.id_comp]

/-- The triple composition square is genuinely cartesian in Over Spec k. -/
theorem basisTriple_isPullback :
    IsPullback (pullback.fst (overlapSender (basisMatrix b c)) (overlapInclusion (basisMatrix c e)))
      (basisTripleComposition b c e)
      (overlapInclusion (basisMatrix b c)) (overlapInclusion (basisMatrix b e)) :=
  (IsPullback.of_hasPullback _ _).of_iso (basisTripleIntersectionIso b c e).symm
    (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simpa only [basisTripleIntersectionIso,Iso.symm_hom,Category.comp_id,Iso.refl_hom]
      using (basisIntersectionToTriple_fst b c e).symm)
    (by simpa only [basisTripleIntersectionIso,Iso.symm_hom,Category.comp_id,Iso.refl_hom]
      using (basisIntersectionToTriple_composition b c e).symm)
    (by simp) (by simp)

/-- The same cartesian square after forgetting only the Spec k structure. -/
theorem basisTriple_scheme_isPullback :
    IsPullback (pullback.fst (overlapSender (basisMatrix b c))
      (overlapInclusion (basisMatrix c e))).left
      (basisTripleComposition b c e).left
      (overlapInclusion (basisMatrix b c)).left (overlapInclusion (basisMatrix b e)).left :=
  (basisTriple_isPullback b c e).map (Over.forget _)

/-- Maps into the same-source intersection are detected by its chart. -/
theorem basisIntersection_hom_ext {X : Over (NaiveOrthogonal.Base (A := k))}
    {f g : X ⟶ basisIntersectionObject b c e}
    (h : f ≫ pullback.fst _ _ ≫ overlapInclusion (basisMatrix b c) =
      g ≫ pullback.fst _ _ ≫ overlapInclusion (basisMatrix b c)) : f = g := by
  letI := overlapInclusion_open (basisMatrix b e)
  letI : Mono (overlapInclusion (basisMatrix b e)).left := inferInstance
  letI : Mono (overlapInclusion (basisMatrix b e)) := Over.mono_of_mono_left _
  apply (cancel_mono (pullback.fst (overlapInclusion (basisMatrix b c))
    (overlapInclusion (basisMatrix b e)))).mp
  apply overlap_hom_ext (basisMatrix b c)
  simpa only [Category.assoc] using h

/-- The cyclic change of description on the entire triple intersection. -/
def basisIntersectionRotate : basisIntersectionObject b c e ⟶ basisIntersectionObject c e b :=
  pullback.lift (basisIntersectionNext b c e)
    (pullback.fst _ _ ≫ (basisOverlapIso b c).hom) (by
      rw [basisIntersectionNext_source,Category.assoc]
      exact congrArg (fun f => pullback.fst _ _ ≫ f)
        (overlapIso_hom_inclusion (basisMatrix b c) (basisMatrix c b)
          (basisMatrix_inverse b c) (basisMatrix_inverse c b)).symm)

theorem basisIntersectionRotate_fst :
    basisIntersectionRotate b c e ≫ pullback.fst _ _ = basisIntersectionNext b c e :=
  pullback.lift_fst _ _ _

theorem basisIntersectionRotate_snd :
    basisIntersectionRotate b c e ≫ pullback.snd _ _ =
      pullback.fst _ _ ≫ (basisOverlapIso b c).hom := pullback.lift_snd _ _ _

/-- Three cyclic descriptions compose to the identity, including repeated bases. -/
theorem basisIntersectionRotate_cocycle :
    basisIntersectionRotate b c e ≫ basisIntersectionRotate c e b ≫
      basisIntersectionRotate e b c = 𝟙 _ := by
  apply basisIntersection_hom_ext b c e
  simp only [Category.id_comp]
  calc
    _ = basisIntersectionRotate b c e ≫ basisIntersectionRotate c e b ≫
        basisIntersectionNext e b c ≫ overlapInclusion (basisMatrix b c) := by
      simp only [Category.assoc]
      rw [← Category.assoc (basisIntersectionRotate e b c),basisIntersectionRotate_fst]
    _ = basisIntersectionRotate b c e ≫ basisIntersectionRotate c e b ≫
        pullback.fst _ _ ≫ overlapSender (basisMatrix e b) := by rw [basisIntersectionNext_source]
    _ = basisIntersectionRotate b c e ≫ basisIntersectionNext c e b ≫
        overlapSender (basisMatrix e b) := by
      rw [← Category.assoc (basisIntersectionRotate c e b),basisIntersectionRotate_fst]
    _ = basisIntersectionRotate b c e ≫ pullback.snd _ _ ≫ overlapSender (basisMatrix c b) := by
      rw [basisIntersectionNext_target]
    _ = pullback.fst _ _ ≫ (basisOverlapIso b c).hom ≫ overlapSender (basisMatrix c b) := by
      rw [← Category.assoc,basisIntersectionRotate_snd,Category.assoc]
    _ = pullback.fst _ _ ≫ overlapInclusion (basisMatrix b c) := by
      exact congrArg (fun f => pullback.fst _ _ ≫ f)
        (overlapTransition_sender (basisMatrix b c) (basisMatrix c b) (basisMatrix_inverse b c))

/-- Underlying Scheme intersection, not a replacement point-space certificate. -/
abbrev basisSchemeIntersection := pullback (overlapInclusion (basisMatrix b c)).left
  (overlapInclusion (basisMatrix b e)).left

def basisIntersectionSchemeIso : (basisIntersectionObject b c e).left ≅ basisSchemeIntersection b c e :=
  ((IsPullback.of_hasPullback (overlapInclusion (basisMatrix b c))
    (overlapInclusion (basisMatrix b e))).map (Over.forget _)).isoPullback

/-- Both Scheme projections retain the Over intersection. -/
theorem basisIntersectionSchemeIso_projections :
    (basisIntersectionSchemeIso b c e).hom ≫ pullback.fst _ _ = (pullback.fst (overlapInclusion (basisMatrix b c)) (overlapInclusion (basisMatrix b e))).left ∧
    (basisIntersectionSchemeIso b c e).hom ≫ pullback.snd _ _ = (pullback.snd (overlapInclusion (basisMatrix b c)) (overlapInclusion (basisMatrix b e))).left ∧
    (basisIntersectionSchemeIso b c e).inv ≫ (pullback.fst (overlapInclusion (basisMatrix b c)) (overlapInclusion (basisMatrix b e))).left = pullback.fst _ _ ∧
    (basisIntersectionSchemeIso b c e).inv ≫ (pullback.snd (overlapInclusion (basisMatrix b c)) (overlapInclusion (basisMatrix b e))).left = pullback.snd _ _ :=
  ⟨IsPullback.isoPullback_hom_fst _,IsPullback.isoPullback_hom_snd _,
    IsPullback.isoPullback_inv_fst _,IsPullback.isoPullback_inv_snd _⟩

def basisSchemeRotate : basisSchemeIntersection b c e ⟶ basisSchemeIntersection c e b :=
  (basisIntersectionSchemeIso b c e).inv ≫ (basisIntersectionRotate b c e).left ≫
    (basisIntersectionSchemeIso c e b).hom

/-- The exact triple restriction equation required by Scheme.GlueData. -/
theorem basisSchemeRotate_fac :
    basisSchemeRotate b c e ≫ pullback.snd _ _ =
      pullback.fst _ _ ≫ (basisOverlapIso b c).hom.left := by
  unfold basisSchemeRotate
  rw [Category.assoc,Category.assoc,(basisIntersectionSchemeIso_projections c e b).2.1]
  have h := congrArg (fun f => f.left) (basisIntersectionRotate_snd b c e)
  simp only [Over.comp_left] at h
  rw [h,← Category.assoc,(basisIntersectionSchemeIso_projections b c e).2.2.1]

/-- The whole Scheme cyclic cocycle, derived from regular inverse comparisons. -/
theorem basisSchemeRotate_cocycle :
    basisSchemeRotate b c e ≫ basisSchemeRotate c e b ≫ basisSchemeRotate e b c = 𝟙 _ := by
  unfold basisSchemeRotate
  simp only [Category.assoc,Iso.hom_inv_id_assoc]
  have h := congrArg (fun f => f.left) (basisIntersectionRotate_cocycle b c e)
  simp only [Over.comp_left,Over.id_left] at h
  simpa only [Category.assoc,Category.id_comp,Iso.inv_hom_id] using congrArg
    (fun f => (basisIntersectionSchemeIso b c e).inv ≫ f ≫
      (basisIntersectionSchemeIso b c e).hom) h

/-- Gluing datum indexed by the bases of the same carrier. -/
def basisGlueData : Scheme.GlueData.{u} where
  J := Basis (I ⊕ J) k V
  U _ := (object k I J).left
  V bc := (overlapObject (basisMatrix bc.1 bc.2)).left
  f b c := (overlapInclusion (basisMatrix b c)).left
  f_mono b c := by letI := overlapInclusion_open (basisMatrix b c); infer_instance
  f_id b := by
    change IsIso (((Over.forget _).mapIso (basisSelfOverlapIso b)).hom)
    infer_instance
  t b c := (basisOverlapIso b c).hom.left
  t_id b := congrArg (fun f => f.left) (basisOverlap_self b)
  t' b c e := basisSchemeRotate b c e
  t_fac b c e := basisSchemeRotate_fac b c e
  cocycle b c e := basisSchemeRotate_cocycle b c e
  f_open b c := overlapInclusion_open (basisMatrix b c)

/-- Gluing of the existing graph charts; sheaf-family representability remains separate. -/
def basisGlued : Scheme := (basisGlueData (k := k) (I := I) (J := J) (V := V)).glued

def basisGluedChart (b : Basis (I ⊕ J) k V) :
    (object k I J).left ⟶ basisGlued (k := k) (I := I) (J := J) (V := V) :=
  (basisGlueData (k := k) (I := I) (J := J) (V := V)).ι b

theorem basisGluedChart_open (b : Basis (I ⊕ J) k V) :
    IsOpenImmersion (basisGluedChart b) :=
  (basisGlueData (k := k) (I := I) (J := J) (V := V)).ι_isOpenImmersion b

/-- Cover of the glued scheme, not yet of all locally split sheaf families. -/
theorem basisGluedChart_jointly_surjective
    (x : basisGlued (k := k) (I := I) (J := J) (V := V)) :
    ∃ (b : Basis (I ⊕ J) k V) (y : (object k I J).left), basisGluedChart b y = x := by
  obtain ⟨b,y,hy⟩ := (basisGlueData (k := k) (I := I) (J := J) (V := V)).ι_jointly_surjective x
  exact ⟨b,y,hy⟩

/-- Both overlap-to-chart composites agree in the glued scheme. -/
theorem basisGluedChart_overlap (b c : Basis (I ⊕ J) k V) :
    (basisOverlapIso b c).hom.left ≫ (overlapInclusion (basisMatrix c b)).left ≫ basisGluedChart c =
      (overlapInclusion (basisMatrix b c)).left ≫ basisGluedChart b :=
  (basisGlueData (k := k) (I := I) (J := J) (V := V)).glue_condition b c

/-- The entire pair domain is the intersection of the glued charts. -/
theorem basisGluedChart_isPullback (b c : Basis (I ⊕ J) k V) :
    IsPullback (overlapInclusion (basisMatrix b c)).left
      ((basisOverlapIso b c).hom.left ≫ (overlapInclusion (basisMatrix c b)).left)
      (basisGluedChart b) (basisGluedChart c) :=
  ⟨⟨(basisGluedChart_overlap b c).symm⟩,
    ⟨(basisGlueData (k := k) (I := I) (J := J) (V := V)).vPullbackConeIsLimit b c⟩⟩

/-- Every chart retains the same Spec k structure map under gluing. -/
def basisGluedBase : basisGlued (k := k) (I := I) (J := J) (V := V) ⟶
    NaiveOrthogonal.Base (A := k) := by
  fapply Multicoequalizer.desc
  · exact fun _ => (object k I J).hom
  rintro ⟨b,c⟩
  change (overlapInclusion (basisMatrix b c)).left ≫ (object k I J).hom =
    ((basisOverlapIso b c).hom.left ≫ (overlapInclusion (basisMatrix c b)).left) ≫ (object k I J).hom
  exact (overlapInclusion (basisMatrix b c)).w.trans
    ((basisOverlapIso b c).hom ≫ overlapInclusion (basisMatrix c b)).w.symm

theorem basisGluedChart_base (b : Basis (I ⊕ J) k V) :
    basisGluedChart b ≫ basisGluedBase = (object k I J).hom :=
  Multicoequalizer.π_desc _ _ _ _ _

/-- The glued scheme with its base-field structure. -/
def basisGluedOver : Over (NaiveOrthogonal.Base (A := k)) := Over.mk
  (basisGluedBase (k := k) (I := I) (J := J) (V := V))

def basisGluedChartOver (b : Basis (I ⊕ J) k V) : object k I J ⟶
    basisGluedOver (k := k) (I := I) (J := J) (V := V) :=
  Over.homMk (basisGluedChart b) (basisGluedChart_base b)

/-- The glued chart intersection also retains its Spec k structure and OLD sender. -/
theorem basisGluedChartOver_isPullback (b c : Basis (I ⊕ J) k V) :
    IsPullback (overlapInclusion (basisMatrix b c)) (overlapSender (basisMatrix b c))
      (basisGluedChartOver b) (basisGluedChartOver c) := by
  have hc : overlapInclusion (basisMatrix b c) ≫ basisGluedChartOver b =
      ((basisOverlapIso b c).hom ≫ overlapInclusion (basisMatrix c b)) ≫ basisGluedChartOver c := by
    apply Over.OverMorphism.ext
    exact (basisGluedChart_overlap b c).symm
  have hp := IsPullback.of_map (Over.forget _) hc (basisGluedChart_isPullback b c)
  have he : (basisOverlapIso b c).hom ≫ overlapInclusion (basisMatrix c b) =
      overlapSender (basisMatrix b c) := overlapIso_hom_inclusion _ _ _ _
  rw [he] at hp
  exact hp

/-- Every Scheme: equality of the glued chart maps is EXACTLY equality of entire scalar families. -/
theorem basisGluedChart_eq_iff (X : Over (NaiveOrthogonal.Base (A := k)))
    (b c : Basis (I ⊕ J) k V) (q r : X ⟶ object k I J) :
    q ≫ basisGluedChartOver b = r ≫ basisGluedChartOver c ↔
      scalarGraph b (NaiveOrthogonal.globalRing X) (coordinates q) =
        scalarGraph c (NaiveOrthogonal.globalRing X) (coordinates r) := by
  constructor
  · intro h
    let hp := basisGluedChartOver_isPullback b c
    let z := hp.lift q r h
    apply (overlap_family_lift_iff b c X q r).mp
    refine ⟨z,⟨IsPullback.lift_fst _ _ _ _,IsPullback.lift_snd _ _ _ _⟩,?_⟩
    intro t ht
    apply overlap_hom_ext (basisMatrix b c)
    exact ht.1.trans (IsPullback.lift_fst hp q r h).symm
  · intro h
    obtain ⟨z,⟨hq,hr⟩,_⟩ := (overlap_family_lift_iff b c X q r).mpr h
    rw [← hq,← hr,Category.assoc,Category.assoc]
    exact congrArg (fun f => z ≫ f) (basisGluedChartOver_isPullback b c).w

end LocalDensityMass.SubspaceGraphChart


