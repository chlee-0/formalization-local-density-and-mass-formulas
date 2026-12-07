import LocalDensityMass.Foundations.FlagVarieties.GraphSheafTransitionTestChange
import LocalDensityMass.Foundations.FlagVarieties.GraphSheafTestComposition

/-! Coherence of the old chart-pullback sheaf transition arrows. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module
universe u
namespace LocalDensityMass.SubspaceGraphChart

/-- Pullback transport of a whole Iso through coherent receiving comparisons. -/
theorem wholeIso_pullback_transport {C D : Type*} [Category C] [Category D]
    (F : C ⥤ D) {P Q E : C} {P' Q' E' : D}
    (a : P ≅ E) (b : Q ≅ E) (e : E ≅ E) (d : F.obj E ≅ E') (e' : E' ≅ E')
    (cp : F.obj P ≅ P') (cq : F.obj Q ≅ Q') (a' : P' ≅ E') (b' : Q' ≅ E')
    (ha : a' = cp.symm ≪≫ F.mapIso a ≪≫ d)
    (hb : b' = cq.symm ≪≫ F.mapIso b ≪≫ d)
    (he : F.mapIso e ≪≫ d = d ≪≫ e') :
    cp.symm ≪≫ F.mapIso (a ≪≫ e ≪≫ b.symm) ≪≫ cq = a' ≪≫ e' ≪≫ b'.symm := by
  have hh := congrArg (fun x => x ≪≫ d.symm) he
  simp only [Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl] at hh
  rw [ha, hb, Functor.mapIso_trans, Functor.mapIso_trans, Functor.mapIso_symm,
    hh, Iso.trans_symm, Iso.trans_symm]
  simp only [Iso.trans_assoc, Iso.symm_symm_eq, Iso.self_symm_id_assoc,
    Iso.symm_self_id_assoc]

/-- A cocycle remains a whole Iso cocycle through the endpoint equality transports. -/
theorem wholeIso_transport_cocycle {C : Type*} [Category C]
    {P Q R S P' S' E : C} (a : P ≅ E) (b : Q ≅ E) (c : R ≅ E) (d : S ≅ E)
    (a' : P' ≅ E) (d' : S' ≅ E) (hm : Q ≅ R) (hs : P' ≅ P) (ht : S' ≅ S)
    (e₀₁ e₁₂ e₀₂ : E ≅ E) (hmid : hm ≪≫ c = b)
    (hsrc : hs ≪≫ a = a') (htgt : ht ≪≫ d = d') (he : e₀₁ ≪≫ e₁₂ = e₀₂) :
    (a ≪≫ e₀₁ ≪≫ b.symm) ≪≫ hm ≪≫ (c ≪≫ e₁₂ ≪≫ d.symm) =
      hs.symm ≪≫ (a' ≪≫ e₀₂ ≪≫ d'.symm) ≪≫ ht := by
  rw [← hmid, ← hsrc, ← htgt, Iso.trans_symm, Iso.trans_symm]
  simp only [Iso.trans_assoc, Iso.symm_self_id_assoc, Iso.self_symm_id_assoc]
  rw [← Iso.trans_assoc e₀₁ e₁₂, he]
  simp only [Iso.symm_self_id, Iso.trans_refl]

/-- The exact equality transport at one module object, with explicit endpoints. -/
def nativePullbackCongrObjIso {X Y : Scheme.{u}} {p q : Y ⟶ X} (h : p = q) (M : X.Modules) :
    (Scheme.Modules.pullback p).obj M ≅ (Scheme.Modules.pullback q).obj M :=
  eqToIso (congrArg (fun v => (Scheme.Modules.pullback v).obj M) h)

/-- This object transport equals pullbackCongr.app, including both maps. -/
theorem pullbackCongrObjIso_eq {X Y : Scheme.{u}} {p q : Y ⟶ X}
    (h : p = q) (M : X.Modules) :
    nativePullbackCongrObjIso h M = (Scheme.Modules.pullbackCongr h).app M := by
  subst q
  rfl

variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]
  {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- Equality of Scheme tests has exactly the pullbackCongr comparison. -/
theorem canonicalGraphSheafTestChangeIso_congr
    {X Y : Over (NaiveOrthogonal.Base (A := k))} (p q : Y ⟶ X) (h : p = q)
    (I : Type) [Fintype I] [DecidableEq I] :
    nativePullbackCongrObjIso (p := p.left) (q := q.left)
        (congrArg (fun v : Y ⟶ X => v.left) h)
        (pulledGraphSheaf (I := I) (NaiveOrthogonal.globalRing X) X.left.toSpecΓ) ≪≫
      canonicalGraphSheafTestChangeIso (I := I) q = canonicalGraphSheafTestChangeIso (I := I) p := by
  subst q
  simp only [nativePullbackCongrObjIso, eqToIso_refl, Iso.refl_trans]

/-- Pullback of the OLD whole chart-overlap transition along an arbitrary Scheme test. -/
def chartPulledGraphTransition (b c : Basis (I ⊕ J) k V)
    (X : Over (NaiveOrthogonal.Base (A := k))) (z : X ⟶ overlapObject (basisMatrix b c)) :
    (Scheme.Modules.pullback (z ≫ overlapInclusion (basisMatrix b c)).left).obj
        (chartGraphSheaf (k := k) (I := I) (J := J)) ≅
      (Scheme.Modules.pullback (z ≫ overlapSender (basisMatrix b c)).left).obj
        (chartGraphSheaf (k := k) (I := I) (J := J)) :=
  (Scheme.Modules.pullbackComp z.left (overlapInclusion (basisMatrix b c)).left).symm.app _ ≪≫
    (Scheme.Modules.pullback z.left).mapIso (chartOverlapGraphSheafIso b c) ≪≫
      (Scheme.Modules.pullbackComp z.left (overlapSender (basisMatrix b c)).left).app _

/-- The pulled arrow has the same whole receiving-test normal form. -/
theorem chartPulledGraphTransition_eq (b c : Basis (I ⊕ J) k V)
    (X : Over (NaiveOrthogonal.Base (A := k))) (z : X ⟶ overlapObject (basisMatrix b c)) :
    chartPulledGraphTransition b c X z =
      canonicalGraphSheafTestChangeIso (I := I) (z ≫ overlapInclusion (basisMatrix b c)) ≪≫
      overlapGraphSheafIso b c X z ≪≫
      (canonicalGraphSheafTestChangeIso (I := I) (z ≫ overlapSender (basisMatrix b c))).symm := by
  have he := overlapGraphSheafIso_testChange b c (overlapObject (basisMatrix b c)) (𝟙 _) z
  simp only [Category.comp_id] at he
  exact wholeIso_pullback_transport (Scheme.Modules.pullback z.left)
    (canonicalGraphSheafTestChangeIso (I := I) (overlapInclusion (basisMatrix b c)))
    (canonicalGraphSheafTestChangeIso (I := I) (overlapSender (basisMatrix b c)))
    (overlapGraphSheafIso b c (overlapObject (basisMatrix b c)) (𝟙 _))
    (canonicalGraphSheafTestChangeIso (I := I) z) (overlapGraphSheafIso b c X z)
    ((Scheme.Modules.pullbackComp z.left (overlapInclusion (basisMatrix b c)).left).app
      (chartGraphSheaf (k := k) (I := I) (J := J)))
    ((Scheme.Modules.pullbackComp z.left (overlapSender (basisMatrix b c)).left).app
      (chartGraphSheaf (k := k) (I := I) (J := J)))
    (canonicalGraphSheafTestChangeIso (I := I) (z ≫ overlapInclusion (basisMatrix b c)))
    (canonicalGraphSheafTestChangeIso (I := I) (z ≫ overlapSender (basisMatrix b c)))
    (canonicalGraphSheafTestChangeIso_comp _ _ _ (overlapInclusion (basisMatrix b c)) z I)
    (canonicalGraphSheafTestChangeIso_comp _ _ _ (overlapSender (basisMatrix b c)) z I) he

/-- Exact object transport between equal receiving chart maps. -/
def chartGraphPullbackCongr (X : Over (NaiveOrthogonal.Base (A := k)))
    {p q : X ⟶ object k I J} (h : p = q) :
    (Scheme.Modules.pullback p.left).obj (chartGraphSheaf (k := k) (I := I) (J := J)) ≅
      (Scheme.Modules.pullback q.left).obj (chartGraphSheaf (k := k) (I := I) (J := J)) :=
  nativePullbackCongrObjIso (p := p.left) (q := q.left)
    (congrArg (fun v : X ⟶ object k I J => v.left) h) _

/-- The same receiving comparisons retain the exact chart-object congruence. -/
theorem chartGraphPullbackCongr_testChange (X : Over (NaiveOrthogonal.Base (A := k)))
    {p q : X ⟶ object k I J} (h : p = q) :
    chartGraphPullbackCongr X h ≪≫ canonicalGraphSheafTestChangeIso (I := I) q =
      canonicalGraphSheafTestChangeIso (I := I) p :=
  canonicalGraphSheafTestChangeIso_congr p q h I

/-- The exact source endpoint equation on every test of the OLD triple. -/
theorem chartTriple_source (b c d : Basis (I ⊕ J) k V)
    (X : Over (NaiveOrthogonal.Base (A := k))) (z : X ⟶ basisTripleObject b c d) :
    (z ≫ basisTripleComposition b c d) ≫ overlapInclusion (basisMatrix b d) =
      (z ≫ pullback.fst _ _) ≫ overlapInclusion (basisMatrix b c) := by
  simpa only [Category.assoc] using congrArg (fun v => z ≫ v) (basisTripleComposition_source b c d)

/-- The exact middle endpoint equation is the OLD pullback condition. -/
theorem chartTriple_middle (b c d : Basis (I ⊕ J) k V)
    (X : Over (NaiveOrthogonal.Base (A := k))) (z : X ⟶ basisTripleObject b c d) :
    (z ≫ pullback.fst _ _) ≫ overlapSender (basisMatrix b c) =
      (z ≫ pullback.snd _ _) ≫ overlapInclusion (basisMatrix c d) := by
  simpa only [Category.assoc] using congrArg (fun v => z ≫ v)
    (pullback.condition (f := overlapSender (basisMatrix b c))
      (g := overlapInclusion (basisMatrix c d)))

/-- The exact target endpoint equation on every test of the OLD triple. -/
theorem chartTriple_target (b c d : Basis (I ⊕ J) k V)
    (X : Over (NaiveOrthogonal.Base (A := k))) (z : X ⟶ basisTripleObject b c d) :
    (z ≫ basisTripleComposition b c d) ≫ overlapSender (basisMatrix b d) =
      (z ≫ pullback.snd _ _) ≫ overlapSender (basisMatrix c d) := by
  simpa only [Category.assoc] using congrArg (fun v => z ≫ v) (basisTripleComposition_target b c d)

/-- Whole cocycle for the transported chart-pullback arrows, with all endpoint transports. -/
theorem chartPulledGraphTransition_cocycle (b c d : Basis (I ⊕ J) k V)
    (X : Over (NaiveOrthogonal.Base (A := k))) (z : X ⟶ basisTripleObject b c d) :
    chartPulledGraphTransition b c X (z ≫ pullback.fst _ _) ≪≫
      chartGraphPullbackCongr X (chartTriple_middle b c d X z) ≪≫
      chartPulledGraphTransition c d X (z ≫ pullback.snd _ _) =
    (chartGraphPullbackCongr X (chartTriple_source b c d X z)).symm ≪≫
      chartPulledGraphTransition b d X (z ≫ basisTripleComposition b c d) ≪≫
      chartGraphPullbackCongr X (chartTriple_target b c d X z) := by
  rw [chartPulledGraphTransition_eq, chartPulledGraphTransition_eq, chartPulledGraphTransition_eq]
  exact wholeIso_transport_cocycle
    (canonicalGraphSheafTestChangeIso (I := I)
      ((z ≫ pullback.fst _ _) ≫ overlapInclusion (basisMatrix b c)))
    (canonicalGraphSheafTestChangeIso (I := I)
      ((z ≫ pullback.fst _ _) ≫ overlapSender (basisMatrix b c)))
    (canonicalGraphSheafTestChangeIso (I := I)
      ((z ≫ pullback.snd _ _) ≫ overlapInclusion (basisMatrix c d)))
    (canonicalGraphSheafTestChangeIso (I := I)
      ((z ≫ pullback.snd _ _) ≫ overlapSender (basisMatrix c d)))
    (canonicalGraphSheafTestChangeIso (I := I)
      ((z ≫ basisTripleComposition b c d) ≫ overlapInclusion (basisMatrix b d)))
    (canonicalGraphSheafTestChangeIso (I := I)
      ((z ≫ basisTripleComposition b c d) ≫ overlapSender (basisMatrix b d))) _ _ _
    (overlapGraphSheafIso b c X (z ≫ pullback.fst _ _))
    (overlapGraphSheafIso c d X (z ≫ pullback.snd _ _))
    (overlapGraphSheafIso b d X (z ≫ basisTripleComposition b c d))
    (chartGraphPullbackCongr_testChange X (chartTriple_middle b c d X z))
    (chartGraphPullbackCongr_testChange X (chartTriple_source b c d X z))
    (chartGraphPullbackCongr_testChange X (chartTriple_target b c d X z))
    (overlapGraphSheafIso_cocycle b c X d z)

/-- Self-overlap gives exact equality transport, rather than an untyped identity replacement. -/
theorem chartPulledGraphTransition_self (b : Basis (I ⊕ J) k V)
    (X : Over (NaiveOrthogonal.Base (A := k))) (z : X ⟶ overlapObject (basisMatrix b b)) :
    chartPulledGraphTransition b b X z =
      chartGraphPullbackCongr X
        (congrArg (fun v => z ≫ v) (basisSelfOverlap_sender b).symm) := by
  have h : z ≫ overlapInclusion (basisMatrix b b) = z ≫ overlapSender (basisMatrix b b) :=
    congrArg (fun v => z ≫ v) (basisSelfOverlap_sender b).symm
  have he := congrArg (fun v => v ≪≫
    (canonicalGraphSheafTestChangeIso (I := I) (z ≫ overlapSender (basisMatrix b b))).symm)
    (chartGraphPullbackCongr_testChange X h)
  simp only [Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl] at he
  rw [chartPulledGraphTransition_eq, overlapGraphSheafIso_self, Iso.refl_trans]
  exact he.symm

/-- Equality of Scheme tests also retains the same whole carrier comparison. -/
theorem canonicalCarrierSheafTestChangeIso_congr
    {X Y : Over (NaiveOrthogonal.Base (A := k))} (p q : Y ⟶ X) (h : p = q) :
    nativePullbackCongrObjIso (p := p.left) (q := q.left)
        (congrArg (fun v : Y ⟶ X => v.left) h)
        (pulledCarrierSheaf (k := k) (V := V) (NaiveOrthogonal.globalRing X) X.left.toSpecΓ) ≪≫
      canonicalCarrierSheafTestChangeIso (V := V) q = canonicalCarrierSheafTestChangeIso (V := V) p := by
  subst q
  simp only [nativePullbackCongrObjIso, eqToIso_refl, Iso.refl_trans]

/-- Pullback of the OLD whole ambient chart transition. -/
def chartPulledCarrierTransition (b c : Basis (I ⊕ J) k V)
    (X : Over (NaiveOrthogonal.Base (A := k))) (z : X ⟶ overlapObject (basisMatrix b c)) :
    (Scheme.Modules.pullback (z ≫ overlapInclusion (basisMatrix b c)).left).obj
        (chartCarrierSheaf (k := k) (V := V) (I := I) (J := J)) ≅
      (Scheme.Modules.pullback (z ≫ overlapSender (basisMatrix b c)).left).obj
        (chartCarrierSheaf (k := k) (V := V) (I := I) (J := J)) :=
  (Scheme.Modules.pullbackComp z.left (overlapInclusion (basisMatrix b c)).left).symm.app _ ≪≫
    (Scheme.Modules.pullback z.left).mapIso (chartOverlapCarrierSheafIso b c) ≪≫
      (Scheme.Modules.pullbackComp z.left (overlapSender (basisMatrix b c)).left).app _

/-- The pulled ambient arrow normalizes through the same whole receiving carrier. -/
theorem chartPulledCarrierTransition_eq (b c : Basis (I ⊕ J) k V)
    (X : Over (NaiveOrthogonal.Base (A := k))) (z : X ⟶ overlapObject (basisMatrix b c)) :
    chartPulledCarrierTransition b c X z =
      canonicalCarrierSheafTestChangeIso (V := V) (z ≫ overlapInclusion (basisMatrix b c)) ≪≫
      (canonicalCarrierSheafTestChangeIso (V := V) (z ≫ overlapSender (basisMatrix b c))).symm := by
  have he := wholeIso_pullback_transport (Scheme.Modules.pullback z.left)
    (canonicalCarrierSheafTestChangeIso (V := V) (overlapInclusion (basisMatrix b c)))
    (canonicalCarrierSheafTestChangeIso (V := V) (overlapSender (basisMatrix b c)))
    (Iso.refl _) (canonicalCarrierSheafTestChangeIso (V := V) z) (Iso.refl _)
    ((Scheme.Modules.pullbackComp z.left (overlapInclusion (basisMatrix b c)).left).app
      (chartCarrierSheaf (k := k) (V := V) (I := I) (J := J)))
    ((Scheme.Modules.pullbackComp z.left (overlapSender (basisMatrix b c)).left).app
      (chartCarrierSheaf (k := k) (V := V) (I := I) (J := J)))
    (canonicalCarrierSheafTestChangeIso (V := V) (z ≫ overlapInclusion (basisMatrix b c)))
    (canonicalCarrierSheafTestChangeIso (V := V) (z ≫ overlapSender (basisMatrix b c)))
    (canonicalCarrierSheafTestChangeIso_comp _ _ _ (overlapInclusion (basisMatrix b c)) z)
    (canonicalCarrierSheafTestChangeIso_comp _ _ _ (overlapSender (basisMatrix b c)) z)
    (by simp only [Functor.mapIso_refl, Iso.refl_trans, Iso.trans_refl])
  simp only [Iso.refl_trans] at he
  exact he

/-- Exact equality transport between the two ambient chart pullbacks. -/
def chartCarrierPullbackCongr (X : Over (NaiveOrthogonal.Base (A := k)))
    {p q : X ⟶ object k I J} (h : p = q) :
    (Scheme.Modules.pullback p.left).obj (chartCarrierSheaf (k := k) (V := V) (I := I) (J := J)) ≅
      (Scheme.Modules.pullback q.left).obj (chartCarrierSheaf (k := k) (V := V) (I := I) (J := J)) :=
  nativePullbackCongrObjIso (p := p.left) (q := q.left)
    (congrArg (fun v : X ⟶ object k I J => v.left) h) _

/-- The receiving whole-carrier comparison fixes that exact endpoint transport. -/
theorem chartCarrierPullbackCongr_testChange (X : Over (NaiveOrthogonal.Base (A := k)))
    {p q : X ⟶ object k I J} (h : p = q) :
    chartCarrierPullbackCongr (V := V) X h ≪≫ canonicalCarrierSheafTestChangeIso (V := V) q =
      canonicalCarrierSheafTestChangeIso (V := V) p :=
  canonicalCarrierSheafTestChangeIso_congr p q h

/-- Whole ambient cocycle for the transported chart arrows. -/
theorem chartPulledCarrierTransition_cocycle (b c d : Basis (I ⊕ J) k V)
    (X : Over (NaiveOrthogonal.Base (A := k))) (z : X ⟶ basisTripleObject b c d) :
    chartPulledCarrierTransition b c X (z ≫ pullback.fst _ _) ≪≫
      chartCarrierPullbackCongr (V := V) X (chartTriple_middle b c d X z) ≪≫
      chartPulledCarrierTransition c d X (z ≫ pullback.snd _ _) =
    (chartCarrierPullbackCongr (V := V) X (chartTriple_source b c d X z)).symm ≪≫
      chartPulledCarrierTransition b d X (z ≫ basisTripleComposition b c d) ≪≫
      chartCarrierPullbackCongr (V := V) X (chartTriple_target b c d X z) := by
  rw [chartPulledCarrierTransition_eq, chartPulledCarrierTransition_eq, chartPulledCarrierTransition_eq]
  have he := wholeIso_transport_cocycle
    (canonicalCarrierSheafTestChangeIso (V := V)
      ((z ≫ pullback.fst _ _) ≫ overlapInclusion (basisMatrix b c)))
    (canonicalCarrierSheafTestChangeIso (V := V)
      ((z ≫ pullback.fst _ _) ≫ overlapSender (basisMatrix b c)))
    (canonicalCarrierSheafTestChangeIso (V := V)
      ((z ≫ pullback.snd _ _) ≫ overlapInclusion (basisMatrix c d)))
    (canonicalCarrierSheafTestChangeIso (V := V)
      ((z ≫ pullback.snd _ _) ≫ overlapSender (basisMatrix c d)))
    (canonicalCarrierSheafTestChangeIso (V := V)
      ((z ≫ basisTripleComposition b c d) ≫ overlapInclusion (basisMatrix b d)))
    (canonicalCarrierSheafTestChangeIso (V := V)
      ((z ≫ basisTripleComposition b c d) ≫ overlapSender (basisMatrix b d))) _ _ _
    (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (chartCarrierPullbackCongr_testChange (V := V) X (chartTriple_middle b c d X z))
    (chartCarrierPullbackCongr_testChange (V := V) X (chartTriple_source b c d X z))
    (chartCarrierPullbackCongr_testChange (V := V) X (chartTriple_target b c d X z))
    (Iso.refl_trans _)
  simpa only [Iso.refl_trans] using he

/-- The whole ambient self-transition is exactly the endpoint equality transport. -/
theorem chartPulledCarrierTransition_self (b : Basis (I ⊕ J) k V)
    (X : Over (NaiveOrthogonal.Base (A := k))) (z : X ⟶ overlapObject (basisMatrix b b)) :
    chartPulledCarrierTransition b b X z =
      chartCarrierPullbackCongr (V := V) X
        (congrArg (fun v => z ≫ v) (basisSelfOverlap_sender b).symm) := by
  have h : z ≫ overlapInclusion (basisMatrix b b) = z ≫ overlapSender (basisMatrix b b) :=
    congrArg (fun v => z ≫ v) (basisSelfOverlap_sender b).symm
  have he := congrArg (fun v => v ≪≫
    (canonicalCarrierSheafTestChangeIso (V := V) (z ≫ overlapSender (basisMatrix b b))).symm)
    (chartCarrierPullbackCongr_testChange (V := V) X h)
  simp only [Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl] at he
  rw [chartPulledCarrierTransition_eq]
  exact he.symm

/-- Both pulled chart-source and carrier arrows retain the whole inclusion triangle. -/
theorem chartPulledGraphTransition_hom_inclusion (b c : Basis (I ⊕ J) k V)
    (X : Over (NaiveOrthogonal.Base (A := k))) (z : X ⟶ overlapObject (basisMatrix b c)) :
    (Scheme.Modules.pullback (z ≫ overlapInclusion (basisMatrix b c)).left).map
        (chartGraphSheafInclusion b) ≫ (chartPulledCarrierTransition b c X z).hom =
      (chartPulledGraphTransition b c X z).hom ≫
        (Scheme.Modules.pullback (z ≫ overlapSender (basisMatrix b c)).left).map
          (chartGraphSheafInclusion c) := by
  have hi := canonicalGraphSheafTestChange_inclusion (z ≫ overlapInclusion (basisMatrix b c)) b (𝟙 _)
  have hj := canonicalGraphSheafTestChange_inclusion (z ≫ overlapSender (basisMatrix b c)) c (𝟙 _)
  have he := overlapGraphSheafIso_hom_inclusion b c X z
  simp only [Category.comp_id] at hi hj
  rw [chartPulledCarrierTransition_eq, chartPulledGraphTransition_eq]
  exact wholeSubobjectIso_transport _ _ _ _ _ _ _ _ _ hi hj he

/-- The inverse pulled chart arrows retain their whole inclusion triangle. -/
theorem chartPulledGraphTransition_inv_inclusion (b c : Basis (I ⊕ J) k V)
    (X : Over (NaiveOrthogonal.Base (A := k))) (z : X ⟶ overlapObject (basisMatrix b c)) :
    (Scheme.Modules.pullback (z ≫ overlapSender (basisMatrix b c)).left).map
        (chartGraphSheafInclusion c) ≫ (chartPulledCarrierTransition b c X z).inv =
      (chartPulledGraphTransition b c X z).inv ≫
        (Scheme.Modules.pullback (z ≫ overlapInclusion (basisMatrix b c)).left).map
          (chartGraphSheafInclusion b) := by
  have hi := canonicalGraphSheafTestChange_inclusion (z ≫ overlapInclusion (basisMatrix b c)) b (𝟙 _)
  have hj := canonicalGraphSheafTestChange_inclusion (z ≫ overlapSender (basisMatrix b c)) c (𝟙 _)
  have he := overlapGraphSheafIso_inv_inclusion b c X z
  simp only [Category.comp_id] at hi hj
  rw [chartPulledCarrierTransition_eq, chartPulledGraphTransition_eq]
  simpa only [chartGraphSheafInclusion, chartGraphSheaf, chartCarrierSheaf,
    Iso.trans_inv, Iso.symm_inv, Iso.trans_hom, Iso.symm_hom, Category.assoc] using
    wholeSubobjectIso_transport _ _ (overlapGraphSheafIso b c X z).symm _ _ _ _ _ _ hj hi he

/-- Exact first endpoint equation on the same-chart intersection. -/
theorem chartIntersection_source (b c d : Basis (I ⊕ J) k V)
    (X : Over (NaiveOrthogonal.Base (A := k))) (z : X ⟶ basisIntersectionObject b c d) :
    (z ≫ pullback.snd _ _) ≫ overlapInclusion (basisMatrix b d) =
      (z ≫ pullback.fst _ _) ≫ overlapInclusion (basisMatrix b c) := by
  simpa only [Category.assoc] using congrArg (fun v => z ≫ v)
    (pullback.condition (f := overlapInclusion (basisMatrix b c))
      (g := overlapInclusion (basisMatrix b d))).symm

/-- Exact middle endpoint equation from the OLD whole intersection-next arrow. -/
theorem chartIntersection_middle (b c d : Basis (I ⊕ J) k V)
    (X : Over (NaiveOrthogonal.Base (A := k))) (z : X ⟶ basisIntersectionObject b c d) :
    (z ≫ pullback.fst _ _) ≫ overlapSender (basisMatrix b c) =
      (z ≫ basisIntersectionNext b c d) ≫ overlapInclusion (basisMatrix c d) := by
  simpa only [Category.assoc] using congrArg (fun v => z ≫ v) (basisIntersectionNext_source b c d).symm

/-- Exact final endpoint equation on the same old chart intersection. -/
theorem chartIntersection_target (b c d : Basis (I ⊕ J) k V)
    (X : Over (NaiveOrthogonal.Base (A := k))) (z : X ⟶ basisIntersectionObject b c d) :
    (z ≫ pullback.snd _ _) ≫ overlapSender (basisMatrix b d) =
      (z ≫ basisIntersectionNext b c d) ≫ overlapSender (basisMatrix c d) := by
  simpa only [Category.assoc] using congrArg (fun v => z ≫ v) (basisIntersectionNext_target b c d).symm

/-- The OLD whole receiving transition cocycle on its same intersection. -/
theorem overlapGraphSheafIso_intersection_cocycle (b c d : Basis (I ⊕ J) k V)
    (X : Over (NaiveOrthogonal.Base (A := k))) (z : X ⟶ basisIntersectionObject b c d) :
    overlapGraphSheafIso b c X (z ≫ pullback.fst _ _) ≪≫
      overlapGraphSheafIso c d X (z ≫ basisIntersectionNext b c d) =
      overlapGraphSheafIso b d X (z ≫ pullback.snd _ _) := by
  have he := overlapGraphSheafIso_cocycle b c X d (z ≫ basisIntersectionToTriple b c d)
  simpa only [Category.assoc, basisIntersectionToTriple_fst, basisIntersectionToTriple_snd,
    basisIntersectionToTriple_composition] using he

/-- Whole cocycle for the transported chart-pullback arrows, on the same chart intersection. -/
theorem chartPulledGraphTransition_intersection_cocycle (b c d : Basis (I ⊕ J) k V)
    (X : Over (NaiveOrthogonal.Base (A := k))) (z : X ⟶ basisIntersectionObject b c d) :
    chartPulledGraphTransition b c X (z ≫ pullback.fst _ _) ≪≫
      chartGraphPullbackCongr X (chartIntersection_middle b c d X z) ≪≫
      chartPulledGraphTransition c d X (z ≫ basisIntersectionNext b c d) =
    (chartGraphPullbackCongr X (chartIntersection_source b c d X z)).symm ≪≫
      chartPulledGraphTransition b d X (z ≫ pullback.snd _ _) ≪≫
      chartGraphPullbackCongr X (chartIntersection_target b c d X z) := by
  rw [chartPulledGraphTransition_eq, chartPulledGraphTransition_eq, chartPulledGraphTransition_eq]
  exact wholeIso_transport_cocycle
    (canonicalGraphSheafTestChangeIso (I := I)
      ((z ≫ pullback.fst _ _) ≫ overlapInclusion (basisMatrix b c)))
    (canonicalGraphSheafTestChangeIso (I := I)
      ((z ≫ pullback.fst _ _) ≫ overlapSender (basisMatrix b c)))
    (canonicalGraphSheafTestChangeIso (I := I)
      ((z ≫ basisIntersectionNext b c d) ≫ overlapInclusion (basisMatrix c d)))
    (canonicalGraphSheafTestChangeIso (I := I)
      ((z ≫ basisIntersectionNext b c d) ≫ overlapSender (basisMatrix c d)))
    (canonicalGraphSheafTestChangeIso (I := I)
      ((z ≫ pullback.snd _ _) ≫ overlapInclusion (basisMatrix b d)))
    (canonicalGraphSheafTestChangeIso (I := I)
      ((z ≫ pullback.snd _ _) ≫ overlapSender (basisMatrix b d))) _ _ _
    (overlapGraphSheafIso b c X (z ≫ pullback.fst _ _))
    (overlapGraphSheafIso c d X (z ≫ basisIntersectionNext b c d))
    (overlapGraphSheafIso b d X (z ≫ pullback.snd _ _))
    (chartGraphPullbackCongr_testChange X (chartIntersection_middle b c d X z))
    (chartGraphPullbackCongr_testChange X (chartIntersection_source b c d X z))
    (chartGraphPullbackCongr_testChange X (chartIntersection_target b c d X z))
    (overlapGraphSheafIso_intersection_cocycle b c d X z)


/-- Whole ambient cocycle on the same chart intersection. -/
theorem chartPulledCarrierTransition_intersection_cocycle (b c d : Basis (I ⊕ J) k V)
    (X : Over (NaiveOrthogonal.Base (A := k))) (z : X ⟶ basisIntersectionObject b c d) :
    chartPulledCarrierTransition b c X (z ≫ pullback.fst _ _) ≪≫
      chartCarrierPullbackCongr (V := V) X (chartIntersection_middle b c d X z) ≪≫
      chartPulledCarrierTransition c d X (z ≫ basisIntersectionNext b c d) =
    (chartCarrierPullbackCongr (V := V) X (chartIntersection_source b c d X z)).symm ≪≫
      chartPulledCarrierTransition b d X (z ≫ pullback.snd _ _) ≪≫
      chartCarrierPullbackCongr (V := V) X (chartIntersection_target b c d X z) := by
  rw [chartPulledCarrierTransition_eq, chartPulledCarrierTransition_eq, chartPulledCarrierTransition_eq]
  have he := wholeIso_transport_cocycle
    (canonicalCarrierSheafTestChangeIso (V := V)
      ((z ≫ pullback.fst _ _) ≫ overlapInclusion (basisMatrix b c)))
    (canonicalCarrierSheafTestChangeIso (V := V)
      ((z ≫ pullback.fst _ _) ≫ overlapSender (basisMatrix b c)))
    (canonicalCarrierSheafTestChangeIso (V := V)
      ((z ≫ basisIntersectionNext b c d) ≫ overlapInclusion (basisMatrix c d)))
    (canonicalCarrierSheafTestChangeIso (V := V)
      ((z ≫ basisIntersectionNext b c d) ≫ overlapSender (basisMatrix c d)))
    (canonicalCarrierSheafTestChangeIso (V := V)
      ((z ≫ pullback.snd _ _) ≫ overlapInclusion (basisMatrix b d)))
    (canonicalCarrierSheafTestChangeIso (V := V)
      ((z ≫ pullback.snd _ _) ≫ overlapSender (basisMatrix b d))) _ _ _
    (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (chartCarrierPullbackCongr_testChange (V := V) X (chartIntersection_middle b c d X z))
    (chartCarrierPullbackCongr_testChange (V := V) X (chartIntersection_source b c d X z))
    (chartCarrierPullbackCongr_testChange (V := V) X (chartIntersection_target b c d X z))
    (Iso.refl_trans _)
  simpa only [Iso.refl_trans] using he



end LocalDensityMass.SubspaceGraphChart
