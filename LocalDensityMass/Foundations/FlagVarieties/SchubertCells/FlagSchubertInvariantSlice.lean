import LocalDensityMass.Foundations.FlagVarieties.SchubertCells.FlagSchubertReceiverOrder
import LocalDensityMass.Foundations.FlagVarieties.SchubertCells.FlagSchubertStability

/-! First nonempty whole filtration intersection in same closed orbit.
No source or receiver is reduced. Rational stability is the LOCAL7782 formulation. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module TensorProduct
open MonoidalCategory CartesianMonoidalCategory Topology TopologicalSpace
open scoped BigOperators TensorProduct
universe u
namespace LocalDensityMass.FirstClosedSlice
attribute [local instance] Over.cartesianMonoidalCategory

/-- An empty pullback means the entire images are disjoint. -/
theorem disjoint_of_empty {B : Scheme.{u}} {X Y Z : Over B} (f : X ⟶ Z) (g : Y ⟶ Z)
    [IsEmpty (pullback f g).left] : Disjoint (Set.range f.left) (Set.range g.left) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨x,rfl⟩ ⟨y,hy⟩
  obtain ⟨z,_,_⟩ := Scheme.exists_preimage_of_isPullback
    ((IsPullback.of_hasPullback f g).map (Over.forget B)) x y hy.symm
  change (pullback f g).left at z
  exact isEmptyElim z

/-- The first nonempty intersection has an empty preceding intersection, including all earlier stages. -/
theorem first_step (T : ℕ → Type u) (M : ℕ) (h0 : IsEmpty (T 0)) (hM : Nonempty (T M)) :
    ∃ k < M, Nonempty (T (k+1)) ∧ ∀ j ≤ k, IsEmpty (T j) := by
  classical
  let h : ∃ j, Nonempty (T j) := ⟨M,hM⟩
  have hb : Nat.find h ≤ M := Nat.find_min' h hM
  have hp : 0 < Nat.find h := by
    by_contra hn
    have he : Nat.find h = 0 := by omega
    have hz := Nat.find_spec h
    rw [he] at hz
    exact h0.false (Classical.choice hz)
  refine ⟨Nat.find h-1,by omega,?_,?_⟩
  · simpa only [Nat.sub_add_cancel hp] using Nat.find_spec h
  · intro j hj
    exact not_nonempty_iff.mp (Nat.find_min h (by omega))

/-- Minimality factors the whole next intersection into its affine open stratum.
Closedness uses the closed map and separatedness of an open immersion. -/
theorem affine_intersection {B : Scheme.{u}} {O Y P W Z : Over B}
    (i : O ⟶ Z) [IsClosedImmersion i.left] (f : Y ⟶ Z) (g : P ⟶ Z)
    (u : W ⟶ Z) [IsOpenImmersion u.left]
    (hu : Set.range u.left = (Set.range g.left)ᶜ)
    [IsEmpty (pullback i g).left] [IsAffine (pullback f u).left] :
    ∃ c : pullback i f ⟶ pullback f u,
      c ≫ pullback.fst f u = pullback.snd i f ∧ IsClosedImmersion c.left ∧
        IsAffine (pullback i f).left := by
  let a : pullback i f ⟶ Z := pullback.fst i f ≫ i
  have ha : a = pullback.snd i f ≫ f := pullback.condition
  have hsub : Set.range a.left ⊆ Set.range u.left := by
    rw [hu]
    rintro _ ⟨x,rfl⟩ hx
    exact Set.disjoint_left.mp (disjoint_of_empty i g) ⟨(pullback.fst i f).left x,rfl⟩ hx
  let l : pullback i f ⟶ W := Over.homMk (IsOpenImmersion.lift u.left a.left hsub) (by
    rw [← u.w,← Category.assoc,IsOpenImmersion.lift_fac]
    exact a.w)
  have hl : l ≫ u = a := Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)
  let c : pullback i f ⟶ pullback f u := pullback.lift (pullback.snd i f) l (ha.symm.trans hl.symm)
  have hc : c ≫ pullback.fst f u = pullback.snd i f := pullback.lift_fst _ _ _
  have hclosed : IsClosedImmersion (pullback.snd i f).left :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion)
      ((IsPullback.of_hasPullback i f).map (Over.forget B)) (show IsClosedImmersion i.left from inferInstance)
  have hopen : IsOpenImmersion (pullback.fst f u).left :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion)
      ((IsPullback.of_hasPullback f u).map (Over.forget B)).flip (show IsOpenImmersion u.left from inferInstance)
  have hcomp : IsClosedImmersion (c.left ≫ (pullback.fst f u).left) := by
    change IsClosedImmersion (c ≫ pullback.fst f u).left
    rw [hc]
    exact hclosed
  have hcclosed : IsClosedImmersion c.left := IsClosedImmersion.of_comp c.left (pullback.fst f u).left
  have hca : IsAffine (pullback i f).left := isAffine_of_isAffineHom c.left
  exact ⟨c,hc,hcclosed,hca⟩
end LocalDensityMass.FirstClosedSlice

namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
attribute [local instance] graphChartCentralQGroup graphChartCentralQAffine graphChartCentralQFT
variable (K : Type u) [Field K] [Algebra κ K] [IsAlgClosed K]
attribute [local instance] graphChartFieldQGroup graphChartFieldQAffine graphChartFieldQFT
open SubspaceGraphChart SchubertChartIndex
attribute [local instance] ambientConnectedGroup quotientFieldAmbientConnectedInclusion_group
  quotientFieldFlagStabilizerConnectedGroup
variable (s : List (Submodule K (L.quotientFieldBorelLineIndex D m hm K → K)))
  {N : ℕ} (e : Basis (Fin N) K (L.quotientFieldBorelLineIndex D m hm K → K))


local notation "ri" => (fun v : Equiv.Perm (Fin N) => L.quotientFieldFlagSchubertInclusion D m hm K s (prefixReferences e)
  (fun ia => finrank K (s.get (Prod.fst ia))-SchubertPivot.rankCount v (Fin.val (Prod.snd ia)) (finrank K (s.get (Prod.fst ia)))+1))
local notation "recv" => (fun v : Equiv.Perm (Fin N) => L.quotientFieldFlagSchubertReceiver D m hm K s (prefixReferences e)
  (fun ia => finrank K (s.get (Prod.fst ia))-SchubertPivot.rankCount v (Fin.val (Prod.snd ia)) (finrank K (s.get (Prod.fst ia)))+1))
local notation "ui" => L.quotientFieldSchubertUnionInclusion D m hm K s e
local notation "uid" => L.quotientFieldSchubertUnionIdeal D m hm K s e


local notation "kTest" => NaiveOrthogonal.affineTest (A := K) K
local notation "SpecPoint" => 𝟙_ (Over (NaiveOrthogonal.Base (A := K)))
local notation "ci" => (fun v : Equiv.Perm (Fin N) => L.quotientFieldSchubertCellInclusion D m hm K e v s)


/-- Whole finite unions provide the finite-type geometry internally. -/
theorem quotientFieldSchubertUnion_locallyFiniteType (E : Finset (Equiv.Perm (Fin N))) :
    LocallyOfFiniteType (L.quotientFieldSchubertUnion D m hm K s e E).hom := by
  have := L.quotientFieldSchubertUnionInclusion_closed D m hm K s e E
  have := L.quotientFieldFiniteFlag_locallyFiniteType D m hm K s
  rw [← Over.w (ui E)]
  infer_instance

/-- Same Borel preserves unique rational lifts to whole finite unions.
Only rational maps are asserted. No joint nilpotent-family action is constructed. -/
theorem quotientFieldBorelSchubertUnion_rational_stable
    (he : ∀ a : Fin (N+1), SchubertPrefix.space e a.val ∈ L.quotientFieldBorelChevalleyFlag D m hm K)
    (E : Finset (Equiv.Perm (Fin N)))
    (b : kTest ⟶ (L.quotientFieldBorel D m hm K).object)
    (x : kTest ⟶ L.quotientFieldSchubertUnion D m hm K s e E) :
    ∃! z : kTest ⟶ L.quotientFieldSchubertUnion D m hm K s e E,
      z ≫ ui E = lift (b ≫ (L.quotientFieldBorel D m hm K).inclusion) (x ≫ ui E) ≫
        L.quotientFieldFiniteFlagTransform D m hm K s false := by
  have := L.quotientFieldFiniteFlag_locallyFiniteType D m hm K s
  have := L.quotientFieldSchubertUnion_locallyFiniteType D m hm K s e E
  have := L.quotientFieldSchubertUnionInclusion_closed D m hm K s e E
  have hx : (x ≫ ui E).left (IsLocalRing.closedPoint K) ∈ Set.range (ui E).left :=
    ⟨x.left (IsLocalRing.closedPoint K),rfl⟩
  rw [L.quotientFieldSchubertUnion_range] at hx
  obtain ⟨v,hv⟩ := Set.mem_iUnion.mp hx
  obtain ⟨hve,hxv⟩ := Set.mem_iUnion.mp hv
  have := L.quotientFieldSchubertReceiver_locallyFiniteType D m hm K s e v
  have := L.quotientFieldFlagSchubertInclusion_closed D m hm K s (prefixReferences e)
    (fun ia => finrank K (s.get ia.1)-SchubertPivot.rankCount v ia.2.val (finrank K (s.get ia.1))+1)
  obtain ⟨y,hy,_⟩ := ClosedPoints.immersion_point_lift (ri v) (x ≫ ui E) hxv
  have hR : ∀ U ∈ prefixReferences e, U ∈ L.quotientFieldBorelChevalleyFlag D m hm K := by
    intro U hU
    obtain ⟨a,rfl⟩ := List.mem_ofFn.mp hU
    exact he a
  obtain ⟨z,hz,_⟩ := L.quotientFieldBorelSchubert_rational_stable D m hm K s
    (prefixReferences e) hR _ b y
  let t := lift (b ≫ (L.quotientFieldBorel D m hm K).inclusion) (x ≫ ui E) ≫
    L.quotientFieldFiniteFlagTransform D m hm K s false
  have ht : z ≫ ri v = t := by rw [hy] at hz; exact hz
  apply ClosedPoints.immersion_point_lift (ui E) t
  rw [L.quotientFieldSchubertUnion_range]
  exact Set.mem_iUnion.mpr ⟨v,Set.mem_iUnion.mpr ⟨hve,z.left (IsLocalRing.closedPoint K),
    congrArg (fun a => a.left (IsLocalRing.closedPoint K)) ht⟩⟩

variable (hs : s.Pairwise (· ≤ ·))
  (hc : ∀ j : Fin N, ∃ t : Fin s.length, finrank K (s.get t) = j.val+1)
include hs hc

/-- The finite cell filtration constructs a first nonempty affine closed intersection. -/
theorem quotientFieldSchubert_first_affine_intersection
    (O : Over (NaiveOrthogonal.Base (A := K))) [Nonempty O.left]
    (i : O ⟶ L.quotientFieldFiniteFlagSpace D m hm K s) [IsClosedImmersion i.left] :
    ∃ k < Fintype.card (Equiv.Perm (Fin N)),
      Nonempty (pullback i (ui (SchubertPivot.rankInitialLabels (k+1)))).left ∧
      (∀ j ≤ k, IsEmpty (pullback i (ui (SchubertPivot.rankInitialLabels j))).left) ∧
      IsAffine (pullback i (ui (SchubertPivot.rankInitialLabels (k+1)))).left ∧
      IsClosedImmersion (pullback.fst i (ui (SchubertPivot.rankInitialLabels (k+1)))).left := by
  let M := Fintype.card (Equiv.Perm (Fin N))
  let T : ℕ → Type u := fun j : ℕ => (pullback i (ui (SchubertPivot.rankInitialLabels j))).left
  have h0 : IsEmpty (T 0) := by
    have hU : IsEmpty (L.quotientFieldSchubertUnion D m hm K s e (SchubertPivot.rankInitialLabels 0)).left := by
      rw [SchubertPivot.rankInitialLabels_zero]
      exact L.quotientFieldSchubertUnion_empty D m hm K s e
    exact ⟨fun z => hU.false ((pullback.snd i (ui (SchubertPivot.rankInitialLabels 0))).left z)⟩
  have hM : Nonempty (T M) := by
    let a := L.quotientFieldSchubertInitialUnionTopIso D m hm K s e
    let x : O.left := Classical.choice inferInstance
    let y := a.inv.left (i.left x)
    have hy : i.left x = (ui (SchubertPivot.rankInitialLabels M)).left y :=
      (congrArg (fun f => f.left (i.left x)) a.inv_hom_id).symm
    obtain ⟨z,_,_⟩ := Scheme.exists_preimage_of_isPullback
      ((IsPullback.of_hasPullback i (ui (SchubertPivot.rankInitialLabels M))).map (Over.forget _)) x y hy
    exact ⟨z⟩
  obtain ⟨k,hk,hn,hempty⟩ := FirstClosedSlice.first_step T M h0 hM
  have : IsEmpty (pullback i (ui (SchubertPivot.rankInitialLabels k))).left := hempty k le_rfl
  have := L.quotientFieldSchubertUnionComplementInclusion_open D m hm K s e (SchubertPivot.rankInitialLabels k)
  have := L.quotientFieldSchubertInitialStratum_affine D m hm K s e hs hc k hk
  obtain ⟨_,_,_,ha⟩ := FirstClosedSlice.affine_intersection i
    (ui (SchubertPivot.rankInitialLabels (k+1))) (ui (SchubertPivot.rankInitialLabels k))
    (L.quotientFieldSchubertUnionComplementInclusion D m hm K s e (SchubertPivot.rankInitialLabels k))
    (L.quotientFieldSchubertUnionComplement_range D m hm K s e _)
  have hcl := L.quotientFieldSchubertUnionInclusion_closed D m hm K s e (SchubertPivot.rankInitialLabels (k+1))
  have hclosed : IsClosedImmersion (pullback.fst i (ui (SchubertPivot.rankInitialLabels (k+1)))).left :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion)
      ((IsPullback.of_hasPullback i (ui (SchubertPivot.rankInitialLabels (k+1)))).map (Over.forget _)).flip hcl
  exact ⟨k,hk,hn,hempty,ha,hclosed⟩

omit hs hc
variable (bs : ∀ t : Fin s.length, L.quotientFieldGraphInputBasis D m hm K (s.get t))

/-- Every test retains the Borel action and flag inclusion triangle. -/
theorem quotientFieldBorelFlagOrbitAction_triangle
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint))
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (b : X ⟶ (L.quotientFieldBorel D m hm K).object)
    (x : X ⟶ L.quotientFieldFlagOrbitScheme D m hm K s bs q) :
    (lift b x ≫ L.quotientFieldBorelFlagOrbitAction D m hm K s bs q) ≫
      L.quotientFieldFlagOrbitSchemeInclusion D m hm K s bs q =
    lift (b ≫ (L.quotientFieldBorel D m hm K).inclusion)
      (x ≫ L.quotientFieldFlagOrbitSchemeInclusion D m hm K s bs q) ≫
        L.quotientFieldFiniteFlagTransform D m hm K s false := by
  rw [L.quotientFieldBorelFlagOrbitAction_tests,Category.assoc,
    L.quotientFieldFlagOrbitAction_inclusion]
  simp only [comp_lift_assoc,lift_fst_assoc,lift_snd_assoc]
  exact congrArg (fun z => lift z (x ≫ L.quotientFieldFlagOrbitSchemeInclusion D m hm K s bs q) ≫
    L.quotientFieldFiniteFlagTransform D m hm K s false)
    ((Category.assoc b (L.quotientFieldBorelInAmbientConnected D m hm K).inclusion
      (L.quotientFieldAmbientConnectedInclusion D m hm K)).trans
        (congrArg (fun z => b ≫ z) (L.quotientFieldBorelInAmbientConnected_triangle D m hm K)))

/-- An orbit/union intersection has a unique rational output under same Borel.
This supplies the precise rational containment used by LOCAL7782. -/
theorem quotientFieldBorelSchubertIntersection_rational_stable
    (he : ∀ a : Fin (N+1), SchubertPrefix.space e a.val ∈ L.quotientFieldBorelChevalleyFlag D m hm K)
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint))
    (E : Finset (Equiv.Perm (Fin N)))
    (b : SpecPoint ⟶ (L.quotientFieldBorel D m hm K).object)
    (x : SpecPoint ⟶ pullback (L.quotientFieldFlagOrbitSchemeInclusion D m hm K s bs q) (ui E)) :
    ∃! z : SpecPoint ⟶ pullback (L.quotientFieldFlagOrbitSchemeInclusion D m hm K s bs q) (ui E),
      z ≫ pullback.fst _ _ =
        lift b (x ≫ pullback.fst _ _) ≫ L.quotientFieldBorelFlagOrbitAction D m hm K s bs q := by
  let i := L.quotientFieldFlagOrbitSchemeInclusion D m hm K s bs q
  let p : pullback i (ui E) ⟶ L.quotientFieldFlagOrbitScheme D m hm K s bs q := pullback.fst _ _
  let r : pullback i (ui E) ⟶ L.quotientFieldSchubertUnion D m hm K s e E := pullback.snd _ _
  let a := lift b (x ≫ p) ≫ L.quotientFieldBorelFlagOrbitAction D m hm K s bs q
  let t := lift (b ≫ (L.quotientFieldBorel D m hm K).inclusion) ((x ≫ r) ≫ ui E) ≫
    L.quotientFieldFiniteFlagTransform D m hm K s false
  have hx : (x ≫ p) ≫ i = (x ≫ r) ≫ ui E :=
    (Category.assoc _ _ _).trans ((congrArg (fun z => x ≫ z) (pullback.condition (f := i) (g := ui E))).trans
      (Category.assoc _ _ _).symm)
  have ha : a ≫ i = t := by
    exact (L.quotientFieldBorelFlagOrbitAction_triangle D m hm K s bs q SpecPoint b (x ≫ p)).trans
      (congrArg (fun z => lift (b ≫ (L.quotientFieldBorel D m hm K).inclusion) z ≫
        L.quotientFieldFiniteFlagTransform D m hm K s false) hx)
  let d : kTest ≅ SpecPoint := ConnectedOpenGroupImage.baseIso (k := K)
  obtain ⟨z,hz,_⟩ := L.quotientFieldBorelSchubertUnion_rational_stable D m hm K s e he E
    (d.hom ≫ b) ((d.hom ≫ x) ≫ r)
  have ht : d.hom ≫ t =
      lift ((d.hom ≫ b) ≫ (L.quotientFieldBorel D m hm K).inclusion)
        (((d.hom ≫ x) ≫ r) ≫ ui E) ≫ L.quotientFieldFiniteFlagTransform D m hm K s false := by
    simp only [t,← Category.assoc,comp_lift]
  have hz0 : (d.inv ≫ z) ≫ ui E = t :=
    (Category.assoc _ _ _).trans ((congrArg (fun v => d.inv ≫ v) (hz.trans ht.symm)).trans (d.inv_hom_id_assoc t))
  let out : SpecPoint ⟶ pullback i (ui E) := pullback.lift a (d.inv ≫ z) (ha.trans hz0.symm)
  have hout : out ≫ p = a := pullback.lift_fst _ _ _
  have hcl := L.quotientFieldSchubertUnionInclusion_closed D m hm K s e E
  have hp : IsClosedImmersion p.left := MorphismProperty.of_isPullback (P := @IsClosedImmersion)
    ((IsPullback.of_hasPullback i (ui E)).map (Over.forget _)).flip hcl
  have : Mono p := Over.mono_of_mono_left _
  exact ⟨out,hout,fun y hy => (cancel_mono p).mp (hy.trans hout.symm)⟩

variable (bs0 : ∀ t : Fin (L.quotientFieldBorelChevalleyFlag D m hm K).length,
  L.quotientFieldGraphInputBasis D m hm K ((L.quotientFieldBorelChevalleyFlag D m hm K).get t))

/-- Same chosen Borel constructs a nonempty affine closed invariant slice in same O_*.
No slice, affine, nonempty, stability or fixed-point certificate is a premise. -/
theorem quotientFieldBorelFlag_invariant_affine_slice :
    ∃ U : Over (NaiveOrthogonal.Base (A := K)), IsAffine U.left ∧ Nonempty U.left ∧
      ∃ j : U ⟶ L.quotientFieldFlagOrbitScheme D m hm K _ bs0
        (L.quotientFieldBorelProfileFlagMaximumClass D m hm K bs0),
      IsClosedImmersion j.left ∧
      ∀ (x : SpecPoint ⟶ U) (b : SpecPoint ⟶ (L.quotientFieldBorel D m hm K).object),
        (lift b (x ≫ j) ≫ L.quotientFieldBorelFlagOrbitAction D m hm K _ bs0
          (L.quotientFieldBorelProfileFlagMaximumClass D m hm K bs0)).left
            (IsLocalRing.closedPoint K) ∈ Set.range j.left := by
  let q := L.quotientFieldBorelProfileFlagMaximumClass D m hm K bs0
  let O := L.quotientFieldFlagOrbitScheme D m hm K _ bs0 q
  let i := L.quotientFieldFlagOrbitSchemeInclusion D m hm K _ bs0 q
  have : Nonempty O.left := L.quotientFieldFlagOrbitScheme_nonempty D m hm K _ bs0 q
  have : IsClosedImmersion i.left := L.quotientFieldFlagOrbitScheme_closed D m hm K _ bs0 q
    (L.quotientFieldBorelProfileFlagMaximumClass_closed D m hm K bs0)
  obtain ⟨M,e,he,hs,hc,_⟩ := L.quotientFieldBorelSchubertRecovery D m hm K
  obtain ⟨k,hk,hn,_,ha,hclosed⟩ := L.quotientFieldSchubert_first_affine_intersection D m hm K _ e hs hc O i
  let E := SchubertPivot.rankInitialLabels (n := M) (k+1)
  let u := L.quotientFieldSchubertUnionInclusion D m hm K (L.quotientFieldBorelChevalleyFlag D m hm K) e E
  let U := pullback i u
  let j : U ⟶ O := pullback.fst i u
  refine ⟨U,ha,hn,j,hclosed,?_⟩
  intro x b
  obtain ⟨z,hz,_⟩ := L.quotientFieldBorelSchubertIntersection_rational_stable D m hm K _ e bs0 he q E b x
  exact ⟨z.left (IsLocalRing.closedPoint K),congrArg (fun a => a.left (IsLocalRing.closedPoint K)) hz⟩

/-- The same chosen Borel has a rational fixed point on same proper maximum orbit.
The invariant nonempty affine closed slice is supplied internally. -/
theorem quotientFieldBorelFlag_fixed :
    ∃ y : SpecPoint ⟶ L.quotientFieldFlagOrbitScheme D m hm K _ bs0
      (L.quotientFieldBorelProfileFlagMaximumClass D m hm K bs0),
      ∀ b : SpecPoint ⟶ (L.quotientFieldBorel D m hm K).object,
        lift b y ≫ L.quotientFieldBorelFlagOrbitAction D m hm K _ bs0
          (L.quotientFieldBorelProfileFlagMaximumClass D m hm K bs0) = y := by
  obtain ⟨U,ha,hn,i,hclosed,hstable⟩ := L.quotientFieldBorelFlag_invariant_affine_slice D m hm K bs0
  have := ha
  have := hn
  have := hclosed
  exact L.quotientFieldBorelFlag_fixed_of_affine_closed_slice D m hm K bs0 U i hstable

/-- The same-Borel reverse bound and chosen closed orbit now have no slice/fixedness premise. -/
theorem quotientFieldBorelFlag_bound_and_closed :
    (∀ r : L.quotientFieldFlagClass D m hm K
      (L.quotientFieldBorelChevalleyFlag D m hm K) (X := SpecPoint),
      topologicalKrullDim (L.quotientFieldFlagStabilizerFibre D m hm K _ bs0 r).left ≤
        topologicalKrullDim (L.quotientFieldBorel D m hm K).object.left) ∧
    IsClosed (Set.range (L.quotientFieldFlagClosedOrbitMap D m hm K _ bs0 false
      (L.quotientFieldFlagBaseClass D m hm K _ bs0
        (L.quotientFieldBorelFlag_ordered D m hm K))).left) := by
  obtain ⟨y,hy⟩ := L.quotientFieldBorelFlag_fixed D m hm K bs0
  exact L.quotientFieldBorelFlag_bound_and_closed_of_regular_fixed_maximum D m hm K bs0 y hy

/-- A point of same maximum orbit gives whole Borel fixedness in Z.
The established reduced-comparison supplies the entire regular orbit equation internally. -/
theorem quotientFieldBorelFlag_whole_fixed :
    ∃ r : L.quotientFieldFlagClass D m hm K
        (L.quotientFieldBorelChevalleyFlag D m hm K) (X := SpecPoint),
      (∃ y : SpecPoint ⟶ L.quotientFieldFlagOrbitScheme D m hm K _ bs0
          (L.quotientFieldBorelProfileFlagMaximumClass D m hm K bs0),
        y ≫ L.quotientFieldFlagOrbitSchemeInclusion D m hm K _ bs0
          (L.quotientFieldBorelProfileFlagMaximumClass D m hm K bs0) =
            L.quotientFieldFlagClassEquiv D m hm K _ bs0 r) ∧
      (L.quotientFieldBorelInAmbientConnected D m hm K).inclusion ≫
        L.quotientFieldFlagClosedOrbitMap D m hm K _ bs0 false r =
      toUnit _ ≫ L.quotientFieldFlagClassEquiv D m hm K _ bs0 r := by
  obtain ⟨y,hy⟩ := L.quotientFieldBorelFlag_fixed D m hm K bs0
  let q := L.quotientFieldBorelProfileFlagMaximumClass D m hm K bs0
  let i := L.quotientFieldFlagOrbitSchemeInclusion D m hm K _ bs0 q
  let e := L.quotientFieldFlagClassEquiv D m hm K _ bs0 (X := SpecPoint)
  let r := e.symm (y ≫ i)
  have he : e r = y ≫ i := e.apply_symm_apply _
  have hfp := (L.quotientFieldBorelFlagOrbitAction_fixed_iff D m hm K _ bs0 q y).mp hy
  exact ⟨r,⟨y,he.symm⟩,
    (L.quotientFieldBorelFlag_whole_fixed_iff_closed_point_fixed D m hm K _ bs0 r).mpr hfp⟩

/-- Same chosen Borel is the connected stabilizer at a receiving point of same maximum orbit.
Both inclusions and both group-homomorphism directions are retained. -/
theorem quotientFieldBorelFlag_connected_stabilizer_iso :
    ∃ r : L.quotientFieldFlagClass D m hm K
        (L.quotientFieldBorelChevalleyFlag D m hm K) (X := SpecPoint),
      (∃ y : SpecPoint ⟶ L.quotientFieldFlagOrbitScheme D m hm K _ bs0
          (L.quotientFieldBorelProfileFlagMaximumClass D m hm K bs0),
        y ≫ L.quotientFieldFlagOrbitSchemeInclusion D m hm K _ bs0
          (L.quotientFieldBorelProfileFlagMaximumClass D m hm K bs0) =
            L.quotientFieldFlagClassEquiv D m hm K _ bs0 r) ∧
      ∃ e : (L.quotientFieldBorel D m hm K).object ≅
        L.quotientFieldFlagStabilizerConnectedObject D m hm K _ bs0 r,
        e.hom ≫ L.quotientFieldFlagStabilizerConnectedInclusion D m hm K _ bs0 r =
          (L.quotientFieldBorelInAmbientConnected D m hm K).inclusion ∧
        e.inv ≫ (L.quotientFieldBorelInAmbientConnected D m hm K).inclusion =
          L.quotientFieldFlagStabilizerConnectedInclusion D m hm K _ bs0 r ∧
        IsMonHom e.hom ∧ IsMonHom e.inv := by
  obtain ⟨r,hy,hfix⟩ := L.quotientFieldBorelFlag_whole_fixed D m hm K bs0
  exact ⟨r,hy,L.quotientFieldBorelProfileFlag_connected_stabilizer_iso_of_fixed D m hm K bs0 r hfix⟩

end LocalDensityMass.BasedLattice
