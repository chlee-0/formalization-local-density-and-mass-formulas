import LocalDensityMass.Foundations.FlagVarieties.Families.FlagQuotientCompleteness
import LocalDensityMass.Foundations.FlagVarieties.Orbits.OrbitLeftAction
import LocalDensityMass.Foundations.FlagVarieties.Families.FlagCandidateFlag

/-! Candidate actions and fixed points in same complete quotient.
No chosen Borel, quotient, whole receiver or stabilizer is replaced. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module TensorProduct
open MonoidalCategory CartesianMonoidalCategory Topology TopologicalSpace
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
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
variable (K : Type u) [Field K] [Algebra κ K] [IsAlgClosed K]
attribute [local instance] graphChartFieldQGroup graphChartFieldQAffine graphChartFieldQFT
attribute [local instance] ambientConnectedGroup quotientFieldAmbientConnectedInclusion_group
local notation "E" => L.quotientFieldIncidenceGroup D m hm K
local notation "H" => L.quotientFieldAmbientConnectedObject D m hm K
local notation "h0" => L.quotientFieldAmbientConnectedInclusion D m hm K

local notation "s0" => L.quotientFieldBorelChevalleyFlag D m hm K
local notation "hs0" => L.quotientFieldBorelFlag_ordered D m hm K
local notation "Z0" => L.quotientFieldFiniteFlagSpace D m hm K s0
local notation "Q0" => L.quotientFieldBorelOrbitGluedOver D m hm K
local notation "p0" => L.quotientFieldBorelOrbitGlobalMapOver D m hm K
local notation "aQ" => L.quotientFieldBorelOrbitLeftAction D m hm K
local notation "SpecPoint" => 𝟙_ (Over (NaiveOrthogonal.Base (A := K)))
local notation "kTest" => NaiveOrthogonal.affineTest (A := K) K
local notation "b0" => L.quotientFieldBorelLineBasis D m hm K
local notation "rho0" => L.quotientFieldBorelLineRepresentation D m hm K
local notation "eh" => L.quotientFieldAmbientConnectedIso D m hm K
variable (bs0 : ∀ t : Fin (L.quotientFieldBorelChevalleyFlag D m hm K).length,
  L.quotientFieldGraphInputBasis D m hm K ((L.quotientFieldBorelChevalleyFlag D m hm K).get t))
include bs0
local notation "q0" => L.quotientFieldFlagBaseClass D m hm K s0 bs0 hs0
local notation "O0" => L.quotientFieldFlagOrbitScheme D m hm K s0 bs0 q0
local notation "pi0" => L.quotientFieldFlagOrbitProjection D m hm K s0 bs0 q0
local notation "i0" => L.quotientFieldFlagOrbitSchemeInclusion D m hm K s0 bs0 q0
local notation "f0" => L.quotientFieldBorelQuotientFlagMap D m hm K bs0
local notation "c0" => L.quotientFieldBorelQuotientOrbitIso D m hm K bs0
local notation "aH" => L.quotientFieldFlagOrbitAction D m hm K s0 bs0 q0

/-- The quotient action has its whole flag triangle on every Scheme test. -/
theorem quotientFieldBorelQuotientAction_flag_tests
    (T : Over (NaiveOrthogonal.Base (A := K))) (g : T ⟶ E) (x : T ⟶ Q0) :
    (lift g x ≫ aQ) ≫ f0 = lift g (x ≫ f0) ≫
      L.quotientFieldFiniteFlagTransform D m hm K s0 false := by
  let d := pullback.snd p0 x
  let e := pullback.fst p0 x
  let : Epi d := L.quotientFieldBorelOrbitLeftCover_epi D m hm K T x
  apply (cancel_epi d).mp
  simp only [← Category.assoc,comp_lift]
  rw [show d ≫ x = e ≫ p0 from pullback.condition.symm]
  rw [L.quotientFieldBorelOrbitLeftAction_equivariant_tests,Category.assoc,
    L.quotientFieldBorelQuotientFlagMap_triangle]
  rw [← L.quotientFieldBorelFlagOrbit_mul_tests D m hm K]
  simp only [Category.assoc,L.quotientFieldBorelQuotientFlagMap_triangle]

/-- The quotient/Iso intertwines the TWO existing actions on every Scheme. -/
theorem quotientFieldBorelQuotientOrbitIso_action_tests
    (T : Over (NaiveOrthogonal.Base (A := K))) (g : T ⟶ E) (x : T ⟶ Q0) :
    (lift g x ≫ aQ) ≫ (c0).hom = lift (g ≫ (eh).inv) (x ≫ (c0).hom) ≫ aH := by
  let := L.quotientFieldFlagOrbitScheme_immersion D m hm K s0 bs0 q0
  let : Mono i0 := Over.mono_of_mono_left _
  apply (cancel_mono i0).mp
  have hc : (c0).hom ≫ i0 = f0 := (L.quotientFieldBorelQuotientOrbitIso_triangles D m hm K bs0).2.2.1
  rw [Category.assoc,hc,
    L.quotientFieldBorelQuotientAction_flag_tests,Category.assoc,
    L.quotientFieldFlagOrbitAction_inclusion]
  simp only [comp_lift_assoc,lift_fst_assoc,lift_snd_assoc]
  have hg : (g ≫ (eh).inv) ≫ h0 = g := by
    change (g ≫ (eh).inv) ≫ (eh).hom = g
    simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id]
  change lift g (x ≫ f0) ≫ _ = lift ((g ≫ (eh).inv) ≫ h0) ((x ≫ (c0).hom) ≫ i0) ≫ _
  rw [hg,Category.assoc,hc]

/-- Regular restriction of the quotient action to each Candidate. -/
def quotientFieldCandidateQuotientAction (M : BorelSubgroup.Candidate E) : M.object ⊗ Q0 ⟶ Q0 :=
  (M.inclusion ⊗ₘ 𝟙 Q0) ≫ aQ

/-- Regular restriction on same chosen orbit, using E/H inverse. -/
def quotientFieldCandidateOrbitAction (M : BorelSubgroup.Candidate E) : M.object ⊗ O0 ⟶ O0 :=
  ((M.inclusion ≫ (eh).inv) ⊗ₘ 𝟙 O0) ≫ aH

/-- Both Candidate action comparisons retain the quotient and flag triangles. -/
theorem quotientFieldCandidateQuotientAction_tests (M : BorelSubgroup.Candidate E)
    (T : Over (NaiveOrthogonal.Base (A := K))) (b : T ⟶ M.object) (x : T ⟶ Q0) :
    lift b x ≫ L.quotientFieldCandidateQuotientAction D m hm K M = lift (b ≫ M.inclusion) x ≫ aQ ∧
    (lift b x ≫ L.quotientFieldCandidateQuotientAction D m hm K M) ≫ (c0).hom =
      lift b (x ≫ (c0).hom) ≫ L.quotientFieldCandidateOrbitAction D m hm K bs0 M := by
  have ht {X : Over (NaiveOrthogonal.Base (A := K))} (j : M.object ⟶ X)
      {Y : Over (NaiveOrthogonal.Base (A := K))} (y : T ⟶ Y) :
      lift b y ≫ (j ⊗ₘ 𝟙 Y) = lift (b ≫ j) y := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  constructor
  · simp only [quotientFieldCandidateQuotientAction,← Category.assoc,ht]
  · simp only [quotientFieldCandidateQuotientAction,quotientFieldCandidateOrbitAction,
      ← Category.assoc,ht]
    simpa only [Category.assoc] using
      L.quotientFieldBorelQuotientOrbitIso_action_tests D m hm K bs0 T (b ≫ M.inclusion) x

omit bs0 in
/-- Field-reference preservation retains the whole rational receiver criterion. -/
theorem quotientFieldSchubert_transform_points_lift_iff
    (R : List (Submodule K (L.quotientFieldBorelLineIndex D m hm K → K)))
    (p : Fin (s0).length × Fin R.length → ℕ) (g : kTest ⟶ E)
    (hR : ∀ U ∈ R, U.map (SchemeLinear.fieldAction E b0 rho0 g).toLinearMap = U)
    (x : kTest ⟶ Z0) :
    (∃! z : kTest ⟶ L.quotientFieldFlagSchubertReceiver D m hm K s0 R p,
      z ≫ L.quotientFieldFlagSchubertInclusion D m hm K s0 R p =
        lift g x ≫ L.quotientFieldFiniteFlagTransform D m hm K s0 false) ↔
    (∃! z : kTest ⟶ L.quotientFieldFlagSchubertReceiver D m hm K s0 R p,
      z ≫ L.quotientFieldFlagSchubertInclusion D m hm K s0 R p = x) := by
  let bs : ∀ t : Fin (s0).length, L.quotientFieldGraphInputBasis D m hm K ((s0).get t) :=
    fun t => L.quotientFieldSubspaceGraphBasis D m hm K ((s0).get t)
  let e := ConnectedOpenGroupImage.baseIso (k := K)
  let q := (L.quotientFieldFlagClassEquiv D m hm K s0 bs).symm (e.inv ≫ x)
  let a : SpecPoint ⟶ E := e.inv ≫ g
  have he : toUnit kTest = e.hom := Subsingleton.elim _ _
  have hx : toUnit kTest ≫ L.quotientFieldFlagClassEquiv D m hm K s0 bs q = x := by
    rw [show L.quotientFieldFlagClassEquiv D m hm K s0 bs q = e.inv ≫ x from
      (L.quotientFieldFlagClassEquiv D m hm K s0 bs).apply_symm_apply _]
    rw [he]
    exact e.hom_inv_id_assoc x
  have hg : toUnit kTest ≫ a = g := by
    change toUnit kTest ≫ (e.inv ≫ g) = g
    rw [he]
    exact e.hom_inv_id_assoc g
  have ht : toUnit kTest ≫ L.quotientFieldFlagClassEquiv D m hm K s0 bs
      (L.quotientFieldFlagClassTransform D m hm K s0 bs false a q) =
        lift g x ≫ L.quotientFieldFiniteFlagTransform D m hm K s0 false := by
    rw [L.quotientFieldFlagClassTransform_classifier,comp_lift_assoc,hg,hx]
  have h : (∃! z : kTest ⟶ L.quotientFieldFlagSchubertReceiver D m hm K s0 R p,
      z ≫ L.quotientFieldFlagSchubertInclusion D m hm K s0 R p = toUnit kTest ≫
        L.quotientFieldFlagClassEquiv D m hm K s0 bs
          (L.quotientFieldFlagClassTransform D m hm K s0 bs false a q)) ↔
    (∃! z : kTest ⟶ L.quotientFieldFlagSchubertReceiver D m hm K s0 R p,
      z ≫ L.quotientFieldFlagSchubertInclusion D m hm K s0 R p = toUnit kTest ≫
        L.quotientFieldFlagClassEquiv D m hm K s0 bs q) := by
    rw [L.quotientFieldFlagSchubert_rational_iff,L.quotientFieldFlagSchubert_rational_iff]
    apply forall_congr'
    intro ia
    rw [← L.quotientFieldFlagRationalSubspace_field_transform D m hm K s0 bs]
    have hU : (R.get ia.2).map (SchemeLinear.fieldAction E b0 rho0 (toUnit kTest ≫ a)).toLinearMap = R.get ia.2 := by
      have h := congrArg (fun z : AffineEtaleReduction.affine (A := K) K ⟶ E =>
        (R.get ia.2).map (SchemeLinear.fieldAction E b0 rho0 z).toLinearMap) hg
      exact h.trans (hR _ (List.get_mem _ _))
    rw [SchubertStability.finrank_inf_map _ _ _ hU]
  rw [ht,hx] at h
  exact h

omit bs0 in
/-- A receiver point has a unique whole rational output from reference preservation. -/
theorem quotientFieldSchubert_transform_rational_stable
    (R : List (Submodule K (L.quotientFieldBorelLineIndex D m hm K → K)))
    (p : Fin (s0).length × Fin R.length → ℕ) (g : kTest ⟶ E)
    (hR : ∀ U ∈ R, U.map (SchemeLinear.fieldAction E b0 rho0 g).toLinearMap = U)
    (x : kTest ⟶ L.quotientFieldFlagSchubertReceiver D m hm K s0 R p) :
    ∃! z : kTest ⟶ L.quotientFieldFlagSchubertReceiver D m hm K s0 R p,
      z ≫ L.quotientFieldFlagSchubertInclusion D m hm K s0 R p =
        lift g (x ≫ L.quotientFieldFlagSchubertInclusion D m hm K s0 R p) ≫
          L.quotientFieldFiniteFlagTransform D m hm K s0 false := by
  apply (L.quotientFieldSchubert_transform_points_lift_iff D m hm K R p g hR _).mpr
  let := L.quotientFieldFlagSchubertInclusion_closed D m hm K s0 R p
  let : Mono (L.quotientFieldFlagSchubertInclusion D m hm K s0 R p) := Over.mono_of_mono_left _
  exact ⟨x,rfl,fun z hz => (cancel_mono _).mp hz⟩

omit bs0 in
/-- The Candidate coaction supplies base-field preservation of every prefix. -/
theorem quotientFieldCandidateSchubert_reference_stable
    (M : BorelSubgroup.Candidate E) {N : ℕ}
    (e : Basis (Fin N) K (L.quotientFieldBorelLineIndex D m hm K → K))
    (he : ∀ a : Fin (N+1), CoactionInvariants.Stable
      (SchemeLinear.coaction M.object b0 (L.quotientFieldCandidateLineRepresentation D m hm K M))
      (SchubertPrefix.space e a.val))
    (b : kTest ⟶ M.object) (a : Fin (N+1)) :
    (SchubertPrefix.space e a.val).map
      (SchemeLinear.fieldAction E b0 rho0 (b ≫ M.inclusion)).toLinearMap = SchubertPrefix.space e a.val := by
  let p : AffineEtaleReduction.affine (A := K) K ⟶ M.object := b
  have h := SchemeLinear.stable_field_map M.object b0
    (SchemeLinear.restrictRepresentation b0 rho0 M.inclusion) _ (he a) p
  have hh := congrArg (fun z : (L.quotientFieldBorelLineIndex D m hm K → K) ≃ₗ[K]
      (L.quotientFieldBorelLineIndex D m hm K → K) => (SchubertPrefix.space e a.val).map z.toLinearMap)
    (SchemeLinear.restrictRepresentation_fieldAction E b0 rho0 M.inclusion p)
  exact hh.symm.trans h


omit bs0 in
/-- Every finite whole union is rationally stable for the Candidate's invariant reference basis. -/
theorem quotientFieldCandidateSchubertUnion_rational_stable
    (M : BorelSubgroup.Candidate E) {N : ℕ}
    (e : Basis (Fin N) K (L.quotientFieldBorelLineIndex D m hm K → K))
    (he : ∀ a : Fin (N+1), CoactionInvariants.Stable
      (SchemeLinear.coaction M.object b0 (L.quotientFieldCandidateLineRepresentation D m hm K M))
      (SchubertPrefix.space e a.val))
    (J : Finset (Equiv.Perm (Fin N))) (b : kTest ⟶ M.object)
    (x : kTest ⟶ L.quotientFieldSchubertUnion D m hm K s0 e J) :
    ∃! z : kTest ⟶ L.quotientFieldSchubertUnion D m hm K s0 e J,
      z ≫ L.quotientFieldSchubertUnionInclusion D m hm K s0 e J =
        lift (b ≫ M.inclusion) (x ≫ L.quotientFieldSchubertUnionInclusion D m hm K s0 e J) ≫
          L.quotientFieldFiniteFlagTransform D m hm K s0 false := by
  let ri := fun v : Equiv.Perm (Fin N) => L.quotientFieldFlagSchubertInclusion D m hm K s0
    (SchubertChartIndex.prefixReferences e)
    (fun ia => finrank K ((s0).get ia.1)-SchubertPivot.rankCount v ia.2.val (finrank K ((s0).get ia.1))+1)
  let ui := L.quotientFieldSchubertUnionInclusion D m hm K s0 e J
  let := L.quotientFieldFiniteFlag_locallyFiniteType D m hm K s0
  let := L.quotientFieldSchubertUnion_locallyFiniteType D m hm K s0 e J
  let := L.quotientFieldSchubertUnionInclusion_closed D m hm K s0 e J
  have hx : (x ≫ ui).left (IsLocalRing.closedPoint K) ∈ Set.range ui.left :=
    ⟨x.left (IsLocalRing.closedPoint K),rfl⟩
  rw [L.quotientFieldSchubertUnion_range] at hx
  obtain ⟨v,hv⟩ := Set.mem_iUnion.mp hx
  obtain ⟨hvJ,hxv⟩ := Set.mem_iUnion.mp hv
  let := L.quotientFieldSchubertReceiver_locallyFiniteType D m hm K s0 e v
  let := L.quotientFieldFlagSchubertInclusion_closed D m hm K s0 (SchubertChartIndex.prefixReferences e)
    (fun ia => finrank K ((s0).get ia.1)-SchubertPivot.rankCount v ia.2.val (finrank K ((s0).get ia.1))+1)
  obtain ⟨y,hy,_⟩ := ClosedPoints.immersion_point_lift (ri v) (x ≫ ui) hxv
  have hR : ∀ U ∈ SchubertChartIndex.prefixReferences e,
      U.map (SchemeLinear.fieldAction E b0 rho0 (b ≫ M.inclusion)).toLinearMap = U := by
    intro U hU
    obtain ⟨a,rfl⟩ := List.mem_ofFn.mp hU
    exact L.quotientFieldCandidateSchubert_reference_stable D m hm K M e he b a
  obtain ⟨z,hz,_⟩ := L.quotientFieldSchubert_transform_rational_stable D m hm K
    (SchubertChartIndex.prefixReferences e) _ (b ≫ M.inclusion) hR y
  let t := lift (b ≫ M.inclusion) (x ≫ ui) ≫ L.quotientFieldFiniteFlagTransform D m hm K s0 false
  have ht : z ≫ ri v = t := by rw [hy] at hz; exact hz
  apply ClosedPoints.immersion_point_lift ui t
  rw [L.quotientFieldSchubertUnion_range]
  exact Set.mem_iUnion.mpr ⟨v,Set.mem_iUnion.mpr ⟨hvJ,z.left (IsLocalRing.closedPoint K),
    congrArg (fun a => a.left (IsLocalRing.closedPoint K)) ht⟩⟩

/-- Candidate restriction retains the H action on every Scheme. -/
theorem quotientFieldCandidateOrbitAction_tests (M : BorelSubgroup.Candidate E)
    (T : Over (NaiveOrthogonal.Base (A := K))) (b : T ⟶ M.object) (x : T ⟶ O0) :
    lift b x ≫ L.quotientFieldCandidateOrbitAction D m hm K bs0 M =
      lift ((b ≫ M.inclusion) ≫ (eh).inv) x ≫ aH := by
  have ht : lift b x ≫ ((M.inclusion ≫ (eh).inv) ⊗ₘ 𝟙 O0) =
      lift ((b ≫ M.inclusion) ≫ (eh).inv) x := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  exact (Category.assoc _ _ _).symm.trans (congrArg (fun z => z ≫ aH) ht)

/-- The Candidate action keeps the whole Z triangle. -/
theorem quotientFieldCandidateOrbitAction_flag_tests (M : BorelSubgroup.Candidate E)
    (T : Over (NaiveOrthogonal.Base (A := K))) (b : T ⟶ M.object) (x : T ⟶ O0) :
    (lift b x ≫ L.quotientFieldCandidateOrbitAction D m hm K bs0 M) ≫ i0 =
      lift (b ≫ M.inclusion) (x ≫ i0) ≫ L.quotientFieldFiniteFlagTransform D m hm K s0 false := by
  rw [L.quotientFieldCandidateOrbitAction_tests,Category.assoc,
    L.quotientFieldFlagOrbitAction_inclusion]
  simp only [comp_lift_assoc,lift_fst_assoc,lift_snd_assoc]
  have hg : ((b ≫ M.inclusion) ≫ (eh).inv) ≫ h0 = b ≫ M.inclusion := by
    change ((b ≫ M.inclusion) ≫ (eh).inv) ≫ (eh).hom = b ≫ M.inclusion
    simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id]
  rw [hg]

/-- The restricted action has the whole unit law. -/
theorem quotientFieldCandidateOrbitAction_one (M : BorelSubgroup.Candidate E)
    (T : Over (NaiveOrthogonal.Base (A := K))) (x : T ⟶ O0) :
    lift (1 : T ⟶ M.object) x ≫ L.quotientFieldCandidateOrbitAction D m hm K bs0 M = x := by
  let := (L.quotientFieldAmbientConnectedIso_group D m hm K).2
  rw [L.quotientFieldCandidateOrbitAction_tests,MonObj.one_comp,MonObj.one_comp]
  exact L.quotientFieldFlagOrbitAction_one D m hm K s0 bs0 q0 T x

/-- The Candidate-adapted union intersection has a unique rational output in same pullback. -/
theorem quotientFieldCandidateSchubertIntersection_rational_stable
    (M : BorelSubgroup.Candidate E) {N : ℕ}
    (e : Basis (Fin N) K (L.quotientFieldBorelLineIndex D m hm K → K))
    (he : ∀ a : Fin (N+1), CoactionInvariants.Stable
      (SchemeLinear.coaction M.object b0 (L.quotientFieldCandidateLineRepresentation D m hm K M))
      (SchubertPrefix.space e a.val))
    (J : Finset (Equiv.Perm (Fin N))) (b : SpecPoint ⟶ M.object)
    (x : SpecPoint ⟶ pullback i0 (L.quotientFieldSchubertUnionInclusion D m hm K s0 e J)) :
    ∃! z : SpecPoint ⟶ pullback i0 (L.quotientFieldSchubertUnionInclusion D m hm K s0 e J),
      z ≫ pullback.fst _ _ = lift b (x ≫ pullback.fst _ _) ≫
        L.quotientFieldCandidateOrbitAction D m hm K bs0 M := by
  let ui := L.quotientFieldSchubertUnionInclusion D m hm K s0 e J
  let p := pullback.fst i0 ui
  let r := pullback.snd i0 ui
  let a := lift b (x ≫ p) ≫ L.quotientFieldCandidateOrbitAction D m hm K bs0 M
  let t := lift (b ≫ M.inclusion) ((x ≫ r) ≫ ui) ≫ L.quotientFieldFiniteFlagTransform D m hm K s0 false
  have hx : (x ≫ p) ≫ i0 = (x ≫ r) ≫ ui :=
    (Category.assoc _ _ _).trans ((congrArg (fun z => x ≫ z) (pullback.condition (f := i0) (g := ui))).trans
      (Category.assoc _ _ _).symm)
  have ha : a ≫ i0 = t := by
    exact (L.quotientFieldCandidateOrbitAction_flag_tests D m hm K bs0 M SpecPoint b (x ≫ p)).trans
      (congrArg (fun z => lift (b ≫ M.inclusion) z ≫ L.quotientFieldFiniteFlagTransform D m hm K s0 false) hx)
  let d : kTest ≅ SpecPoint := ConnectedOpenGroupImage.baseIso (k := K)
  obtain ⟨z,hz,_⟩ := L.quotientFieldCandidateSchubertUnion_rational_stable D m hm K M e he J
    (d.hom ≫ b) ((d.hom ≫ x) ≫ r)
  have ht : d.hom ≫ t = lift ((d.hom ≫ b) ≫ M.inclusion)
      (((d.hom ≫ x) ≫ r) ≫ ui) ≫ L.quotientFieldFiniteFlagTransform D m hm K s0 false := by
    simp only [t,← Category.assoc,comp_lift]
  have hz0 : (d.inv ≫ z) ≫ ui = t :=
    (Category.assoc _ _ _).trans ((congrArg (fun v => d.inv ≫ v) (hz.trans ht.symm)).trans (d.inv_hom_id_assoc t))
  let out : SpecPoint ⟶ pullback i0 ui := pullback.lift a (d.inv ≫ z) (ha.trans hz0.symm)
  have hout : out ≫ p = a := pullback.lift_fst _ _ _
  let hcl := L.quotientFieldSchubertUnionInclusion_closed D m hm K s0 e J
  let : IsClosedImmersion p.left := MorphismProperty.of_isPullback (P := @IsClosedImmersion)
    ((IsPullback.of_hasPullback i0 ui).map (Over.forget _)).flip hcl
  let : Mono p := Over.mono_of_mono_left _
  exact ⟨out,hout,fun y hy => (cancel_mono p).mp (hy.trans hout.symm)⟩

/-- Every Candidate constructs a nonempty affine closed stable slice inside same chosen O0.
No basis, reference stability, slice or fixedness certificate is supplied. -/
theorem quotientFieldCandidateOrbit_invariant_affine_slice (M : BorelSubgroup.Candidate E) :
    ∃ U : Over (NaiveOrthogonal.Base (A := K)), IsAffine U.left ∧ Nonempty U.left ∧
      ∃ j : U ⟶ O0, IsClosedImmersion j.left ∧
      ∀ (x : SpecPoint ⟶ U) (b : SpecPoint ⟶ M.object),
        (lift b (x ≫ j) ≫ L.quotientFieldCandidateOrbitAction D m hm K bs0 M).left
          (IsLocalRing.closedPoint K) ∈ Set.range j.left := by
  let : Nonempty (O0).left := L.quotientFieldFlagOrbitScheme_nonempty D m hm K s0 bs0 q0
  let : IsClosedImmersion (i0).left := L.quotientFieldFlagOrbitScheme_closed D m hm K s0 bs0 q0
    (L.quotientFieldBorelFlag_bound_and_closed D m hm K bs0).2
  obtain ⟨N,e,he⟩ := L.quotientFieldCandidate_prefix_basis D m hm K M
  obtain ⟨N0,e0,_,hs,hc0,_⟩ := L.quotientFieldBorelSchubertRecovery D m hm K
  have hN : N = N0 := by
    have h1 := Module.finrank_eq_card_basis e
    have h2 := Module.finrank_eq_card_basis e0
    simpa only [Fintype.card_fin] using h1.symm.trans h2
  have hc : ∀ j : Fin N, ∃ t : Fin (s0).length, finrank K ((s0).get t) = j.val+1 := by
    subst N0
    exact hc0
  obtain ⟨k,hk,hn,_,ha,hclosed⟩ := L.quotientFieldSchubert_first_affine_intersection D m hm K s0 e hs hc O0 i0
  let J := SchubertPivot.rankInitialLabels (n := N) (k+1)
  let ui := L.quotientFieldSchubertUnionInclusion D m hm K s0 e J
  let U := pullback i0 ui
  let j : U ⟶ O0 := pullback.fst i0 ui
  refine ⟨U,ha,hn,j,hclosed,?_⟩
  intro x b
  obtain ⟨z,hz,_⟩ := L.quotientFieldCandidateSchubertIntersection_rational_stable D m hm K bs0 M e he J b x
  exact ⟨z.left (IsLocalRing.closedPoint K),congrArg (fun a => a.left (IsLocalRing.closedPoint K)) hz⟩

/-- Every Candidate has a whole fixed point on same chosen closed orbit.
The first nonempty stable affine slice is supplied internally. Only the smooth Candidate source is reduced. -/
theorem quotientFieldCandidateOrbit_whole_fixed (M : BorelSubgroup.Candidate E) :
    ∃ y : SpecPoint ⟶ O0,
      lift (𝟙 M.object) (toUnit M.object ≫ y) ≫ L.quotientFieldCandidateOrbitAction D m hm K bs0 M =
        toUnit M.object ≫ y := by
  let := L.quotientFieldBorelChosenOrbit_proper D m hm K bs0
  let : LocallyOfFiniteType M.object.hom := by rw [← M.inclusion.w]; infer_instance
  let : IsIntegral M.object.left := BorelSubgroup.integral E M
  obtain ⟨U,ha,hn,j,hclosed,hstable⟩ := L.quotientFieldCandidateOrbit_invariant_affine_slice D m hm K bs0 M
  let := ha
  let := hn
  let := hclosed
  let : LocallyOfFiniteType (O0).hom := inferInstance
  let : LocallyOfFiniteType U.hom := by rw [← j.w]; infer_instance
  obtain ⟨x⟩ := ProperAffineFixedSlice.nonempty_rational U
  let f : M.object ⟶ O0 := lift (𝟙 _) (toUnit _ ≫ x ≫ j) ≫ L.quotientFieldCandidateOrbitAction D m hm K bs0 M
  have hu : η[M.object] ≫ f = x ≫ j := by
    simp only [f,← Category.assoc,comp_lift,Category.comp_id,comp_toUnit,toUnit_unit,Category.id_comp]
    exact L.quotientFieldCandidateOrbitAction_one D m hm K bs0 M SpecPoint (x ≫ j)
  have hsub : Set.range f.left ⊆ Set.range j.left := by
    apply ProperAffineFixedSlice.range_subset_of_rational j f
    intro b
    have hh : b ≫ f = lift b (x ≫ j) ≫ L.quotientFieldCandidateOrbitAction D m hm K bs0 M := by
      simp only [f,← Category.assoc,comp_lift,Category.comp_id,comp_toUnit,toUnit_unit,Category.id_comp]
    rw [hh]
    exact hstable x b
  have hf := ProperAffineFixedSlice.whole_constant j f x hu hsub
  exact ⟨x ≫ j,hf⟩

/-- Every Candidate has a whole fixed point on entire Q=E/B. -/
theorem quotientFieldCandidateQuotient_whole_fixed (M : BorelSubgroup.Candidate E) :
    ∃ x : SpecPoint ⟶ Q0,
      lift (𝟙 M.object) (toUnit M.object ≫ x) ≫ L.quotientFieldCandidateQuotientAction D m hm K M =
        toUnit M.object ≫ x := by
  obtain ⟨y,hy⟩ := L.quotientFieldCandidateOrbit_whole_fixed D m hm K bs0 M
  refine ⟨y ≫ (c0).inv,?_⟩
  apply (cancel_mono (c0).hom).mp
  rw [(L.quotientFieldCandidateQuotientAction_tests D m hm K bs0 M M.object (𝟙 _) _).2]
  simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id]
  exact hy

/-- All Scheme tests see the same Candidate fixed point on Q, including empty tests. -/
theorem quotientFieldCandidateQuotient_fixed_tests (M : BorelSubgroup.Candidate E) :
    ∃ x : SpecPoint ⟶ Q0, ∀ (T : Over (NaiveOrthogonal.Base (A := K))) (b : T ⟶ M.object),
      lift b (toUnit T ≫ x) ≫ L.quotientFieldCandidateQuotientAction D m hm K M = toUnit T ≫ x := by
  obtain ⟨x,hx⟩ := L.quotientFieldCandidateQuotient_whole_fixed D m hm K bs0 M
  refine ⟨x,?_⟩
  intro T b
  have h := congrArg (fun z => b ≫ z) hx
  simpa only [← Category.assoc,comp_lift,Category.comp_id,comp_toUnit,Category.id_comp] using h

/-- A field lift of the fixed quotient point supplies the representative.
No arbitrary-Scheme global section is asserted. -/
theorem quotientFieldCandidateQuotient_fixed_lift (M : BorelSubgroup.Candidate E) :
    ∃ g : SpecPoint ⟶ E, ∀ (T : Over (NaiveOrthogonal.Base (A := K))) (b : T ⟶ M.object),
      lift (b ≫ M.inclusion) (toUnit T ≫ g ≫ p0) ≫ aQ = toUnit T ≫ g ≫ p0 := by
  obtain ⟨x,hx⟩ := L.quotientFieldCandidateQuotient_fixed_tests D m hm K bs0 M
  obtain ⟨h,hh⟩ := L.quotientFieldFlagOrbitProjection_point_lift D m hm K s0 bs0 q0 (x ≫ (c0).hom)
  let g : SpecPoint ⟶ E := h ≫ h0
  have hg : g ≫ p0 = x := by
    change (h ≫ h0) ≫ p0 = x
    rw [Category.assoc,← L.quotientFieldBorelOrbitToQuotient_triangle,← Category.assoc,hh]
    change (x ≫ (c0).hom) ≫ (c0).inv = x
    simp only [Category.assoc,Iso.hom_inv_id,Category.comp_id]
  refine ⟨g,?_⟩
  intro T b
  have htest := (L.quotientFieldCandidateQuotientAction_tests D m hm K bs0 M T b (toUnit T ≫ x)).1
  have hconst := congrArg (fun z : SpecPoint ⟶ Q0 => toUnit T ≫ z) hg
  exact (congrArg (fun z => lift (b ≫ M.inclusion) z ≫ aQ) hconst).trans
    ((htest.symm.trans (hx T b)).trans hconst.symm)

/-- Every Candidate has a unique whole regular factor of its conjugation word into same Borel. -/
theorem quotientFieldCandidateQuotient_conjugate_factor (M : BorelSubgroup.Candidate E) :
    ∃ g : SpecPoint ⟶ E, ∃! t : M.object ⟶ (L.quotientFieldBorel D m hm K).object,
      t ≫ (L.quotientFieldBorel D m hm K).inclusion =
        (toUnit M.object ≫ g)⁻¹ * (M.inclusion * (toUnit M.object ≫ g)) := by
  obtain ⟨g,hg⟩ := L.quotientFieldCandidateQuotient_fixed_lift D m hm K bs0 M
  have hh := hg M.object (𝟙 M.object)
  rw [Category.id_comp,← Category.assoc,L.quotientFieldBorelOrbitLeftAction_equivariant_tests] at hh
  exact ⟨g,(L.quotientFieldBorelOrbitGlobalMap_fibres_iff D m hm K M.object
    (toUnit M.object ≫ g) (M.inclusion * (toUnit M.object ≫ g))).mp hh.symm⟩

/-- The same conjugate factor is a whole group Mono, not merely a containment of field points. -/
theorem quotientFieldCandidateQuotient_conjugate_group_factor (M : BorelSubgroup.Candidate E) :
    ∃ g : SpecPoint ⟶ E, ∃ t : M.object ⟶ (L.quotientFieldBorel D m hm K).object,
      t ≫ (L.quotientFieldBorel D m hm K).inclusion =
        (toUnit M.object ≫ g)⁻¹ * (M.inclusion * (toUnit M.object ≫ g)) ∧ IsMonHom t ∧ Mono t := by
  obtain ⟨g,t,ht,_⟩ := L.quotientFieldCandidateQuotient_conjugate_factor D m hm K bs0 M
  let B := L.quotientFieldBorel D m hm K
  let : Mono B.inclusion := Over.mono_of_mono_left _
  let : Mono M.inclusion := Over.mono_of_mono_left _
  have hp (T : Over (NaiveOrthogonal.Base (A := K))) (a : T ⟶ M.object) :
      (a ≫ t) ≫ B.inclusion = (toUnit T ≫ g)⁻¹ * ((a ≫ M.inclusion) * (toUnit T ≫ g)) := by
    rw [Category.assoc,ht,MonObj.comp_mul,GrpObj.comp_inv,MonObj.comp_mul]
    simp only [← Category.assoc,comp_toUnit]
  have hgroup : IsMonHom t := by
    apply ProductGroup.isMonHom_of_points
    · intro T
      apply (cancel_mono B.inclusion).mp
      rw [hp,MonObj.one_comp,MonObj.one_comp]
      group
    · intro T a b
      apply (cancel_mono B.inclusion).mp
      rw [hp,MonObj.mul_comp,MonObj.mul_comp,hp,hp]
      group
  have hmono : Mono t := by
    constructor
    intro T a b hab
    apply (cancel_mono M.inclusion).mp
    have h := (hp T a).symm.trans ((congrArg (fun z => z ≫ B.inclusion) hab).trans (hp T b))
    exact mul_right_cancel (mul_left_cancel h)
  exact ⟨g,t,ht,hgroup,hmono⟩

end LocalDensityMass.BasedLattice
