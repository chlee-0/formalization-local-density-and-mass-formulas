import LocalDensityMass.Foundations.FlagVarieties.SchubertCells.FlagSchubertReconstruction

/-! The whole global rank receiver on its receiving open.
The cell uses the OLD pivot quotient and inversion coordinates. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module TensorProduct
open MonoidalCategory CartesianMonoidalCategory
open scoped BigOperators TensorProduct
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory SubspaceGraphChart.basisGluedChartOver_open
open SchubertReconstruction SchubertChartIndex SchubertStageIncidence SchubertNormalization SubspaceGraphChart
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
attribute [local instance] graphChartCentralQGroup graphChartCentralQAffine graphChartCentralQFT
variable (K : Type u) [Field K] [Algebra κ K] [IsAlgClosed K]
attribute [local instance] graphChartFieldQGroup graphChartFieldQAffine graphChartFieldQFT
variable {N : ℕ} (e : Basis (Fin N) K (L.quotientFieldBorelLineIndex D m hm K → K))
  (w : Equiv.Perm (Fin N))
  (s : List (Submodule K (L.quotientFieldBorelLineIndex D m hm K → K)))


variable (hs : s.Pairwise (· ≤ ·))
  (hc : ∀ j : Fin N, ∃ t : Fin s.length, finrank K (s.get t) = j.val+1)

include hc in
/-- On every Scheme, the complete-profile rank conditions are EXACTLY the OLD whole pivot minors. -/
theorem quotientFieldSchubertUniversalFlag_rank_lift_iff
    {X : Over (NaiveOrthogonal.Base (A := K))}
    (f : X ⟶ NaiveOrthogonal.affineTest (A := K) (MvPolynomial (SchubertPivot.lowerIndex N) K)) :
    (∃! z : X ⟶ L.quotientFieldFlagSchubertReceiver D m hm K s (prefixReferences e)
      (fun ia => finrank K (s.get ia.1) - SchubertPivot.rankCount w ia.2.val (finrank K (s.get ia.1)) + 1),
      z ≫ L.quotientFieldFlagSchubertInclusion D m hm K s (prefixReferences e)
        (fun ia => finrank K (s.get ia.1) - SchubertPivot.rankCount w ia.2.val (finrank K (s.get ia.1)) + 1) =
      f ≫ L.quotientFieldSchubertMovingFlag D m hm K e
        (MvPolynomial (SchubertPivot.lowerIndex N) K) w (SchubertPivot.universalLower K N) s hs
        (SchubertPivot.universalLower_upper K N) (SchubertPivot.universalLower_diag K N)) ↔
    (∃! z : X ⟶ SchubertPivot.quotientObject K w, z ≫ SchubertPivot.quotientInclusion K w = f) := by
  let T := MvPolynomial (SchubertPivot.lowerIndex N) K
  constructor
  · intro h
    have hst := (L.quotientFieldFlagSchubert_lift_iff D m hm K s (prefixReferences e) _ X _).mp h
    apply (SchubertPivot.quotient_lift_iff K w X f).mpr
    intro a b rr cc
    by_cases hb : b.val = 0
    · have hj := (cc ⟨0,by omega⟩).property
      omega
    · let j : Fin N := ⟨b.val-1,by have := b.isLt; omega⟩
      obtain ⟨t,ht⟩ := hc j
      have htb : finrank K (s.get t) = b.val := by dsimp only [j] at ht; omega
      let ai : Fin (prefixReferences e).length := ⟨a.val,by simpa only [prefixReferences,List.length_ofFn] using a.isLt⟩
      let W := s.get t
      let U := (prefixReferences e).get ai
      let p := finrank K W - SchubertPivot.rankCount w a.val (finrank K W) + 1
      let c := L.quotientFieldSubspaceGraphBasis D m hm K U
      let d := L.quotientFieldSubspaceGraphBasis D m hm K W
      have hpref : leftSpace c = SchubertPrefix.space e a.val :=
        (adaptedBasis_leftSpace U).trans (prefixReferences_get e ai)
      have hh := hst (t,ai)
      have he := L.quotientFieldSchubertMovingFlag_test D m hm K e T w
        (SchubertPivot.universalLower K N) s hs
        (SchubertPivot.universalLower_upper K N) (SchubertPivot.universalLower_diag K N) f t
      rw [he] at hh
      have hv := (ownRank_prefix_lift_iff T e w W (SchubertPivot.universalLower K N)
        (SchubertPivot.universalLower_upper K N) (SchubertPivot.universalLower_diag K N)
        a.val p c hpref d X f).mp hh
      have hv' : DeterminantalRank.ideal (SchubertPivot.block (SchubertPivot.universalLower K N) w a.val b.val)
          (b.val-SchubertPivot.rankCount w a.val b.val+1) ≤
          RingHom.ker (NaiveOrthogonal.affineOverHomEquiv T X f).toRingHom := by
        have hI := congrArg (fun d : ℕ => DeterminantalRank.ideal
          (SchubertPivot.block (SchubertPivot.universalLower K N) w a.val d)
          (d-SchubertPivot.rankCount w a.val d+1)) htb
        exact hI ▸ hv
      exact (DeterminantalRank.ideal_le_ker_iff _ _ _).mp hv' rr cc
  · rintro ⟨g,hg,_⟩
    have h := L.quotientFieldSchubertQuotientFlag_prefix_lift D m hm K e w s hs g
    have he : g ≫ L.quotientFieldSchubertQuotientFlag D m hm K e w s hs =
        f ≫ L.quotientFieldSchubertMovingFlag D m hm K e T w
          (SchubertPivot.universalLower K N) s hs
          (SchubertPivot.universalLower_upper K N) (SchubertPivot.universalLower_diag K N) := by
      exact (Category.assoc g (SchubertPivot.quotientInclusion K w)
        (L.quotientFieldSchubertMovingFlag D m hm K e T w
          (SchubertPivot.universalLower K N) s hs
          (SchubertPivot.universalLower_upper K N) (SchubertPivot.universalLower_diag K N))).symm.trans
        (congrArg (fun q => q ≫ L.quotientFieldSchubertMovingFlag D m hm K e T w
          (SchubertPivot.universalLower K N) s hs
          (SchubertPivot.universalLower_upper K N) (SchubertPivot.universalLower_diag K N)) hg)
    exact he ▸ h

/-- The rank receiver restricted to the same receiving open in Z. -/
def quotientFieldSchubertCellObject := pullback (L.quotientFieldFlagSchubertInclusion D m hm K s (prefixReferences e) (fun ia => finrank K (s.get ia.1) - SchubertPivot.rankCount w ia.2.val (finrank K (s.get ia.1)) + 1)) (L.quotientFieldSchubertReceivingInclusion D m hm K e w s)

/-- The restriction retains the whole rank receiver. -/
def quotientFieldSchubertCellToReceiver :
    L.quotientFieldSchubertCellObject D m hm K e w s ⟶ L.quotientFieldFlagSchubertReceiver D m hm K s (prefixReferences e) (fun ia => finrank K (s.get ia.1) - SchubertPivot.rankCount w ia.2.val (finrank K (s.get ia.1)) + 1) := pullback.fst _ _

/-- The restriction retains the same receiving open. -/
def quotientFieldSchubertCellToReceiving :
    L.quotientFieldSchubertCellObject D m hm K e w s ⟶ L.quotientFieldSchubertReceivingOpen D m hm K e w s := pullback.snd _ _

/-- The cell inclusion into same Z. -/
def quotientFieldSchubertCellInclusion :
    L.quotientFieldSchubertCellObject D m hm K e w s ⟶
      L.quotientFieldFiniteFlagSpace D m hm K s :=
  L.quotientFieldSchubertCellToReceiving D m hm K e w s ≫ L.quotientFieldSchubertReceivingInclusion D m hm K e w s

/-- Both projections retain the exact Z-inclusion triangle. -/
theorem quotientFieldSchubertCell_condition :
    L.quotientFieldSchubertCellToReceiver D m hm K e w s ≫ (L.quotientFieldFlagSchubertInclusion D m hm K s (prefixReferences e) (fun ia => finrank K (s.get ia.1) - SchubertPivot.rankCount w ia.2.val (finrank K (s.get ia.1)) + 1)) =
      L.quotientFieldSchubertCellInclusion D m hm K e w s := pullback.condition

/-- The restriction is a whole closed immersion into the receiving open. -/
theorem quotientFieldSchubertCellToReceiving_closed :
    IsClosedImmersion (L.quotientFieldSchubertCellToReceiving D m hm K e w s).left := by
  have h := (IsPullback.of_hasPullback (L.quotientFieldFlagSchubertInclusion D m hm K s (prefixReferences e) (fun ia => finrank K (s.get ia.1) - SchubertPivot.rankCount w ia.2.val (finrank K (s.get ia.1)) + 1)) (L.quotientFieldSchubertReceivingInclusion D m hm K e w s)).map (Over.forget _)
  exact MorphismProperty.of_isPullback (P := @IsClosedImmersion) h
    (L.quotientFieldFlagSchubertInclusion_closed D m hm K s (prefixReferences e) _)

/-- Its other projection is an open immersion. -/
theorem quotientFieldSchubertCellToReceiver_open :
    IsOpenImmersion (L.quotientFieldSchubertCellToReceiver D m hm K e w s).left := by
  have h := (IsPullback.of_hasPullback (L.quotientFieldFlagSchubertInclusion D m hm K s (prefixReferences e) (fun ia => finrank K (s.get ia.1) - SchubertPivot.rankCount w ia.2.val (finrank K (s.get ia.1)) + 1)) (L.quotientFieldSchubertReceivingInclusion D m hm K e w s)).map (Over.forget _)
  exact MorphismProperty.of_isPullback (P := @IsOpenImmersion) h.flip
    (L.quotientFieldSchubertReceivingInclusion_open D m hm K e w s)

/-- The closed projection is a whole Mono over the base. -/
theorem quotientFieldSchubertCellToReceiving_mono :
    Mono (L.quotientFieldSchubertCellToReceiving D m hm K e w s) := by
  have := L.quotientFieldSchubertCellToReceiving_closed D m hm K e w s
  exact Over.mono_of_mono_left _
attribute [local instance] quotientFieldSchubertCellToReceiving_mono

/-- The cell inclusion is a whole Mono on every Scheme test. -/
theorem quotientFieldSchubertCellInclusion_mono :
    Mono (L.quotientFieldSchubertCellInclusion D m hm K e w s) := by
  have := L.quotientFieldSchubertReceivingInclusion_mono D m hm K e w s
  constructor
  intro X f g h
  apply (cancel_mono (L.quotientFieldSchubertCellToReceiving D m hm K e w s)).mp
  apply (cancel_mono (L.quotientFieldSchubertReceivingInclusion D m hm K e w s)).mp
  simpa only [Category.assoc,quotientFieldSchubertCellInclusion] using h
attribute [local instance] quotientFieldSchubertCellInclusion_mono

/-- The OLD whole pivot quotient maps regularly to the rank-receiver restriction. -/
def quotientFieldSchubertQuotientToCell :
    SchubertPivot.quotientObject K w ⟶ L.quotientFieldSchubertCellObject D m hm K e w s := by
  refine pullback.lift (L.quotientFieldSchubertQuotientToPrefix D m hm K e w s hs)
    (SchubertPivot.quotientInclusion K w ≫ L.quotientFieldSchubertMovingToReceiving D m hm K e w s (MvPolynomial (SchubertPivot.lowerIndex N) K) (SchubertPivot.universalLower K N) hs (SchubertPivot.universalLower_upper K N) (SchubertPivot.universalLower_diag K N)) ?_
  calc
    _ = L.quotientFieldSchubertQuotientFlag D m hm K e w s hs :=
      L.quotientFieldSchubertQuotientToPrefix_triangle D m hm K e w s hs
    _ = _ := by
      let g : AffineEtaleReduction.affine (A := K) (MvPolynomial (SchubertPivot.lowerIndex N) K) ⟶ L.quotientFieldSchubertReceivingOpen D m hm K e w s := L.quotientFieldSchubertMovingToReceiving D m hm K e w s (MvPolynomial (SchubertPivot.lowerIndex N) K) (SchubertPivot.universalLower K N) hs (SchubertPivot.universalLower_upper K N) (SchubertPivot.universalLower_diag K N)
      let G : AffineEtaleReduction.affine (A := K) (MvPolynomial (SchubertPivot.lowerIndex N) K) ⟶ L.quotientFieldFiniteFlagSpace D m hm K s := L.quotientFieldSchubertMovingFlag D m hm K e (MvPolynomial (SchubertPivot.lowerIndex N) K) w (SchubertPivot.universalLower K N) s hs (SchubertPivot.universalLower_upper K N) (SchubertPivot.universalLower_diag K N)
      have ht : g ≫ L.quotientFieldSchubertReceivingInclusion D m hm K e w s = G :=
        L.quotientFieldSchubertMovingToReceiving_triangle D m hm K e w s
          (MvPolynomial (SchubertPivot.lowerIndex N) K) (SchubertPivot.universalLower K N) hs
          (SchubertPivot.universalLower_upper K N) (SchubertPivot.universalLower_diag K N)
      exact ((Category.assoc (SchubertPivot.quotientInclusion K w) g (L.quotientFieldSchubertReceivingInclusion D m hm K e w s)).trans
        (congrArg (fun h => SchubertPivot.quotientInclusion K w ≫ h) ht)).symm

/-- The forward map retains the whole rank-receiver factor. -/
theorem quotientFieldSchubertQuotientToCell_receiver :
    L.quotientFieldSchubertQuotientToCell D m hm K e w s hs ≫
        L.quotientFieldSchubertCellToReceiver D m hm K e w s =
      L.quotientFieldSchubertQuotientToPrefix D m hm K e w s hs := pullback.lift_fst _ _ _

/-- The forward map retains the same receiving-open lift and whole quotient inclusion. -/
theorem quotientFieldSchubertQuotientToCell_receiving :
    L.quotientFieldSchubertQuotientToCell D m hm K e w s hs ≫
        L.quotientFieldSchubertCellToReceiving D m hm K e w s =
      SchubertPivot.quotientInclusion K w ≫ L.quotientFieldSchubertMovingToReceiving D m hm K e w s (MvPolynomial (SchubertPivot.lowerIndex N) K) (SchubertPivot.universalLower K N) hs (SchubertPivot.universalLower_upper K N) (SchubertPivot.universalLower_diag K N) := pullback.lift_snd _ _ _

/-- Its Z-inclusion is EXACTLY the old quotient flag map. -/
theorem quotientFieldSchubertQuotientToCell_triangle :
    L.quotientFieldSchubertQuotientToCell D m hm K e w s hs ≫
        L.quotientFieldSchubertCellInclusion D m hm K e w s =
      L.quotientFieldSchubertQuotientFlag D m hm K e w s hs := by
  rw [← L.quotientFieldSchubertCell_condition,← Category.assoc,
    L.quotientFieldSchubertQuotientToCell_receiver,
    L.quotientFieldSchubertQuotientToPrefix_triangle]

include hs in

/-- The restriction supplies all pivot equations internally and lifts uniquely to the OLD whole quotient. -/
theorem quotientFieldSchubertCellToQuotient_lift :
    ∃! z : L.quotientFieldSchubertCellObject D m hm K e w s ⟶ SchubertPivot.quotientObject K w,
      z ≫ SchubertPivot.quotientInclusion K w =
        L.quotientFieldSchubertCellToReceiving D m hm K e w s ≫
          L.quotientFieldSchubertRecovery D m hm K e w s hc := by
  let f := L.quotientFieldSchubertCellToReceiving D m hm K e w s ≫
    L.quotientFieldSchubertRecovery D m hm K e w s hc
  have he : f ≫ L.quotientFieldSchubertMovingFlag D m hm K e (MvPolynomial (SchubertPivot.lowerIndex N) K) w (SchubertPivot.universalLower K N) s hs (SchubertPivot.universalLower_upper K N) (SchubertPivot.universalLower_diag K N) =
      L.quotientFieldSchubertCellToReceiving D m hm K e w s ≫ L.quotientFieldSchubertReceivingInclusion D m hm K e w s :=
    (Category.assoc _ _ _).trans (congrArg
      (fun q => L.quotientFieldSchubertCellToReceiving D m hm K e w s ≫ q)
      (L.quotientFieldSchubertReceivingIso_triangles D m hm K e w s hs hc).2)
  have hclosed := L.quotientFieldFlagSchubertInclusion_closed D m hm K s (prefixReferences e) (fun ia => finrank K (s.get ia.1) - SchubertPivot.rankCount w ia.2.val (finrank K (s.get ia.1)) + 1)
  have : Mono (L.quotientFieldFlagSchubertInclusion D m hm K s (prefixReferences e) (fun ia => finrank K (s.get ia.1) - SchubertPivot.rankCount w ia.2.val (finrank K (s.get ia.1)) + 1)) := Over.mono_of_mono_left _
  have hr : ∃! z : L.quotientFieldSchubertCellObject D m hm K e w s ⟶ L.quotientFieldFlagSchubertReceiver D m hm K s (prefixReferences e) (fun ia => finrank K (s.get ia.1) - SchubertPivot.rankCount w ia.2.val (finrank K (s.get ia.1)) + 1),
      z ≫ (L.quotientFieldFlagSchubertInclusion D m hm K s (prefixReferences e) (fun ia => finrank K (s.get ia.1) - SchubertPivot.rankCount w ia.2.val (finrank K (s.get ia.1)) + 1)) = f ≫ L.quotientFieldSchubertMovingFlag D m hm K e (MvPolynomial (SchubertPivot.lowerIndex N) K) w (SchubertPivot.universalLower K N) s hs (SchubertPivot.universalLower_upper K N) (SchubertPivot.universalLower_diag K N) := by
    have hz := (L.quotientFieldSchubertCell_condition D m hm K e w s).trans he.symm
    exact ⟨L.quotientFieldSchubertCellToReceiver D m hm K e w s,hz,
      fun z hz' => (cancel_mono (L.quotientFieldFlagSchubertInclusion D m hm K s (prefixReferences e) (fun ia => finrank K (s.get ia.1) - SchubertPivot.rankCount w ia.2.val (finrank K (s.get ia.1)) + 1))).mp (hz'.trans hz.symm)⟩
  exact (L.quotientFieldSchubertUniversalFlag_rank_lift_iff D m hm K e w s hs hc f).mp hr

/-- Regular inverse from the restriction to the OLD whole pivot quotient. -/
def quotientFieldSchubertCellToQuotient :
    L.quotientFieldSchubertCellObject D m hm K e w s ⟶ SchubertPivot.quotientObject K w :=
  (L.quotientFieldSchubertCellToQuotient_lift D m hm K e w s hs hc).choose

/-- The inverse retains the whole quotient inclusion and the old recovery map. -/
theorem quotientFieldSchubertCellToQuotient_triangle :
    L.quotientFieldSchubertCellToQuotient D m hm K e w s hs hc ≫
        SchubertPivot.quotientInclusion K w =
      L.quotientFieldSchubertCellToReceiving D m hm K e w s ≫
        L.quotientFieldSchubertRecovery D m hm K e w s hc :=
  (L.quotientFieldSchubertCellToQuotient_lift D m hm K e w s hs hc).choose_spec.1

/-- Both inverse equations identify the OLD whole pivot quotient with the restriction. -/
def quotientFieldSchubertQuotientCellIso :
    SchubertPivot.quotientObject K w ≅ L.quotientFieldSchubertCellObject D m hm K e w s := by
  let g : AffineEtaleReduction.affine (A := K) (MvPolynomial (SchubertPivot.lowerIndex N) K) ⟶ L.quotientFieldSchubertReceivingOpen D m hm K e w s := L.quotientFieldSchubertMovingToReceiving D m hm K e w s (MvPolynomial (SchubertPivot.lowerIndex N) K) (SchubertPivot.universalLower K N) hs (SchubertPivot.universalLower_upper K N) (SchubertPivot.universalLower_diag K N)
  let r : L.quotientFieldSchubertReceivingOpen D m hm K e w s ⟶ AffineEtaleReduction.affine (A := K) (MvPolynomial (SchubertPivot.lowerIndex N) K) := L.quotientFieldSchubertRecovery D m hm K e w s hc
  let a := L.quotientFieldSchubertQuotientToCell D m hm K e w s hs
  let b := L.quotientFieldSchubertCellToQuotient D m hm K e w s hs hc
  let u := L.quotientFieldSchubertCellToReceiving D m hm K e w s
  let i := SchubertPivot.quotientInclusion K w
  have ha : a ≫ u = i ≫ g := L.quotientFieldSchubertQuotientToCell_receiving D m hm K e w s hs
  have hb : b ≫ i = u ≫ r := L.quotientFieldSchubertCellToQuotient_triangle D m hm K e w s hs hc
  have hl : g ≫ r = 𝟙 _ := L.quotientFieldSchubertRecovery_left D m hm K e w s hs hc
  have hr : r ≫ g = 𝟙 _ :=
    (L.quotientFieldSchubertReceivingIso D m hm K e w s hs hc).inv_hom_id
  have := SchubertPivot.quotientInclusion_closed K w
  have : Mono i := Over.mono_of_mono_left _
  have : Mono u := L.quotientFieldSchubertCellToReceiving_mono D m hm K e w s
  refine { hom := a, inv := b, hom_inv_id := ?_, inv_hom_id := ?_ }
  · apply (cancel_mono i).mp
    rw [Category.assoc,hb,← Category.assoc,ha,Category.assoc,hl,Category.comp_id,Category.id_comp]
  · apply (cancel_mono u).mp
    rw [Category.assoc,ha,← Category.assoc,hb,Category.assoc,hr,Category.comp_id,Category.id_comp]

/-- The restriction has inversion-coordinate affine Scheme presentation. -/
def quotientFieldSchubertCellIso :
    L.quotientFieldSchubertCellObject D m hm K e w s ≅
      AffineEtaleReduction.affine (A := K) (MvPolynomial (SchubertPivot.inversionIndex w) K) :=
  (L.quotientFieldSchubertQuotientCellIso D m hm K e w s hs hc).symm ≪≫ SchubertPivot.quotientIso K w

/-- Both triangles retain the inversion flag map into same Z. -/
theorem quotientFieldSchubertCellIso_triangles :
    (L.quotientFieldSchubertCellIso D m hm K e w s hs hc).inv ≫
        L.quotientFieldSchubertCellInclusion D m hm K e w s =
      L.quotientFieldSchubertInversionFlag D m hm K e w s hs ∧
    (L.quotientFieldSchubertCellIso D m hm K e w s hs hc).hom ≫
        L.quotientFieldSchubertInversionFlag D m hm K e w s hs =
      L.quotientFieldSchubertCellInclusion D m hm K e w s := by
  have he : (L.quotientFieldSchubertCellIso D m hm K e w s hs hc).inv ≫
      L.quotientFieldSchubertCellInclusion D m hm K e w s =
        L.quotientFieldSchubertInversionFlag D m hm K e w s hs := by
    change ((SchubertPivot.quotientIso K w).inv ≫
      L.quotientFieldSchubertQuotientToCell D m hm K e w s hs) ≫ _ = _
    rw [Category.assoc,L.quotientFieldSchubertQuotientToCell_triangle]
    exact L.quotientFieldSchubertQuotientFlag_triangle D m hm K e w s hs
  refine ⟨he,?_⟩
  apply (cancel_epi (L.quotientFieldSchubertCellIso D m hm K e w s hs hc).inv).mp
  rw [Iso.inv_hom_id_assoc,he]

include hs hc in
/-- The rank-receiver restriction is natively affine, with no radicalization. -/
theorem quotientFieldSchubertCell_affine :
    IsAffine (L.quotientFieldSchubertCellObject D m hm K e w s).left := by
  let i : (L.quotientFieldSchubertCellObject D m hm K e w s).left ≅
      Spec (CommRingCat.of (MvPolynomial (SchubertPivot.inversionIndex w) K)) :=
    (Over.forget _).mapIso (L.quotientFieldSchubertCellIso D m hm K e w s hs hc)
  exact IsAffine.of_isIso i.hom

/-- The restriction inclusion is an immersion into same Z. -/
theorem quotientFieldSchubertCellInclusion_immersion :
    IsImmersion (L.quotientFieldSchubertCellInclusion D m hm K e w s).left := by
  have := L.quotientFieldSchubertCellToReceiving_closed D m hm K e w s
  have := L.quotientFieldSchubertReceivingInclusion_open D m hm K e w s
  change IsImmersion ((L.quotientFieldSchubertCellToReceiving D m hm K e w s).left ≫
    (L.quotientFieldSchubertReceivingInclusion D m hm K e w s).left)
  infer_instance

include hc in
/-- The inversion flag map is now an immersion, through the affine cell. -/
theorem quotientFieldSchubertInversionFlag_immersion :
    IsImmersion (L.quotientFieldSchubertInversionFlag D m hm K e w s hs).left := by
  have he := congrArg (fun f => f.left)
    (L.quotientFieldSchubertCellIso_triangles D m hm K e w s hs hc).1
  rw [← he]
  change IsImmersion ((L.quotientFieldSchubertCellIso D m hm K e w s hs hc).inv.left ≫
    (L.quotientFieldSchubertCellInclusion D m hm K e w s).left)
  have := L.quotientFieldSchubertCellInclusion_immersion D m hm K e w s
  infer_instance

/-- On every Scheme, the cell is EXACTLY the intersection of the rank receiver and receiving open. -/
theorem quotientFieldSchubertCell_lift_iff
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (x : X ⟶ L.quotientFieldFiniteFlagSpace D m hm K s) :
    (∃! z : X ⟶ L.quotientFieldSchubertCellObject D m hm K e w s,
      z ≫ L.quotientFieldSchubertCellInclusion D m hm K e w s = x) ↔
    (∃! r : X ⟶ L.quotientFieldFlagSchubertReceiver D m hm K s (prefixReferences e) (fun ia => finrank K (s.get ia.1) - SchubertPivot.rankCount w ia.2.val (finrank K (s.get ia.1)) + 1), r ≫ (L.quotientFieldFlagSchubertInclusion D m hm K s (prefixReferences e) (fun ia => finrank K (s.get ia.1) - SchubertPivot.rankCount w ia.2.val (finrank K (s.get ia.1)) + 1)) = x) ∧
    (∃! u : X ⟶ L.quotientFieldSchubertReceivingOpen D m hm K e w s, u ≫ (L.quotientFieldSchubertReceivingInclusion D m hm K e w s) = x) := by
  have := L.quotientFieldFlagSchubertInclusion_closed D m hm K s (prefixReferences e) (fun ia => finrank K (s.get ia.1) - SchubertPivot.rankCount w ia.2.val (finrank K (s.get ia.1)) + 1)
  have : Mono (L.quotientFieldFlagSchubertInclusion D m hm K s (prefixReferences e) (fun ia => finrank K (s.get ia.1) - SchubertPivot.rankCount w ia.2.val (finrank K (s.get ia.1)) + 1)) := Over.mono_of_mono_left _
  have := L.quotientFieldSchubertReceivingInclusion_mono D m hm K e w s
  constructor
  · rintro ⟨z,hz,_⟩
    have hr : (z ≫ L.quotientFieldSchubertCellToReceiver D m hm K e w s) ≫ (L.quotientFieldFlagSchubertInclusion D m hm K s (prefixReferences e) (fun ia => finrank K (s.get ia.1) - SchubertPivot.rankCount w ia.2.val (finrank K (s.get ia.1)) + 1)) = x := by
      rw [Category.assoc,L.quotientFieldSchubertCell_condition]
      exact hz
    have hu : (z ≫ L.quotientFieldSchubertCellToReceiving D m hm K e w s) ≫ (L.quotientFieldSchubertReceivingInclusion D m hm K e w s) = x := by
      simpa only [Category.assoc,quotientFieldSchubertCellInclusion] using hz
    exact ⟨⟨_,hr,fun r h => (cancel_mono (L.quotientFieldFlagSchubertInclusion D m hm K s (prefixReferences e) (fun ia => finrank K (s.get ia.1) - SchubertPivot.rankCount w ia.2.val (finrank K (s.get ia.1)) + 1))).mp (h.trans hr.symm)⟩,
      ⟨_,hu,fun u h => (cancel_mono (L.quotientFieldSchubertReceivingInclusion D m hm K e w s)).mp (h.trans hu.symm)⟩⟩
  · rintro ⟨⟨r,hr,_⟩,⟨u,hu,_⟩⟩
    let z : X ⟶ L.quotientFieldSchubertCellObject D m hm K e w s := pullback.lift r u (hr.trans hu.symm)
    have hp : z ≫ L.quotientFieldSchubertCellToReceiving D m hm K e w s = u := pullback.lift_snd _ _ _
    have hz : z ≫ L.quotientFieldSchubertCellInclusion D m hm K e w s = x :=
      (Category.assoc _ _ _).symm.trans ((congrArg (fun v => v ≫ (L.quotientFieldSchubertReceivingInclusion D m hm K e w s)) hp).trans hu)
    exact ⟨z,hz,fun a ha => (cancel_mono (L.quotientFieldSchubertCellInclusion D m hm K e w s)).mp (ha.trans hz.symm)⟩

include hc in
/-- Whole image equality for the inversion flag on every Scheme test, without reducedness or radicalization. -/
theorem quotientFieldSchubertInversionFlag_cell_lift_iff
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (x : X ⟶ L.quotientFieldFiniteFlagSpace D m hm K s) :
    (∃! a : X ⟶ AffineEtaleReduction.affine (A := K) (MvPolynomial (SchubertPivot.inversionIndex w) K),
      a ≫ L.quotientFieldSchubertInversionFlag D m hm K e w s hs = x) ↔
    (∃! r : X ⟶ L.quotientFieldFlagSchubertReceiver D m hm K s (prefixReferences e) (fun ia => finrank K (s.get ia.1) - SchubertPivot.rankCount w ia.2.val (finrank K (s.get ia.1)) + 1), r ≫ (L.quotientFieldFlagSchubertInclusion D m hm K s (prefixReferences e) (fun ia => finrank K (s.get ia.1) - SchubertPivot.rankCount w ia.2.val (finrank K (s.get ia.1)) + 1)) = x) ∧
    (∃! u : X ⟶ L.quotientFieldSchubertReceivingOpen D m hm K e w s, u ≫ (L.quotientFieldSchubertReceivingInclusion D m hm K e w s) = x) := by
  have hIso :
      (∃! a : X ⟶ AffineEtaleReduction.affine (A := K) (MvPolynomial (SchubertPivot.inversionIndex w) K),
        a ≫ L.quotientFieldSchubertInversionFlag D m hm K e w s hs = x) ↔
      (∃! z : X ⟶ L.quotientFieldSchubertCellObject D m hm K e w s,
        z ≫ L.quotientFieldSchubertCellInclusion D m hm K e w s = x) := by
    constructor
    · rintro ⟨a,ha,_⟩
      have hz : (a ≫ (L.quotientFieldSchubertCellIso D m hm K e w s hs hc).inv) ≫
          L.quotientFieldSchubertCellInclusion D m hm K e w s = x :=
        (Category.assoc _ _ _).trans ((congrArg (fun f => a ≫ f)
          (L.quotientFieldSchubertCellIso_triangles D m hm K e w s hs hc).1).trans ha)
      exact ⟨_,hz,fun z h => (cancel_mono (L.quotientFieldSchubertCellInclusion D m hm K e w s)).mp (h.trans hz.symm)⟩
    · rintro ⟨z,hz,_⟩
      have := L.quotientFieldSchubertInversionFlag_mono D m hm K e w s hs hc
      have ha : (z ≫ (L.quotientFieldSchubertCellIso D m hm K e w s hs hc).hom) ≫
          L.quotientFieldSchubertInversionFlag D m hm K e w s hs = x :=
        (Category.assoc _ _ _).trans ((congrArg (fun f => z ≫ f)
          (L.quotientFieldSchubertCellIso_triangles D m hm K e w s hs hc).2).trans hz)
      exact ⟨_,ha,fun a h => (cancel_mono (L.quotientFieldSchubertInversionFlag D m hm K e w s hs)).mp (h.trans ha.symm)⟩
  exact hIso.trans (L.quotientFieldSchubertCell_lift_iff D m hm K e w s X x)

/-- Same chosen Borel supplies complete-profile affine cells with both triangles internally.
No cell, inverse, rank-receiver, completeness or affineness certificate is supplied. -/
theorem quotientFieldBorelSchubertCells_affine :
    ∃ N : ℕ, ∃ e : Basis (Fin N) K (L.quotientFieldBorelLineIndex D m hm K → K),
      (∀ a : Fin (N+1), SchubertPrefix.space e a.val ∈ L.quotientFieldBorelChevalleyFlag D m hm K) ∧
      ∃ hs : (L.quotientFieldBorelChevalleyFlag D m hm K).Pairwise (· ≤ ·),
      ∃ hc : ∀ j : Fin N, ∃ t : Fin (L.quotientFieldBorelChevalleyFlag D m hm K).length,
          finrank K ((L.quotientFieldBorelChevalleyFlag D m hm K).get t) = j.val+1,
      ∀ w : Equiv.Perm (Fin N),
        IsAffine (L.quotientFieldSchubertCellObject D m hm K e w
          (L.quotientFieldBorelChevalleyFlag D m hm K)).left ∧
        (L.quotientFieldSchubertCellIso D m hm K e w
          (L.quotientFieldBorelChevalleyFlag D m hm K) hs hc).inv ≫
            L.quotientFieldSchubertCellInclusion D m hm K e w
              (L.quotientFieldBorelChevalleyFlag D m hm K) =
          L.quotientFieldSchubertInversionFlag D m hm K e w
            (L.quotientFieldBorelChevalleyFlag D m hm K) hs ∧
        (L.quotientFieldSchubertCellIso D m hm K e w
          (L.quotientFieldBorelChevalleyFlag D m hm K) hs hc).hom ≫
            L.quotientFieldSchubertInversionFlag D m hm K e w
              (L.quotientFieldBorelChevalleyFlag D m hm K) hs =
          L.quotientFieldSchubertCellInclusion D m hm K e w
            (L.quotientFieldBorelChevalleyFlag D m hm K) := by
  obtain ⟨N,e,he,hs,hc,_⟩ := L.quotientFieldBorelSchubertRecovery D m hm K
  exact ⟨N,e,he,hs,hc,fun w =>
    ⟨L.quotientFieldSchubertCell_affine D m hm K e w _ hs hc,
     (L.quotientFieldSchubertCellIso_triangles D m hm K e w _ hs hc).1,
     (L.quotientFieldSchubertCellIso_triangles D m hm K e w _ hs hc).2⟩⟩

end LocalDensityMass.BasedLattice
