import LocalDensityMass.Foundations.FlagVarieties.SchubertCells.FlagSchubertChartIndex

/-! Receiving pivot opens and whole recovery of the complete-profile coordinates.
No surjectivity, affine cell, filtration or fixed point is asserted. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module TensorProduct
open MonoidalCategory CartesianMonoidalCategory
open scoped BigOperators TensorProduct
universe u
namespace LocalDensityMass.SchubertRecovery
open SchubertNormalization
variable {R : Type u} [CommRing R] {n : ℕ}

/-- The last leading column is the literal last standard vector. -/
theorem leading_last (L : Matrix (Fin n) (Fin n) R)
    (hup : ∀ i j, i < j → L i j = 0) (hd : ∀ i, L i i = 1) (j : Fin n) :
    (leading L (j.val+1)).mulVec (Pi.single ⟨j,by omega⟩ 1) =
      Pi.single ⟨j,by omega⟩ 1 := by
  ext i
  simp only [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply]
  by_cases h : i.val = j
  · have hi : i = ⟨j,by omega⟩ := Subtype.ext h
    rw [hi]
    simp [leading,hd]
  · have hij : i.val < j := by change i.val.val < j.val; have := i.property; omega
    simp [leading,hup _ _ hij,Subtype.ext_iff,h]

/-- The literal inverse leading square fixes that same last standard vector. -/
theorem inverse_leading_last (L : Matrix (Fin n) (Fin n) R)
    (hup : ∀ i j, i < j → L i j = 0) (hd : ∀ i, L i i = 1) (j : Fin n) :
    (leading L (j.val+1))⁻¹.mulVec (Pi.single ⟨j,by omega⟩ 1) =
      Pi.single ⟨j,by omega⟩ 1 := by
  calc
    _ = (leading L (j.val+1))⁻¹.mulVec
        ((leading L (j.val+1)).mulVec (Pi.single ⟨j,by omega⟩ 1)) :=
      congrArg (leading L (j.val+1))⁻¹.mulVec (leading_last L hup hd j).symm
    _ = _ := by
      rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ (leading_unit L hup hd _),Matrix.one_mulVec]

/-- Each lower entry is exactly the last normalized graph column at its successor stage. -/
theorem normalized_last (L : Matrix (Fin n) (Fin n) R)
    (hup : ∀ i j, i < j → L i j = 0) (hd : ∀ i, L i i = 1)
    (i j : Fin n) (h : j < i) :
    normalized L (j.val+1) ⟨i,by omega⟩ ⟨j,by omega⟩ = L i j := by
  have he := congrArg (fun v => (tail L (j.val+1)).mulVec v ⟨i,by omega⟩)
    (inverse_leading_last L hup hd j)
  rw [Matrix.mulVec_mulVec] at he
  simpa [Matrix.mulVec_single,normalized,tail] using he

/-- All successor-stage normalized columns determine the whole lower-unitriangular matrix. -/
theorem matrix_ext (L M : Matrix (Fin n) (Fin n) R)
    (hL : ∀ i j, i < j → L i j = 0) (dL : ∀ i, L i i = 1)
    (hM : ∀ i j, i < j → M i j = 0) (dM : ∀ i, M i i = 1)
    (h : ∀ j : Fin n, normalized L (j.val+1) = normalized M (j.val+1)) : L = M := by
  ext i j
  rcases lt_trichotomy i j with hij | hij | hij
  · rw [hL _ _ hij,hM _ _ hij]
  · subst j; rw [dL,dM]
  · exact (normalized_last L hL dL i j hij).symm.trans
      ((congrArg (fun A => A ⟨i,by omega⟩ ⟨j,by omega⟩) (h j)).trans
        (normalized_last M hM dM i j hij))

/-- The fixed coordinate prefix has its exact rank, including both end cutoffs. -/
theorem prefix_finrank {k V : Type u} [Field k] [AddCommGroup V] [Module k V]
    (e : Basis (Fin n) k V) (a : Fin (n+1)) :
    finrank k (SchubertPrefix.space e a.val) = a.val := by
  have hs : {v | ∃ i : Fin n, i.val < a.val ∧ e i = v} =
      Set.range (fun i : SchubertPivot.column (n := n) a.val => e i.val) := by
    ext v
    constructor
    · rintro ⟨i,hi,rfl⟩; exact ⟨⟨i,hi⟩,rfl⟩
    · rintro ⟨i,rfl⟩; exact ⟨i.val,i.property,rfl⟩
  rw [SchubertPrefix.space,hs]
  exact (finrank_span_eq_card
    (e.linearIndependent.comp Subtype.val Subtype.val_injective)).trans (SchubertPivot.prefix_card a)

end LocalDensityMass.SchubertRecovery

namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory SubspaceGraphChart.basisGluedChartOver_open
open SchubertChartIndex SchubertStageIncidence SchubertNormalization SubspaceGraphChart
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

/-- Simultaneous receiving chart open in same Z, with every rank. -/
def quotientFieldSchubertReceivingOpen :=
  FiniteIncidenceLocus.object (L.quotientFieldFiniteFlagSpace D m hm K s)
    (L.quotientFieldFiniteFlagGraph D m hm K s)
    (fun t => object K (Fin (finrank K (s.get t))) (Fin (finrank K (complement (s.get t)))))
    (fun t => basisGluedChartOver (ownRankBasis e w (s.get t)))
    (L.quotientFieldFiniteFlagProjection D m hm K s)

/-- The receiving open retains the inclusion into same Z. -/
def quotientFieldSchubertReceivingInclusion :
    L.quotientFieldSchubertReceivingOpen D m hm K e w s ⟶
      L.quotientFieldFiniteFlagSpace D m hm K s :=
  FiniteIncidenceLocus.inclusion _ _ _ _ _

/-- Each receiving graph coordinate is a regular chart map. -/
def quotientFieldSchubertReceivingChart (t : Fin s.length) :
    L.quotientFieldSchubertReceivingOpen D m hm K e w s ⟶
      object K (Fin (finrank K (s.get t))) (Fin (finrank K (complement (s.get t)))) :=
  FiniteIncidenceLocus.piece _ _ _ _ _ t

/-- The receiving chart has the projection triangle. -/
theorem quotientFieldSchubertReceivingChart_triangle (t : Fin s.length) :
    L.quotientFieldSchubertReceivingChart D m hm K e w s t ≫
        basisGluedChartOver (ownRankBasis e w (s.get t)) =
      L.quotientFieldSchubertReceivingInclusion D m hm K e w s ≫
        L.quotientFieldFiniteFlagProjection D m hm K s t :=
  FiniteIncidenceLocus.piece_triangle _ _ _ _ _ t

/-- This finite chart intersection is natively open. It is not the Schubert cell. -/
theorem quotientFieldSchubertReceivingInclusion_open :
    IsOpenImmersion (L.quotientFieldSchubertReceivingInclusion D m hm K e w s).left := by
  let j := fun t : Fin s.length => basisGluedChartOver (ownRankBasis e w (s.get t))
  let r := L.quotientFieldFiniteFlagProjection D m hm K s
  have h := (IsPullback.of_hasPullback (CategoryTheory.Limits.Pi.map j)
    (CategoryTheory.Limits.Pi.lift r)).map (Over.forget _)
  exact MorphismProperty.of_isPullback (P := @IsOpenImmersion) h
    (FiniteSchemeProductInclusion.property (@IsOpenImmersion) j
      (fun t => basisGluedChartOver_open _))

/-- The receiving inclusion is a whole monomorphism. -/
theorem quotientFieldSchubertReceivingInclusion_mono :
    Mono (L.quotientFieldSchubertReceivingInclusion D m hm K e w s) := by
  have (t : Fin s.length) : Mono (basisGluedChartOver (ownRankBasis e w (s.get t))) := Over.mono_of_mono_left _
  exact FiniteIncidenceLocus.inclusion_mono _ _ _ _ _
attribute [local instance] quotientFieldSchubertReceivingInclusion_mono

/-- Every Scheme lifts uniquely to the receiving open exactly when every chart lifts. -/
theorem quotientFieldSchubertReceiving_lift_iff
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (x : X ⟶ L.quotientFieldFiniteFlagSpace D m hm K s) :
    (∃! z : X ⟶ L.quotientFieldSchubertReceivingOpen D m hm K e w s,
      z ≫ L.quotientFieldSchubertReceivingInclusion D m hm K e w s = x) ↔
    ∀ t, ∃! q : X ⟶ object K (Fin (finrank K (s.get t))) (Fin (finrank K (complement (s.get t)))),
      q ≫ basisGluedChartOver (ownRankBasis e w (s.get t)) =
        x ≫ L.quotientFieldFiniteFlagProjection D m hm K s t :=
by
  have (t : Fin s.length) : Mono (basisGluedChartOver (ownRankBasis e w (s.get t))) := Over.mono_of_mono_left _
  exact FiniteIncidenceLocus.lift_iff _ _ _ _ _ X x

variable (T : Type u) [CommRing T] [Algebra K T] (M : Matrix (Fin N) (Fin N) T)
  (hs : s.Pairwise (· ≤ ·)) (hup : ∀ i j, i < j → M i j = 0) (hd : ∀ i, M i i = 1)

/-- The moving flag lies wholly in this same receiving open on every Scheme test. -/
theorem quotientFieldSchubertMovingFlag_receiving_lift
    {X : Over (NaiveOrthogonal.Base (A := K))} (f : X ⟶ NaiveOrthogonal.affineTest (A := K) T) :
    ∃! z : X ⟶ L.quotientFieldSchubertReceivingOpen D m hm K e w s,
      z ≫ L.quotientFieldSchubertReceivingInclusion D m hm K e w s =
        f ≫ L.quotientFieldSchubertMovingFlag D m hm K e T w M s hs hup hd := by
  apply (L.quotientFieldSchubertReceiving_lift_iff D m hm K e w s X _).mpr
  intro t
  have : Mono (basisGluedChartOver (ownRankBasis e w (s.get t))) := Over.mono_of_mono_left _
  have he : (f ≫ L.quotientFieldSchubertMovingFlag D m hm K e T w M s hs hup hd) ≫
      L.quotientFieldFiniteFlagProjection D m hm K s t =
      (f ≫ ownRankPoint T e (s.get t) M) ≫ basisGluedChartOver (ownRankBasis e w (s.get t)) := by
    rw [Category.assoc,L.quotientFieldSchubertMovingFlag_projection,ownRankFamily_classifier,Category.assoc]
  exact ⟨_,he.symm,fun q hq => (cancel_mono (basisGluedChartOver (ownRankBasis e w (s.get t)))).mp (hq.trans he)⟩

/-- Regular forward map into the receiving pivot open. -/
def quotientFieldSchubertMovingToReceiving :
    NaiveOrthogonal.affineTest (A := K) T ⟶
      L.quotientFieldSchubertReceivingOpen D m hm K e w s :=
  (L.quotientFieldSchubertMovingFlag_receiving_lift D m hm K e w s T M hs hup hd (𝟙 _)).choose

/-- The regular receiving lift keeps the exact flag map. -/
theorem quotientFieldSchubertMovingToReceiving_triangle :
    L.quotientFieldSchubertMovingToReceiving D m hm K e w s T M hs hup hd ≫
        L.quotientFieldSchubertReceivingInclusion D m hm K e w s =
      L.quotientFieldSchubertMovingFlag D m hm K e T w M s hs hup hd := by
  simpa only [quotientFieldSchubertMovingToReceiving,Category.id_comp] using
    (L.quotientFieldSchubertMovingFlag_receiving_lift D m hm K e w s T M hs hup hd (𝟙 _)).choose_spec.1

/-- Every chart of the regular receiving lift is its exact old own-rank point. -/
theorem quotientFieldSchubertMovingToReceiving_chart (t : Fin s.length) :
    L.quotientFieldSchubertMovingToReceiving D m hm K e w s T M hs hup hd ≫
        L.quotientFieldSchubertReceivingChart D m hm K e w s t =
      ownRankPoint T e (s.get t) M := by
  have : Mono (basisGluedChartOver (ownRankBasis e w (s.get t))) := Over.mono_of_mono_left _
  apply (cancel_mono (basisGluedChartOver (ownRankBasis e w (s.get t)))).mp
  rw [Category.assoc,L.quotientFieldSchubertReceivingChart_triangle,← Category.assoc,
    L.quotientFieldSchubertMovingToReceiving_triangle,
    L.quotientFieldSchubertMovingFlag_projection,ownRankFamily_classifier]

variable (hc : ∀ j : Fin N, ∃ t : Fin s.length, finrank K (s.get t) = j.val+1)

/-- A lower coordinate is a regular chart coefficient at its successor rank. -/
def quotientFieldSchubertRecoverCoordinate
    {X : Over (NaiveOrthogonal.Base (A := K))}
    (q : X ⟶ L.quotientFieldSchubertReceivingOpen D m hm K e w s)
    (ij : SchubertPivot.lowerIndex N) : NaiveOrthogonal.globalRing X := by
  let t := (hc ij.val.2).choose
  have ht : finrank K (s.get t) = ij.val.2.val+1 := (hc ij.val.2).choose_spec
  exact coordinates (q ≫ L.quotientFieldSchubertReceivingChart D m hm K e w s t)
    (suffixRankEquiv e (s.get t) ⟨ij.val.1,by have := ij.property; change ij.val.2.val < ij.val.1.val at this; omega⟩)
    (columnRankEquiv e (s.get t) ⟨ij.val.2,by omega⟩)

/-- The recovered coordinate commutes with every scheme test. -/
theorem quotientFieldSchubertRecoverCoordinate_test
    {X Y : Over (NaiveOrthogonal.Base (A := K))} (f : X ⟶ Y)
    (q : Y ⟶ L.quotientFieldSchubertReceivingOpen D m hm K e w s)
    (ij : SchubertPivot.lowerIndex N) :
    L.quotientFieldSchubertRecoverCoordinate D m hm K e w s hc (f ≫ q) ij =
      NaiveOrthogonal.globalPullback f
        (L.quotientFieldSchubertRecoverCoordinate D m hm K e w s hc q ij) := by
  unfold quotientFieldSchubertRecoverCoordinate
  dsimp only
  rw [Category.assoc,coordinates_precompose]
  rfl

/-- Every moving test recovers the lower matrix entry, without reducedness. -/
theorem quotientFieldSchubertRecoverCoordinate_moving
    {X : Over (NaiveOrthogonal.Base (A := K))} (f : X ⟶ NaiveOrthogonal.affineTest (A := K) T)
    (ij : SchubertPivot.lowerIndex N) :
    L.quotientFieldSchubertRecoverCoordinate D m hm K e w s hc
      (f ≫ L.quotientFieldSchubertMovingToReceiving D m hm K e w s T M hs hup hd) ij =
      NaiveOrthogonal.affineOverHomEquiv T X f (M ij.val.1 ij.val.2) := by
  unfold quotientFieldSchubertRecoverCoordinate
  dsimp only
  rw [Category.assoc,L.quotientFieldSchubertMovingToReceiving_chart]
  unfold ownRankPoint
  rw [← relabelPoint_test,relabelPoint_coordinates,affinePoint_coordinates_test]
  simp only [Matrix.submatrix_apply,Equiv.symm_apply_apply,Matrix.map_apply]
  apply congrArg (NaiveOrthogonal.affineOverHomEquiv T X f)
  have ht := (hc ij.val.2).choose_spec
  have he (b : ℕ) (hb : b = ij.val.2.val+1)
      (hi : b ≤ ij.val.1.val) (hj : ij.val.2.val < b) :
      normalized M b ⟨ij.val.1,hi⟩ ⟨ij.val.2,hj⟩ = M ij.val.1 ij.val.2 := by
    subst b
    exact SchubertRecovery.normalized_last M hup hd _ _ ij.property
  exact he _ ht _ _

/-- Regular coordinate recovery from the receiving open to the lower affine space.
The completeness premise is required here. No right inverse is asserted. -/
def quotientFieldSchubertRecovery :
    L.quotientFieldSchubertReceivingOpen D m hm K e w s ⟶
      NaiveOrthogonal.affineTest (A := K) (MvPolynomial (SchubertPivot.lowerIndex N) K) :=
  (NaiveOrthogonal.affineOverHomEquiv _ _).symm
    (MvPolynomial.aeval (L.quotientFieldSchubertRecoverCoordinate D m hm K e w s hc (𝟙 _)))

/-- Every receiving Scheme has the literal recovered polynomial variable. -/
theorem quotientFieldSchubertRecovery_variable
    {X : Over (NaiveOrthogonal.Base (A := K))}
    (q : X ⟶ L.quotientFieldSchubertReceivingOpen D m hm K e w s)
    (ij : SchubertPivot.lowerIndex N) :
    NaiveOrthogonal.affineOverHomEquiv (MvPolynomial (SchubertPivot.lowerIndex N) K) X
      (q ≫ L.quotientFieldSchubertRecovery D m hm K e w s hc) (MvPolynomial.X ij) =
        L.quotientFieldSchubertRecoverCoordinate D m hm K e w s hc q ij := by
  have he := NaiveOrthogonal.affineOverHomEquiv_comp
    (MvPolynomial (SchubertPivot.lowerIndex N) K) q
    (L.quotientFieldSchubertRecovery D m hm K e w s hc)
  have hr : NaiveOrthogonal.affineOverHomEquiv _ _
      (L.quotientFieldSchubertRecovery D m hm K e w s hc) =
        MvPolynomial.aeval (L.quotientFieldSchubertRecoverCoordinate D m hm K e w s hc (𝟙 _)) :=
    (NaiveOrthogonal.affineOverHomEquiv _ _).apply_symm_apply _
  calc
    _ = NaiveOrthogonal.globalPullback q
        (NaiveOrthogonal.affineOverHomEquiv _ _
          (L.quotientFieldSchubertRecovery D m hm K e w s hc) (MvPolynomial.X ij)) :=
      congrArg (fun φ => φ (MvPolynomial.X ij)) he
    _ = NaiveOrthogonal.globalPullback q
        (MvPolynomial.aeval (L.quotientFieldSchubertRecoverCoordinate D m hm K e w s hc (𝟙 _))
          (MvPolynomial.X ij)) := congrArg (fun φ => NaiveOrthogonal.globalPullback q (φ (MvPolynomial.X ij))) hr
    _ = _ := by
      rw [MvPolynomial.aeval_X]
      simpa only [Category.comp_id] using
        (L.quotientFieldSchubertRecoverCoordinate_test D m hm K e w s hc q (𝟙 _) ij).symm

/-- Whole coordinate recovery is a left inverse on every test of the universal moving flag. -/
theorem quotientFieldSchubertRecovery_left_test
    {X : Over (NaiveOrthogonal.Base (A := K))}
    (f : X ⟶ NaiveOrthogonal.affineTest (A := K) (MvPolynomial (SchubertPivot.lowerIndex N) K)) :
    (f ≫ L.quotientFieldSchubertMovingToReceiving D m hm K e w s
      (MvPolynomial (SchubertPivot.lowerIndex N) K) (SchubertPivot.universalLower K N) hs
      (SchubertPivot.universalLower_upper K N) (SchubertPivot.universalLower_diag K N)) ≫
        L.quotientFieldSchubertRecovery D m hm K e w s hc = f := by
  apply (NaiveOrthogonal.affineOverHomEquiv _ X).injective
  apply MvPolynomial.algHom_ext
  intro ij
  exact (L.quotientFieldSchubertRecovery_variable D m hm K e w s hc _ ij).trans
    ((L.quotientFieldSchubertRecoverCoordinate_moving D m hm K e w s _ _ hs
      (SchubertPivot.universalLower_upper K N) (SchubertPivot.universalLower_diag K N) hc f ij).trans
        (congrArg (NaiveOrthogonal.affineOverHomEquiv _ X f)
          (by simp only [SchubertPivot.universalLower,dite_eq_left ij.property])))

/-- The regular recovery retains the left inverse equation. -/
theorem quotientFieldSchubertRecovery_left :
    L.quotientFieldSchubertMovingToReceiving D m hm K e w s
      (MvPolynomial (SchubertPivot.lowerIndex N) K) (SchubertPivot.universalLower K N) hs
      (SchubertPivot.universalLower_upper K N) (SchubertPivot.universalLower_diag K N) ≫
        L.quotientFieldSchubertRecovery D m hm K e w s hc = 𝟙 _ := by
  simpa only [Category.id_comp] using
    L.quotientFieldSchubertRecovery_left_test D m hm K e w s hs hc (𝟙 _)

include hc in
/-- The universal lower flag map into same Z is a whole monomorphism for a complete profile. -/
theorem quotientFieldSchubertUniversalFlag_mono :
    Mono (L.quotientFieldSchubertMovingFlag D m hm K e
      (MvPolynomial (SchubertPivot.lowerIndex N) K) w (SchubertPivot.universalLower K N) s hs
      (SchubertPivot.universalLower_upper K N) (SchubertPivot.universalLower_diag K N)) := by
  constructor
  intro X f g h
  have he : f ≫ L.quotientFieldSchubertMovingToReceiving D m hm K e w s
      (MvPolynomial (SchubertPivot.lowerIndex N) K) (SchubertPivot.universalLower K N) hs
      (SchubertPivot.universalLower_upper K N) (SchubertPivot.universalLower_diag K N) =
    g ≫ L.quotientFieldSchubertMovingToReceiving D m hm K e w s
      (MvPolynomial (SchubertPivot.lowerIndex N) K) (SchubertPivot.universalLower K N) hs
      (SchubertPivot.universalLower_upper K N) (SchubertPivot.universalLower_diag K N) := by
    apply (cancel_mono (L.quotientFieldSchubertReceivingInclusion D m hm K e w s)).mp
    simpa only [Category.assoc,L.quotientFieldSchubertMovingToReceiving_triangle] using h
  have hr := congrArg (fun q => q ≫ L.quotientFieldSchubertRecovery D m hm K e w s hc) he
  simpa only [L.quotientFieldSchubertRecovery_left_test] using hr

include hc in
/-- The OLD whole pivot quotient map into same Z is Mono for the complete profile. -/
theorem quotientFieldSchubertQuotientFlag_mono :
    Mono (L.quotientFieldSchubertQuotientFlag D m hm K e w s hs) := by
  let hclosed := SchubertPivot.quotientInclusion_closed K w
  let hquotient : Mono (SchubertPivot.quotientInclusion K w) := Over.mono_of_mono_left _
  let hflag := L.quotientFieldSchubertUniversalFlag_mono D m hm K e w s hs hc
  constructor
  intro X f g h
  apply (cancel_mono (SchubertPivot.quotientInclusion K w)).mp
  apply (cancel_mono (L.quotientFieldSchubertMovingFlag D m hm K e
    (MvPolynomial (SchubertPivot.lowerIndex N) K) w (SchubertPivot.universalLower K N) s hs
    (SchubertPivot.universalLower_upper K N) (SchubertPivot.universalLower_diag K N))).mp
  exact h

include hc in
/-- The inversion-coordinate flag map is Mono on every Scheme test. -/
theorem quotientFieldSchubertInversionFlag_mono :
    Mono (L.quotientFieldSchubertInversionFlag D m hm K e w s hs) := by
  let hquotient := L.quotientFieldSchubertQuotientFlag_mono D m hm K e w s hs hc
  rw [← L.quotientFieldSchubertQuotientFlag_triangle D m hm K e w s hs]
  infer_instance

/-- Same chosen Borel supplies completeness and the whole regular left inverse internally.
The right inverse, cell image equality and invariant slice remain open. -/
theorem quotientFieldBorelSchubertRecovery :
    ∃ N : ℕ, ∃ e : Basis (Fin N) K (L.quotientFieldBorelLineIndex D m hm K → K),
      (∀ a : Fin (N+1), SchubertPrefix.space e a.val ∈ L.quotientFieldBorelChevalleyFlag D m hm K) ∧
      ∃ hs : (L.quotientFieldBorelChevalleyFlag D m hm K).Pairwise (· ≤ ·),
      ∃ hc : ∀ j : Fin N, ∃ t : Fin (L.quotientFieldBorelChevalleyFlag D m hm K).length,
          finrank K ((L.quotientFieldBorelChevalleyFlag D m hm K).get t) = j.val+1,
      ∀ w : Equiv.Perm (Fin N),
        Mono (L.quotientFieldSchubertQuotientFlag D m hm K e w
          (L.quotientFieldBorelChevalleyFlag D m hm K) hs) ∧
        Mono (L.quotientFieldSchubertInversionFlag D m hm K e w
          (L.quotientFieldBorelChevalleyFlag D m hm K) hs) ∧
        L.quotientFieldSchubertMovingToReceiving D m hm K e w
          (L.quotientFieldBorelChevalleyFlag D m hm K)
          (MvPolynomial (SchubertPivot.lowerIndex N) K) (SchubertPivot.universalLower K N) hs
          (SchubertPivot.universalLower_upper K N) (SchubertPivot.universalLower_diag K N) ≫
            L.quotientFieldSchubertRecovery D m hm K e w
              (L.quotientFieldBorelChevalleyFlag D m hm K) hc = 𝟙 _ := by
  obtain ⟨N,e,he⟩ := L.quotientFieldBorelSchubertPrefix_basis D m hm K
  have hs := L.quotientFieldCompleteFlag_ordered D m hm K _
    (CompleteFlagBasis.chain_of_character _ _ (L.quotientFieldBorelChevalleyFlag_chain D m hm K))
  have hc : ∀ j : Fin N, ∃ t : Fin (L.quotientFieldBorelChevalleyFlag D m hm K).length,
      finrank K ((L.quotientFieldBorelChevalleyFlag D m hm K).get t) = j.val+1 := by
    intro j
    obtain ⟨t,ht⟩ := List.mem_iff_get.mp (he ⟨j.val+1,by have := j.isLt; omega⟩)
    refine ⟨t,?_⟩
    rw [ht]
    exact SchubertRecovery.prefix_finrank e ⟨j.val+1,by have := j.isLt; omega⟩
  exact ⟨N,e,he,hs,hc,fun w =>
    ⟨L.quotientFieldSchubertQuotientFlag_mono D m hm K e w _ hs hc,
     L.quotientFieldSchubertInversionFlag_mono D m hm K e w _ hs hc,
     L.quotientFieldSchubertRecovery_left D m hm K e w _ hs hc⟩⟩

end LocalDensityMass.BasedLattice
