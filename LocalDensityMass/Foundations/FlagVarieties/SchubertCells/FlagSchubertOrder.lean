import LocalDensityMass.Foundations.FlagVarieties.SchubertCells.FlagSchubertChartIndex

/-! Whole minor-size order and Schubert receiver inclusions.
No field-point replacement or Schubert cover is used. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module MonoidalCategory
  CartesianMonoidalCategory Opposite
open scoped BigOperators TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.DeterminantalRank
variable {R : Type u} [CommRing R] {M N : Type}
  [Fintype M] [Fintype N] [DecidableEq M] [DecidableEq N]

/-- Laplace expansion puts every larger minor in the old whole smaller-minor ideal. -/
theorem ideal_succ_le (A : Matrix M N R) (p : ℕ) : ideal A (p+1) ≤ ideal A p := by
  apply Ideal.span_le.mpr
  rintro z ⟨⟨r,c⟩,rfl⟩
  change (A.submatrix r c).det ∈ ideal A p
  rw [Matrix.det_succ_row_zero]
  apply Ideal.sum_mem
  intro j _
  apply Ideal.mul_mem_left
  have h := Ideal.subset_span (s := Set.range (fun rc : (Fin p → M) × (Fin p → N) =>
    (A.submatrix rc.1 rc.2).det)) (Set.mem_range_self (r ∘ Fin.succ,c ∘ j.succAbove))
  exact h

/-- Whole minor ideals are antitone in their size over every commutative ring. -/
theorem ideal_antitone (A : Matrix M N R) : Antitone (ideal A) := by
  intro p q hpq
  induction q,hpq using Nat.le_induction with
  | base => exact le_rfl
  | succ q hpq ih => exact (ideal_succ_le A q).trans ih

/-- Vanishing of p-minors gives every q-minor for p≤q, including p=0. -/
theorem minors_mono (A : Matrix M N R) {p q : ℕ} (hpq : p ≤ q)
    (h : ∀ (r : Fin p → M) (c : Fin p → N), (A.submatrix r c).det = 0) :
    ∀ (r : Fin q → M) (c : Fin q → N), (A.submatrix r c).det = 0 := by
  apply (ideal_eq_bot_iff A q).mp
  apply le_antisymm _ bot_le
  exact (ideal_antitone A hpq).trans (le_of_eq ((ideal_eq_bot_iff A p).mpr h))
end LocalDensityMass.DeterminantalRank

namespace LocalDensityMass.SubspaceGraphChart
attribute [local instance] Over.cartesianMonoidalCategory
variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]
  {I J I' J' : Type} [Fintype I] [Fintype J] [Fintype I'] [Fintype J']
  [DecidableEq I] [DecidableEq J] [DecidableEq I'] [DecidableEq J']
  (b : Basis (I ⊕ J) k V) (c : Basis (I' ⊕ J') k V)

/-- Every Scheme test retains the whole receiver under a larger minor size. -/
theorem schubertMinor_lift_mono {p q : ℕ} (hpq : p ≤ q)
    (X : Over (NaiveOrthogonal.Base (A := k))) (f : X ⟶ object k I J)
    (h : ∃! z : X ⟶ schubertMinorObject b c p, z ≫ schubertMinorInclusion b c p = f) :
    ∃! z : X ⟶ schubertMinorObject b c q, z ≫ schubertMinorInclusion b c q = f := by
  apply (schubertMinor_lift_iff b c q X f).mpr
  exact DeterminantalRank.minors_mono _ hpq ((schubertMinor_lift_iff b c p X f).mp h)

/-- Whole global rank receivers have a unique regular size-comparison map. -/
theorem schubertGlued_size_lift {p q : ℕ} (hpq : p ≤ q) :
    ∃! z : schubertGluedOver (I := I) (J := J) c p ⟶ schubertGluedOver (I := I) (J := J) c q,
      z ≫ schubertGluedInclusionOver c q = schubertGluedInclusionOver c p := by
  letI := schubertGluedInclusion_closed (I := I) (J := J) c q
  letI : Mono (schubertGluedInclusion (I := I) (J := J) c q) := inferInstance
  have hs : ∃! z : schubertGlued (I := I) (J := J) c p ⟶ schubertGlued (I := I) (J := J) c q,
      z ≫ schubertGluedInclusion c q = schubertGluedInclusion c p := by
    let C : (schubertGlued (I := I) (J := J) c p).OpenCover :=
      (schubertGlueData (I := I) (J := J) c p).openCover
    apply OrbitAtlasRelation.factor_of_cover (schubertGluedInclusion c q)
      (schubertGluedInclusion c p) C
    intro d
    let f := schubertMinorInclusion d c p
    letI := schubertMinorInclusion_closed d c p
    letI : Mono f := Over.mono_of_mono_left _
    have h : ∃! z : schubertMinorObject d c p ⟶ schubertMinorObject d c p, z ≫ f = f :=
      ⟨𝟙 _,Category.id_comp _,fun z hz => (cancel_mono f).mp (hz.trans (Category.id_comp f).symm)⟩
    obtain ⟨z,hz,_⟩ := schubertMinor_lift_mono d c hpq _ f h
    refine ⟨z.left ≫ schubertGluedChart c q d,?_⟩
    change (z.left ≫ schubertGluedChart c q d) ≫ schubertGluedInclusion c q =
      schubertGluedChart c p d ≫ schubertGluedInclusion c p
    calc
      _ = z.left ≫ ((schubertMinorInclusion d c q).left ≫ (basisGluedChartOver d).left) :=
        (Category.assoc _ _ _).trans (congrArg (fun j => z.left ≫ j) (schubertGluedChart_triangle c q d))
      _ = (z.left ≫ (schubertMinorInclusion d c q).left) ≫ (basisGluedChartOver d).left :=
        (Category.assoc _ _ _).symm
      _ = (schubertMinorInclusion d c p).left ≫ (basisGluedChartOver d).left :=
        congrArg (fun j => j ≫ (basisGluedChartOver d).left) (congrArg (fun a => a.left) hz)
      _ = _ := (schubertGluedChart_triangle c p d).symm
  obtain ⟨z,hz,_⟩ := hs
  let a : schubertGluedOver (I := I) (J := J) c p ⟶ schubertGluedOver (I := I) (J := J) c q :=
    Over.homMk z (by
      change z ≫ (schubertGluedInclusion c q ≫ _) = schubertGluedInclusion c p ≫ _
      rw [← Category.assoc,hz])
  have ha : a ≫ schubertGluedInclusionOver c q = schubertGluedInclusionOver c p := Over.OverMorphism.ext hz
  letI := schubertGluedInclusionOver_mono (I := I) (J := J) c q
  exact ⟨a,ha,fun z hz => (cancel_mono (schubertGluedInclusionOver c q)).mp (hz.trans ha.symm)⟩

/-- The whole size-comparison map on the unchanged global graph Scheme. -/
def schubertGluedSizeMap {p q : ℕ} (hpq : p ≤ q) :
    schubertGluedOver (I := I) (J := J) c p ⟶ schubertGluedOver (I := I) (J := J) c q :=
  (schubertGlued_size_lift c hpq).choose

theorem schubertGluedSizeMap_triangle {p q : ℕ} (hpq : p ≤ q) :
    schubertGluedSizeMap (I := I) (J := J) c hpq ≫ schubertGluedInclusionOver c q =
      schubertGluedInclusionOver c p := (schubertGlued_size_lift c hpq).choose_spec.1

/-- Whole global receiver lifts are monotone on every Scheme test, not only on field points. -/
theorem schubertGlued_lift_mono {p q : ℕ} (hpq : p ≤ q)
    (X : Over (NaiveOrthogonal.Base (A := k)))
    (f : X ⟶ basisGluedOver (k := k) (V := V) (I := I) (J := J))
    (h : ∃! z : X ⟶ schubertGluedOver (I := I) (J := J) c p, z ≫ schubertGluedInclusionOver c p = f) :
    ∃! z : X ⟶ schubertGluedOver (I := I) (J := J) c q, z ≫ schubertGluedInclusionOver c q = f := by
  obtain ⟨a,ha,_⟩ := h
  have hz : (a ≫ schubertGluedSizeMap c hpq) ≫ schubertGluedInclusionOver c q = f :=
    (Category.assoc _ _ _).trans ((congrArg (fun j => a ≫ j) (schubertGluedSizeMap_triangle c hpq)).trans ha)
  letI := schubertGluedInclusionOver_mono (I := I) (J := J) c q
  exact ⟨_,hz,fun z h => (cancel_mono (schubertGluedInclusionOver c q)).mp (h.trans hz.symm)⟩
end LocalDensityMass.SubspaceGraphChart

namespace LocalDensityMass.SchubertPivot
variable {n : ℕ}

/-- Finite prefix counts of the permutation. No Bruhat convention is changed. -/
theorem rankCount_filter (w : Equiv.Perm (Fin n)) (a b : ℕ) :
    rankCount w a b = (Finset.univ.filter (fun j : Fin n => j.val < b ∧ (w j).val < a)).card := by
  classical
  let e : {j : column (n := n) b // (w j.val).val < a} ≃
      {j : Fin n // j.val < b ∧ (w j).val < a} :=
    { toFun := fun j => ⟨j.val.val,j.val.property,j.property⟩
      invFun := fun j => ⟨⟨j.val,j.property.1⟩,j.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Fintype.card_congr e).trans (Fintype.card_subtype _)

/-- Adding the next column changes the rank table by its zero/one entry. -/
theorem rankCount_succ (w : Equiv.Perm (Fin n)) (a : ℕ) (j : Fin n) :
    rankCount w a (j.val+1) = rankCount w a j.val + if (w j).val < a then 1 else 0 := by
  classical
  rw [rankCount_filter,rankCount_filter]
  by_cases h : (w j).val < a
  · have he : Finset.univ.filter (fun i : Fin n => i.val < j.val+1 ∧ (w i).val < a) =
        Insert.insert j (Finset.univ.filter (fun i : Fin n => i.val < j.val ∧ (w i).val < a)) := by
      ext i
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert]
      constructor
      · rintro ⟨hi,hw⟩
        by_cases hij : i = j
        · exact Or.inl hij
        · exact Or.inr ⟨by have hn := fun he => hij (Fin.ext he); omega,hw⟩
      · rintro (rfl | ⟨hi,hw⟩)
        · exact ⟨by omega,h⟩
        · exact ⟨by omega,hw⟩
    rw [he,Finset.card_insert_of_notMem (by simp),ite_eq_left h]
  · have he : Finset.univ.filter (fun i : Fin n => i.val < j.val+1 ∧ (w i).val < a) =
        Finset.univ.filter (fun i : Fin n => i.val < j.val ∧ (w i).val < a) := by
      ext i
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      constructor
      · rintro ⟨hi,hw⟩
        have hn : i.val ≠ j.val := by intro hh; exact h ((Fin.ext hh : i = j) ▸ hw)
        exact ⟨by omega,hw⟩
      · rintro ⟨hi,hw⟩; exact ⟨by omega,hw⟩
    rw [he,ite_eq_right h,Nat.add_zero]

/-- The COMPLETE rank table determines the permutation. -/
theorem rankCount_injective (v w : Equiv.Perm (Fin n))
    (h : ∀ a b : Fin (n+1), rankCount v a.val b.val = rankCount w a.val b.val) : v = w := by
  ext j
  by_contra hn
  rcases lt_or_gt_of_ne hn with hj | hj
  · have hv := rankCount_succ v (w j).val j
    have hw := rankCount_succ w (w j).val j
    have h0 := h ⟨(w j).val,by omega⟩ ⟨j.val,by omega⟩
    have h1 := h ⟨(w j).val,by omega⟩ ⟨j.val+1,by have := j.isLt; omega⟩
    dsimp only at h0 h1
    simp only [ite_eq_left hj,ite_eq_right (lt_irrefl _)] at hv hw
    omega
  · have hv := rankCount_succ v (v j).val j
    have hw := rankCount_succ w (v j).val j
    have h0 := h ⟨(v j).val,by omega⟩ ⟨j.val,by omega⟩
    have h1 := h ⟨(v j).val,by omega⟩ ⟨j.val+1,by have := j.isLt; omega⟩
    dsimp only at h0 h1
    simp only [ite_eq_left hj,ite_eq_right (lt_irrefl _)] at hv hw
    omega

/-- Upper-triangular convention: v≤w means r_v(a,b)≥r_w(a,b) at every cutoff. -/
def rankLE (v w : Equiv.Perm (Fin n)) : Prop :=
  ∀ a b : Fin (n+1), rankCount w a.val b.val ≤ rankCount v a.val b.val

theorem rankLE_refl (w : Equiv.Perm (Fin n)) : rankLE w w := fun _ _ => le_rfl

theorem rankLE_trans {v w z : Equiv.Perm (Fin n)} (hvw : rankLE v w) (hwz : rankLE w z) : rankLE v z :=
  fun a b => (hwz a b).trans (hvw a b)

theorem rankLE_antisymm {v w : Equiv.Perm (Fin n)} (hvw : rankLE v w) (hwv : rankLE w v) : v = w :=
  rankCount_injective v w (fun a b => le_antisymm (hwv a b) (hvw a b))

/-- Partial order on the permutation labels, without a public instance override. -/
@[instance_reducible] def rankOrder : PartialOrder (Equiv.Perm (Fin n)) where
  le := rankLE
  le_refl := rankLE_refl
  le_trans := fun _ _ _ => rankLE_trans
  le_antisymm := fun _ _ => rankLE_antisymm
end LocalDensityMass.SchubertPivot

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
variable (s R : List (Submodule K (L.quotientFieldBorelLineIndex D m hm K → K)))

/-- Whole simultaneous rank lifts are monotone on every Scheme test. -/
theorem quotientFieldFlagSchubert_rank_lift_mono
    (p q : Fin s.length × Fin R.length → ℕ) (hpq : ∀ ia, p ia ≤ q ia)
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (x : X ⟶ L.quotientFieldFiniteFlagSpace D m hm K s)
    (h : ∃! z : X ⟶ L.quotientFieldFlagSchubertReceiver D m hm K s R p,
      z ≫ L.quotientFieldFlagSchubertInclusion D m hm K s R p = x) :
    ∃! z : X ⟶ L.quotientFieldFlagSchubertReceiver D m hm K s R q,
      z ≫ L.quotientFieldFlagSchubertInclusion D m hm K s R q = x := by
  apply (L.quotientFieldFlagSchubert_lift_iff D m hm K s R q X x).mpr
  have hi := (L.quotientFieldFlagSchubert_lift_iff D m hm K s R p X x).mp h
  intro ia
  exact schubertGlued_lift_mono (L.quotientFieldSubspaceGraphBasis D m hm K (R.get ia.2))
    (hpq ia) X (x ≫ L.quotientFieldFiniteFlagProjection D m hm K s ia.1) (hi ia)

/-- The smaller-size receiver has a unique whole regular factor to the larger-size receiver. -/
theorem quotientFieldFlagSchubert_size_lift
    (p q : Fin s.length × Fin R.length → ℕ) (hpq : ∀ ia, p ia ≤ q ia) :
    ∃! z : L.quotientFieldFlagSchubertReceiver D m hm K s R p ⟶
        L.quotientFieldFlagSchubertReceiver D m hm K s R q,
      z ≫ L.quotientFieldFlagSchubertInclusion D m hm K s R q =
        L.quotientFieldFlagSchubertInclusion D m hm K s R p := by
  apply L.quotientFieldFlagSchubert_rank_lift_mono D m hm K s R p q hpq
  let i := L.quotientFieldFlagSchubertInclusion D m hm K s R p
  letI : IsClosedImmersion i.left := L.quotientFieldFlagSchubertInclusion_closed D m hm K s R p
  letI : Mono i := Over.mono_of_mono_left _
  exact ⟨𝟙 _,Category.id_comp _,fun z hz => (cancel_mono i).mp (hz.trans (Category.id_comp i).symm)⟩

/-- Regular map between whole closed rank receivers, retaining same Z. -/
def quotientFieldFlagSchubertSizeMap
    (p q : Fin s.length × Fin R.length → ℕ) (hpq : ∀ ia, p ia ≤ q ia) :
    L.quotientFieldFlagSchubertReceiver D m hm K s R p ⟶
      L.quotientFieldFlagSchubertReceiver D m hm K s R q :=
  (L.quotientFieldFlagSchubert_size_lift D m hm K s R p q hpq).choose

theorem quotientFieldFlagSchubertSizeMap_triangle
    (p q : Fin s.length × Fin R.length → ℕ) (hpq : ∀ ia, p ia ≤ q ia) :
    L.quotientFieldFlagSchubertSizeMap D m hm K s R p q hpq ≫
        L.quotientFieldFlagSchubertInclusion D m hm K s R q =
      L.quotientFieldFlagSchubertInclusion D m hm K s R p :=
  (L.quotientFieldFlagSchubert_size_lift D m hm K s R p q hpq).choose_spec.1

/-- These regular size-comparison maps are closed immersions, even for nonreduced receivers. -/
theorem quotientFieldFlagSchubertSizeMap_closed
    (p q : Fin s.length × Fin R.length → ℕ) (hpq : ∀ ia, p ia ≤ q ia) :
    IsClosedImmersion (L.quotientFieldFlagSchubertSizeMap D m hm K s R p q hpq).left := by
  let f := L.quotientFieldFlagSchubertSizeMap D m hm K s R p q hpq
  let j := L.quotientFieldFlagSchubertInclusion D m hm K s R q
  letI : IsClosedImmersion j.left := L.quotientFieldFlagSchubertInclusion_closed D m hm K s R q
  have he : f.left ≫ j.left = (L.quotientFieldFlagSchubertInclusion D m hm K s R p).left :=
    congrArg (fun a => a.left) (L.quotientFieldFlagSchubertSizeMap_triangle D m hm K s R p q hpq)
  letI : IsClosedImmersion (f.left ≫ j.left) := he.symm ▸ L.quotientFieldFlagSchubertInclusion_closed D m hm K s R p
  exact IsClosedImmersion.of_comp_isClosedImmersion f.left j.left

/-- Whole cancellation gives the identity comparison map. -/
theorem quotientFieldFlagSchubertSizeMap_id
    (p : Fin s.length × Fin R.length → ℕ) :
    L.quotientFieldFlagSchubertSizeMap D m hm K s R p p (fun _ => le_rfl) = 𝟙 _ := by
  let i := L.quotientFieldFlagSchubertInclusion D m hm K s R p
  letI : IsClosedImmersion i.left := L.quotientFieldFlagSchubertInclusion_closed D m hm K s R p
  letI : Mono i := Over.mono_of_mono_left _
  apply (cancel_mono i).mp
  exact (L.quotientFieldFlagSchubertSizeMap_triangle D m hm K s R p p _).trans (Category.id_comp i).symm

/-- Whole comparison maps compose in the same rank-table order. -/
theorem quotientFieldFlagSchubertSizeMap_comp
    (p q r : Fin s.length × Fin R.length → ℕ)
    (hpq : ∀ ia, p ia ≤ q ia) (hqr : ∀ ia, q ia ≤ r ia) :
    L.quotientFieldFlagSchubertSizeMap D m hm K s R p q hpq ≫
      L.quotientFieldFlagSchubertSizeMap D m hm K s R q r hqr =
        L.quotientFieldFlagSchubertSizeMap D m hm K s R p r (fun ia => (hpq ia).trans (hqr ia)) := by
  let i := L.quotientFieldFlagSchubertInclusion D m hm K s R r
  letI : IsClosedImmersion i.left := L.quotientFieldFlagSchubertInclusion_closed D m hm K s R r
  letI : Mono i := Over.mono_of_mono_left _
  apply (cancel_mono i).mp
  rw [Category.assoc,L.quotientFieldFlagSchubertSizeMap_triangle,
    L.quotientFieldFlagSchubertSizeMap_triangle,L.quotientFieldFlagSchubertSizeMap_triangle]

variable {N : ℕ} (e : Basis (Fin N) K (L.quotientFieldBorelLineIndex D m hm K → K))
  (v w : Equiv.Perm (Fin N))

/-- Ranks turn the rank-count order into exact minor-size order. -/
theorem quotientFieldSchubert_rankOrder_sizes (h : SchubertPivot.rankLE v w) :
    ∀ ia : Fin s.length × Fin (prefixReferences e).length,
      finrank K (s.get ia.1) - SchubertPivot.rankCount v ia.2.val (finrank K (s.get ia.1)) + 1 ≤
        finrank K (s.get ia.1) - SchubertPivot.rankCount w ia.2.val (finrank K (s.get ia.1)) + 1 := by
  intro ia
  have he := finrank_eq_card_basis e
  have hb : finrank K (s.get ia.1) ≤ N := by
    simpa only [he,Fintype.card_fin] using Submodule.finrank_le (s.get ia.1)
  have ha : ia.2.val < N+1 := by simpa only [prefixReferences,List.length_ofFn] using ia.2.isLt
  exact Nat.add_le_add_right (Nat.sub_le_sub_left
    (h ⟨ia.2.val,ha⟩ ⟨finrank K (s.get ia.1),by omega⟩) _) 1

/-- The permutation-rank receivers are ordered by whole closed immersions. -/
theorem quotientFieldSchubert_rankOrder_inclusion (h : SchubertPivot.rankLE v w) :
    ∃! z : L.quotientFieldFlagSchubertReceiver D m hm K s (prefixReferences e)
        (fun ia => finrank K (s.get ia.1) - SchubertPivot.rankCount v ia.2.val (finrank K (s.get ia.1)) + 1) ⟶
      L.quotientFieldFlagSchubertReceiver D m hm K s (prefixReferences e)
        (fun ia => finrank K (s.get ia.1) - SchubertPivot.rankCount w ia.2.val (finrank K (s.get ia.1)) + 1),
      z ≫ L.quotientFieldFlagSchubertInclusion D m hm K s (prefixReferences e)
        (fun ia => finrank K (s.get ia.1) - SchubertPivot.rankCount w ia.2.val (finrank K (s.get ia.1)) + 1) =
      L.quotientFieldFlagSchubertInclusion D m hm K s (prefixReferences e)
        (fun ia => finrank K (s.get ia.1) - SchubertPivot.rankCount v ia.2.val (finrank K (s.get ia.1)) + 1) ∧
      IsClosedImmersion z.left := by
  let p : Fin s.length × Fin (prefixReferences e).length → ℕ :=
    fun ia => finrank K (s.get ia.1) - SchubertPivot.rankCount v ia.2.val (finrank K (s.get ia.1)) + 1
  let q : Fin s.length × Fin (prefixReferences e).length → ℕ :=
    fun ia => finrank K (s.get ia.1) - SchubertPivot.rankCount w ia.2.val (finrank K (s.get ia.1)) + 1
  let hpq := L.quotientFieldSchubert_rankOrder_sizes D m hm K s e v w h
  let f := L.quotientFieldFlagSchubertSizeMap D m hm K s (prefixReferences e) p q hpq
  have hf := L.quotientFieldFlagSchubertSizeMap_triangle D m hm K s (prefixReferences e) p q hpq
  have hc := L.quotientFieldFlagSchubertSizeMap_closed D m hm K s (prefixReferences e) p q hpq
  let i := L.quotientFieldFlagSchubertInclusion D m hm K s (prefixReferences e) q
  letI : IsClosedImmersion i.left := L.quotientFieldFlagSchubertInclusion_closed D m hm K s (prefixReferences e) q
  letI : Mono i := Over.mono_of_mono_left _
  exact ⟨f,⟨hf,hc⟩,fun z hz => (cancel_mono i).mp (hz.1.trans hf.symm)⟩

/-- Same chosen Borel supplies prefix references and whole rank-order inclusions internally. -/
theorem quotientFieldBorelSchubert_rankOrder_inclusions :
    ∃ N : ℕ, ∃ e : Basis (Fin N) K (L.quotientFieldBorelLineIndex D m hm K → K),
      (∀ a : Fin (N+1), SchubertPrefix.space e a.val ∈ L.quotientFieldBorelChevalleyFlag D m hm K) ∧
      ∀ (v w : Equiv.Perm (Fin N)), SchubertPivot.rankLE v w →
      ∃! z : L.quotientFieldFlagSchubertReceiver D m hm K s (prefixReferences e)
          (fun ia => finrank K (s.get ia.1) - SchubertPivot.rankCount v ia.2.val (finrank K (s.get ia.1)) + 1) ⟶
        L.quotientFieldFlagSchubertReceiver D m hm K s (prefixReferences e)
          (fun ia => finrank K (s.get ia.1) - SchubertPivot.rankCount w ia.2.val (finrank K (s.get ia.1)) + 1),
        z ≫ L.quotientFieldFlagSchubertInclusion D m hm K s (prefixReferences e)
          (fun ia => finrank K (s.get ia.1) - SchubertPivot.rankCount w ia.2.val (finrank K (s.get ia.1)) + 1) =
        L.quotientFieldFlagSchubertInclusion D m hm K s (prefixReferences e)
          (fun ia => finrank K (s.get ia.1) - SchubertPivot.rankCount v ia.2.val (finrank K (s.get ia.1)) + 1) ∧
        IsClosedImmersion z.left := by
  obtain ⟨N,e,he⟩ := L.quotientFieldBorelSchubertPrefix_basis D m hm K
  exact ⟨N,e,he,fun v w h => L.quotientFieldSchubert_rankOrder_inclusion D m hm K s e v w h⟩
end LocalDensityMass.BasedLattice
