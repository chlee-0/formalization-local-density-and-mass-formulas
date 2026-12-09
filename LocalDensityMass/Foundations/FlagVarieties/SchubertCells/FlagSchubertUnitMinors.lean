import LocalDensityMass.Foundations.FlagVarieties.SchubertCells.FlagSchubertCell
import LocalDensityMass.Foundations.FlagVarieties.SchubertCells.FlagSchubertOrder

/-! Unit survivor minors and exact field ranks on the cell maps.
No cell cover, successive-cell identification or invariant slice is asserted. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module TensorProduct
open MonoidalCategory CartesianMonoidalCategory
open scoped BigOperators TensorProduct
universe u
namespace LocalDensityMass.SchubertPivot
variable {R : Type u} [CommRing R] {n : ℕ}

/-- The same surviving labels select both rows and columns of the old block. -/
def survivorMinor (L : Matrix (Fin n) (Fin n) R) (w : Equiv.Perm (Fin n)) (a b : ℕ) :
    Matrix (survivor w a b) (survivor w a b) R :=
  (block L w a b).submatrix (fun j => ⟨j.val,j.property.2⟩) (fun j => ⟨j.val,j.property.1⟩)

/-- This minor has determinant ONE over every ring, including empty blocks and zero rings. -/
theorem survivorMinor_det (L : Matrix (Fin n) (Fin n) R)
    (hup : ∀ i j, i < j → L i j = 0) (hd : ∀ i, L i i = 1)
    (w : Equiv.Perm (Fin n)) (a b : ℕ) : (survivorMinor L w a b).det = 1 := by
  have ht : (survivorMinor L w a b).IsLowerTriangular := by
    intro i j h
    exact hup i.val j.val h
  rw [Matrix.det_of_isLowerTriangular _ ht]
  simp [survivorMinor,block,hd]

/-- The OLD whole minor ideal at the surviving cardinality contains ONE. -/
theorem one_mem_survivor_ideal (L : Matrix (Fin n) (Fin n) R)
    (hup : ∀ i j, i < j → L i j = 0) (hd : ∀ i, L i i = 1)
    (w : Equiv.Perm (Fin n)) (a b : ℕ) :
    (1 : R) ∈ DeterminantalRank.ideal (block L w a b) (Fintype.card (survivor w a b)) := by
  have h := DeterminantalRank.det_mem_ideal (block L w a b)
    (fun j : survivor w a b => (⟨j.val,j.property.2⟩ : row w a))
    (fun j : survivor w a b => (⟨j.val,j.property.1⟩ : column (n := n) b))
  exact survivorMinor_det L hup hd w a b ▸ h

/-- The exact boundary minor ideal is the whole ring, without radicalization. -/
theorem survivor_ideal_eq_top (L : Matrix (Fin n) (Fin n) R)
    (hup : ∀ i j, i < j → L i j = 0) (hd : ∀ i, L i i = 1)
    (w : Equiv.Perm (Fin n)) (a b : ℕ) :
    DeterminantalRank.ideal (block L w a b) (Fintype.card (survivor w a b)) = ⊤ :=
  (Ideal.eq_top_iff_one _).mpr (one_mem_survivor_ideal L hup hd w a b)

variable {K : Type u} [Field K]

/-- The unit minor gives the exact lower bound over a field. -/
theorem survivor_le_rank (L : Matrix (Fin n) (Fin n) K)
    (hup : ∀ i j, i < j → L i j = 0) (hd : ∀ i, L i i = 1)
    (w : Equiv.Perm (Fin n)) (a b : ℕ) :
    Fintype.card (survivor w a b) ≤ (block L w a b).rank := by
  have hn : (survivorMinor L w a b).det ≠ 0 := by rw [survivorMinor_det L hup hd]; exact one_ne_zero
  have hr := Matrix.rank_of_det_ne_zero hn
  have hl := Matrix.rank_submatrix_le (block L w a b)
    (fun j : survivor w a b => (⟨j.val,j.property.2⟩ : row w a))
    (fun j : survivor w a b => (⟨j.val,j.property.1⟩ : column (n := n) b))
  exact hr ▸ hl

/-- Whole old rank-ideal annihilation and the unit minor determine the exact field block rank. -/
theorem block_rank (L : Matrix (Fin n) (Fin n) K)
    (hup : ∀ i j, i < j → L i j = 0) (hd : ∀ i, L i i = 1)
    (w : Equiv.Perm (Fin n)) (hI : ideal L w = ⊥) (a b : Fin (n+1)) :
    (block L w a.val b.val).rank = b.val-rankCount w a.val b.val := by
  have hle : DeterminantalRank.ideal (block L w a.val b.val)
      (Fintype.card (survivor w a.val b.val)+1) ≤ ⊥ := by
    rw [← hI]; exact le_iSup_of_le a (le_iSup_of_le b le_rfl)
  have hz := (DeterminantalRank.minors_zero_iff (block L w a.val b.val) _).mp
    (by
      intro r c
      exact hle (Ideal.subset_span (Set.mem_range_self (r,c))))
  have hl := survivor_le_rank L hup hd w a.val b.val
  rw [survivor_card w a.val b] at hz hl
  omega

/-- A receiving ring map retains exact field ranks; its source need not be reduced. -/
theorem mapped_block_rank (L : Matrix (Fin n) (Fin n) R)
    (hup : ∀ i j, i < j → L i j = 0) (hd : ∀ i, L i i = 1)
    (w : Equiv.Perm (Fin n)) (φ : R →+* K) (hI : ideal L w ≤ RingHom.ker φ)
    (a b : Fin (n+1)) :
    ((block L w a.val b.val).map φ).rank = b.val-rankCount w a.val b.val := by
  have hu : ∀ i j, i < j → (L.map φ) i j = 0 := by intro i j h; simp [hup i j h]
  have hd' : ∀ i, (L.map φ) i i = 1 := by intro i; simp [hd]
  have hz : ideal (L.map φ) w = ⊥ := by
    apply le_antisymm _ bot_le
    apply iSup_le; intro a
    apply iSup_le; intro b
    have hi := (le_iSup_of_le a (le_iSup_of_le b le_rfl) :
      DeterminantalRank.ideal (block L w a.val b.val) (Fintype.card (survivor w a.val b.val)+1) ≤ ideal L w)
    have hh := (DeterminantalRank.ideal_le_ker_iff φ _ _).mp (hi.trans hI)
    have he : block (L.map φ) w a.val b.val = (block L w a.val b.val).map φ := rfl
    rw [he]
    rw [DeterminantalRank.ideal,Ideal.span_le]
    rintro _ ⟨⟨r,c⟩,rfl⟩
    exact hh r c
  exact block_rank (L.map φ) hu hd' w hz a b

/-- Every minor size on a receiving field has its exact strict rank criterion. -/
theorem mapped_block_lift_iff (L : Matrix (Fin n) (Fin n) R)
    (hup : ∀ i j, i < j → L i j = 0) (hd : ∀ i, L i i = 1)
    (w : Equiv.Perm (Fin n)) (φ : R →+* K) (hI : ideal L w ≤ RingHom.ker φ)
    (a b : Fin (n+1)) (p : ℕ) :
    DeterminantalRank.ideal (block L w a.val b.val) p ≤ RingHom.ker φ ↔
      b.val-rankCount w a.val b.val < p := by
  rw [DeterminantalRank.ideal_le_ker_iff,DeterminantalRank.minors_zero_iff,
    mapped_block_rank L hup hd w φ hI a b]

/-- The prefix rank count never exceeds its column cutoff. -/
theorem rankCount_le_cutoff (w : Equiv.Perm (Fin n)) (a : ℕ) (b : Fin (n+1)) :
    rankCount w a b.val ≤ b.val := by
  have h := Fintype.card_subtype_le (fun j : column (n := n) b.val => (w j.val).val < a)
  simpa only [rankCount,prefix_card b] using h
end LocalDensityMass.SchubertPivot

namespace LocalDensityMass.SchubertChartIndex
attribute [local instance] Over.cartesianMonoidalCategory
open SubspaceGraphChart SchubertStageIncidence SchubertNormalization
variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V] {n : ℕ}
  (e : Basis (Fin n) k V) (T : Type u) [CommRing T] [Algebra k T]
  (w : Equiv.Perm (Fin n)) (M : Matrix (Fin n) (Fin n) T)
  (hup : ∀ i j, i < j → M i j = 0) (hd : ∀ i, M i i = 1)
  (W : Submodule k V)
  (d : Basis (Fin (finrank k W) ⊕ Fin (finrank k (complement W))) k V)
  (f : NaiveOrthogonal.affineTest (A := k) k ⟶ NaiveOrthogonal.affineTest (A := k) T)
  (hI : SchubertPivot.ideal M w ≤ RingHom.ker
    ((NaiveOrthogonal.affineGlobalEquiv (A := k) k).toAlgHom.comp
      (NaiveOrthogonal.affineOverHomEquiv T _ f)).toRingHom)

include hup hd hI

/-- The own-rank family has the exact receiving-field rank criterion for every minor size. -/
theorem ownRank_prefix_field_lift_iff (a : Fin (n+1)) (p : ℕ)
    (c : Basis (Fin (finrank k (SchubertPrefix.space e a.val)) ⊕
      Fin (finrank k (complement (SchubertPrefix.space e a.val)))) k V)
    (hc : leftSpace c = SchubertPrefix.space e a.val) :
    (∃! z : NaiveOrthogonal.affineTest (A := k) k ⟶ schubertGluedOver
        (I := Fin (finrank k W)) (J := Fin (finrank k (complement W))) c p,
      z ≫ schubertGluedInclusionOver c p = nativeQuotientFamilyClassifier d
        (nativeQuotientFamilyPullback d f (ownRankFamily e T w M W))) ↔
      finrank k W - SchubertPivot.rankCount w a.val (finrank k W) < p := by
  let := Module.Finite.of_basis e
  have hb : finrank k W ≤ n := by
    have he := finrank_eq_card_basis e
    simpa only [he,Fintype.card_fin] using Submodule.finrank_le W
  rw [ownRank_prefix_lift_iff T e w W M hup hd a.val p c hc d _ f]
  let φ := NaiveOrthogonal.affineOverHomEquiv T _ f
  let ψ := (NaiveOrthogonal.affineGlobalEquiv (A := k) k).toAlgHom
  have hk (I : Ideal T) : I ≤ RingHom.ker φ.toRingHom ↔ I ≤ RingHom.ker (ψ.comp φ).toRingHom := by
    constructor
    · intro h x hx
      change ψ (φ x) = 0
      rw [show φ x = 0 from h hx,map_zero]
    · intro h x hx
      change φ x = 0
      apply (NaiveOrthogonal.affineGlobalEquiv (A := k) k).injective
      exact (show ψ (φ x) = 0 from h hx).trans (map_zero ψ).symm
  exact (hk _).trans (SchubertPivot.mapped_block_lift_iff M hup hd w
    (ψ.comp φ).toRingHom hI a ⟨finrank k W,by omega⟩ p)

/-- Exact extracted intersection dimension of the same pulled family, with its rank. -/
theorem ownRank_prefix_field_intersection (a : Fin (n+1)) :
    finrank k ↥(rationalFamilySubspace d
      (nativeQuotientFamilyPullback d f (ownRankFamily e T w M W)) ⊓ SchubertPrefix.space e a.val) =
        SchubertPivot.rankCount w a.val (finrank k W) := by
  let := Module.Finite.of_basis e
  let c := adaptedBasis (SchubertPrefix.space e a.val)
  let F := nativeQuotientFamilyPullback d f (ownRankFamily e T w M W)
  have hp (p : ℕ) := (schubertGlued_rationalFamily_iff c p d F).symm.trans
    (ownRank_prefix_field_lift_iff e T w M hup hd W d f hI a p c (adaptedBasis_leftSpace _))
  dsimp only [c] at hp
  simp only [Fintype.card_fin] at hp
  have hb : finrank k W ≤ n := by
    have he := finrank_eq_card_basis e
    simpa only [he,Fintype.card_fin] using Submodule.finrank_le W
  have hr := SchubertPivot.rankCount_le_cutoff w a.val ⟨finrank k W,by omega⟩
  dsimp only at hr
  have h1 := (hp (finrank k W - SchubertPivot.rankCount w a.val (finrank k W)+1)).mpr (by omega)
  have h0 := (hp (finrank k W - SchubertPivot.rankCount w a.val (finrank k W))).not.mpr (by omega)
  dsimp only [F,c] at h1 h0
  rw [rationalGraphSubspace_adapted_zero] at h1 h0
  omega
end LocalDensityMass.SchubertChartIndex

namespace LocalDensityMass.SchubertPivot
variable {K : Type u} [Field K] {n : ℕ}

/-- The quotient point supplies the whole field-kernel premise internally. -/
theorem quotient_field_kernel (w : Equiv.Perm (Fin n))
    (f : NaiveOrthogonal.affineTest (A := K) K ⟶ quotientObject K w) :
    ideal (universalLower K n) w ≤ RingHom.ker
      ((NaiveOrthogonal.affineGlobalEquiv (A := K) K).toAlgHom.comp
        (NaiveOrthogonal.affineOverHomEquiv _ _ (f ≫ quotientInclusion K w))).toRingHom := by
  let φ := NaiveOrthogonal.affineOverHomEquiv _ _ (f ≫ quotientInclusion K w)
  have h := (quotient_lift_iff K w _ (f ≫ quotientInclusion K w)).mp
    ⟨f,rfl,fun z hz => by
      have := quotientInclusion_closed K w
      have : Mono (quotientInclusion K w) := Over.mono_of_mono_left _
      exact (cancel_mono (quotientInclusion K w)).mp hz⟩
  have hi : ideal (universalLower K n) w ≤ RingHom.ker φ.toRingHom := by
    rw [ideal_rank_formula]
    apply iSup_le; intro a
    apply iSup_le; intro b
    exact (DeterminantalRank.ideal_le_ker_iff φ.toRingHom _ _).mpr (h a b)
  intro x hx
  change (NaiveOrthogonal.affineGlobalEquiv (A := K) K) (φ x) = 0
  rw [show φ x = 0 from hi hx,map_zero]
end LocalDensityMass.SchubertPivot

namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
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
  (hs : s.Pairwise (· ≤ ·))
local notation "kTest" => NaiveOrthogonal.affineTest (A := K) K

/-- An quotient-flag point has the exact prefix lift criterion at every rank. -/
theorem quotientFieldSchubertQuotientFlag_field_stage_lift_iff
    (f : kTest ⟶ SchubertPivot.quotientObject K w) (t : Fin s.length) (a : Fin (N+1)) (p : ℕ) :
    (∃! z : kTest ⟶ L.quotientFieldFlagGlobalRankReceiver D m hm K s t
        (SchubertPrefix.space e a.val) p,
      z ≫ L.quotientFieldFlagGlobalRankInclusion D m hm K s t
        (SchubertPrefix.space e a.val) p =
          (f ≫ L.quotientFieldSchubertQuotientFlag D m hm K e w s hs) ≫
            L.quotientFieldFiniteFlagProjection D m hm K s t) ↔
      finrank K (s.get t)-SchubertPivot.rankCount w a.val (finrank K (s.get t)) < p := by
  let g : kTest ⟶ NaiveOrthogonal.affineTest (A := K)
      (MvPolynomial (SchubertPivot.lowerIndex N) K) := f ≫ SchubertPivot.quotientInclusion K w
  have he := L.quotientFieldSchubertMovingFlag_test D m hm K e
    (MvPolynomial (SchubertPivot.lowerIndex N) K) w (SchubertPivot.universalLower K N) s hs
    (SchubertPivot.universalLower_upper K N) (SchubertPivot.universalLower_diag K N) g t
  have h := ownRank_prefix_field_lift_iff e _ w (SchubertPivot.universalLower K N)
    (SchubertPivot.universalLower_upper K N) (SchubertPivot.universalLower_diag K N)
    (s.get t) (L.quotientFieldSubspaceGraphBasis D m hm K (s.get t)) g
    (SchubertPivot.quotient_field_kernel w f) a p
    (L.quotientFieldSubspaceGraphBasis D m hm K (SchubertPrefix.space e a.val))
    (adaptedBasis_leftSpace _)
  rw [← he] at h
  have he' : (g ≫ L.quotientFieldSchubertMovingFlag D m hm K e
      (MvPolynomial (SchubertPivot.lowerIndex N) K) w (SchubertPivot.universalLower K N) s hs
      (SchubertPivot.universalLower_upper K N) (SchubertPivot.universalLower_diag K N)) ≫
        L.quotientFieldFiniteFlagProjection D m hm K s t =
      (f ≫ L.quotientFieldSchubertQuotientFlag D m hm K e w s hs) ≫
        L.quotientFieldFiniteFlagProjection D m hm K s t := by
    exact congrArg (fun z => z ≫ L.quotientFieldFiniteFlagProjection D m hm K s t)
      (Category.assoc f (SchubertPivot.quotientInclusion K w)
        (L.quotientFieldSchubertMovingFlag D m hm K e
          (MvPolynomial (SchubertPivot.lowerIndex N) K) w (SchubertPivot.universalLower K N) s hs
          (SchubertPivot.universalLower_upper K N) (SchubertPivot.universalLower_diag K N)))
  rw [he'] at h
  exact h

/-- The family has exact intersection dimension, without a rank certificate. -/
theorem quotientFieldSchubertQuotientFlag_field_intersection
    (f : kTest ⟶ SchubertPivot.quotientObject K w) (t : Fin s.length) (a : Fin (N+1)) :
    finrank K ↥(rationalFamilySubspace
      (L.quotientFieldSubspaceGraphBasis D m hm K (s.get t))
      (nativeQuotientFamilyPullback (L.quotientFieldSubspaceGraphBasis D m hm K (s.get t))
        (f ≫ SchubertPivot.quotientInclusion K w)
        (ownRankFamily e (MvPolynomial (SchubertPivot.lowerIndex N) K) w
          (SchubertPivot.universalLower K N) (s.get t))) ⊓ SchubertPrefix.space e a.val) =
      SchubertPivot.rankCount w a.val (finrank K (s.get t)) :=
  ownRank_prefix_field_intersection e _ w (SchubertPivot.universalLower K N)
    (SchubertPivot.universalLower_upper K N) (SchubertPivot.universalLower_diag K N)
    (s.get t) (L.quotientFieldSubspaceGraphBasis D m hm K (s.get t))
    (f ≫ SchubertPivot.quotientInclusion K w) (SchubertPivot.quotient_field_kernel w f) a

/-- A quotient-cell point lies in the v-receiver exactly at its stage rank inequalities. -/
theorem quotientFieldSchubertQuotientFlag_field_receiver_iff
    (v : Equiv.Perm (Fin N)) (f : kTest ⟶ SchubertPivot.quotientObject K w) :
    (∃! z : kTest ⟶ L.quotientFieldFlagSchubertReceiver D m hm K s (prefixReferences e)
        (fun ia => finrank K (s.get ia.1)-SchubertPivot.rankCount v ia.2.val (finrank K (s.get ia.1))+1),
      z ≫ L.quotientFieldFlagSchubertInclusion D m hm K s (prefixReferences e)
        (fun ia => finrank K (s.get ia.1)-SchubertPivot.rankCount v ia.2.val (finrank K (s.get ia.1))+1) =
          f ≫ L.quotientFieldSchubertQuotientFlag D m hm K e w s hs) ↔
      ∀ (t : Fin s.length) (a : Fin (N+1)),
        SchubertPivot.rankCount v a.val (finrank K (s.get t)) ≤
          SchubertPivot.rankCount w a.val (finrank K (s.get t)) := by
  rw [L.quotientFieldFlagSchubert_lift_iff]
  constructor
  · intro h t a
    let ai : Fin (prefixReferences e).length := ⟨a.val,by simpa [prefixReferences] using a.isLt⟩
    have hi := h (t,ai)
    rw [prefixReferences_get e ai] at hi
    have hp := (L.quotientFieldSchubertQuotientFlag_field_stage_lift_iff D m hm K e w s hs f t a _).mp hi
    have hb : finrank K (s.get t) ≤ N := by
      have he := finrank_eq_card_basis e
      simpa only [he,Fintype.card_fin] using Submodule.finrank_le (s.get t)
    have hv := SchubertPivot.rankCount_le_cutoff v a.val ⟨finrank K (s.get t),by omega⟩
    have hw := SchubertPivot.rankCount_le_cutoff w a.val ⟨finrank K (s.get t),by omega⟩
    dsimp only [ai] at hp
    dsimp only at hv hw
    omega
  · intro h ia
    let a : Fin (N+1) := ⟨ia.2.val,by simpa only [prefixReferences,List.length_ofFn] using ia.2.isLt⟩
    have he := prefixReferences_get e ia.2
    rw [he]
    apply (L.quotientFieldSchubertQuotientFlag_field_stage_lift_iff D m hm K e w s hs f ia.1 a _).mpr
    have hb : finrank K (s.get ia.1) ≤ N := by
      have he := finrank_eq_card_basis e
      simpa only [he,Fintype.card_fin] using Submodule.finrank_le (s.get ia.1)
    have hv := SchubertPivot.rankCount_le_cutoff v a.val ⟨finrank K (s.get ia.1),by omega⟩
    have hw := SchubertPivot.rankCount_le_cutoff w a.val ⟨finrank K (s.get ia.1),by omega⟩
    have hh := h ia.1 a
    dsimp only [a] at hv hw hh ⊢
    omega

/-- For the complete profile, field receiver membership is EXACTLY the proved rank order. -/
theorem quotientFieldSchubertQuotientFlag_field_rankOrder_iff
    (hc : ∀ j : Fin N, ∃ t : Fin s.length, finrank K (s.get t) = j.val+1)
    (v : Equiv.Perm (Fin N)) (f : kTest ⟶ SchubertPivot.quotientObject K w) :
    (∃! z : kTest ⟶ L.quotientFieldFlagSchubertReceiver D m hm K s (prefixReferences e)
        (fun ia => finrank K (s.get ia.1)-SchubertPivot.rankCount v ia.2.val (finrank K (s.get ia.1))+1),
      z ≫ L.quotientFieldFlagSchubertInclusion D m hm K s (prefixReferences e)
        (fun ia => finrank K (s.get ia.1)-SchubertPivot.rankCount v ia.2.val (finrank K (s.get ia.1))+1) =
          f ≫ L.quotientFieldSchubertQuotientFlag D m hm K e w s hs) ↔
      SchubertPivot.rankLE w v := by
  rw [L.quotientFieldSchubertQuotientFlag_field_receiver_iff D m hm K e w s hs v f]
  constructor
  · intro h a b
    by_cases hb : b.val = 0
    · simp [hb,SchubertPivot.rankCount_filter]
    · let j : Fin N := ⟨b.val-1,by have := b.isLt; omega⟩
      obtain ⟨t,ht⟩ := hc j
      have ht' : finrank K (s.get t) = b.val := by dsimp only [j] at ht; omega
      simpa only [ht'] using h t a
  · intro h t a
    have hb : finrank K (s.get t) ≤ N := by
      have he := finrank_eq_card_basis e
      simpa only [he,Fintype.card_fin] using Submodule.finrank_le (s.get t)
    exact h a ⟨finrank K (s.get t),by omega⟩

/-- Two complete-profile quotient-cell points have the same label if their Z images agree. -/
theorem quotientFieldSchubertQuotientFlag_field_label_unique
    (hc : ∀ j : Fin N, ∃ t : Fin s.length, finrank K (s.get t) = j.val+1)
    (v : Equiv.Perm (Fin N)) (f : kTest ⟶ SchubertPivot.quotientObject K w)
    (g : kTest ⟶ SchubertPivot.quotientObject K v)
    (h : f ≫ L.quotientFieldSchubertQuotientFlag D m hm K e w s hs =
      g ≫ L.quotientFieldSchubertQuotientFlag D m hm K e v s hs) : w = v := by
  have hw := L.quotientFieldSchubertQuotientFlag_prefix_lift D m hm K e w s hs f
  have hv := L.quotientFieldSchubertQuotientFlag_prefix_lift D m hm K e v s hs g
  rw [h] at hw
  rw [← h] at hv
  exact SchubertPivot.rankLE_antisymm
    ((L.quotientFieldSchubertQuotientFlag_field_rankOrder_iff D m hm K e w s hs hc v f).mp hv)
    ((L.quotientFieldSchubertQuotientFlag_field_rankOrder_iff D m hm K e v s hs hc w g).mp hw)

/-- Inversion-coordinate maps of DISTINCT labels have disjoint field images in same Z. -/
theorem quotientFieldSchubertInversionFlag_field_label_unique
    (hc : ∀ j : Fin N, ∃ t : Fin s.length, finrank K (s.get t) = j.val+1)
    (v : Equiv.Perm (Fin N))
    (f : kTest ⟶ AffineEtaleReduction.affine (A := K) (MvPolynomial (SchubertPivot.inversionIndex w) K))
    (g : kTest ⟶ AffineEtaleReduction.affine (A := K) (MvPolynomial (SchubertPivot.inversionIndex v) K))
    (h : f ≫ L.quotientFieldSchubertInversionFlag D m hm K e w s hs =
      g ≫ L.quotientFieldSchubertInversionFlag D m hm K e v s hs) : w = v := by
  apply L.quotientFieldSchubertQuotientFlag_field_label_unique D m hm K e w s hs hc v
    (f ≫ (SchubertPivot.quotientIso K w).inv) (g ≫ (SchubertPivot.quotientIso K v).inv)
  rw [Category.assoc,Category.assoc,L.quotientFieldSchubertQuotientFlag_triangle,
    L.quotientFieldSchubertQuotientFlag_triangle]
  exact h

include hs in
/-- Cells of distinct labels have disjoint field images in same Z. -/
theorem quotientFieldSchubertCell_field_label_unique
    (hc : ∀ j : Fin N, ∃ t : Fin s.length, finrank K (s.get t) = j.val+1)
    (v : Equiv.Perm (Fin N))
    (f : kTest ⟶ L.quotientFieldSchubertCellObject D m hm K e w s)
    (g : kTest ⟶ L.quotientFieldSchubertCellObject D m hm K e v s)
    (h : f ≫ L.quotientFieldSchubertCellInclusion D m hm K e w s =
      g ≫ L.quotientFieldSchubertCellInclusion D m hm K e v s) : w = v := by
  apply L.quotientFieldSchubertInversionFlag_field_label_unique D m hm K e w s hs hc v
    (f ≫ (L.quotientFieldSchubertCellIso D m hm K e w s hs hc).hom)
    (g ≫ (L.quotientFieldSchubertCellIso D m hm K e v s hs hc).hom)
  exact (Category.assoc _ _ _).trans
    ((congrArg (fun z => f ≫ z) (L.quotientFieldSchubertCellIso_triangles D m hm K e w s hs hc).2).trans
      (h.trans ((congrArg (fun z => g ≫ z)
        (L.quotientFieldSchubertCellIso_triangles D m hm K e v s hs hc).2).symm.trans
        (Category.assoc _ _ _).symm)))

/-- Same chosen Borel supplies reference basis, ordered COMPLETE profile and field cell-label separation internally. -/
theorem quotientFieldBorelSchubert_field_label_unique :
    ∃ N : ℕ, ∃ e : Basis (Fin N) K (L.quotientFieldBorelLineIndex D m hm K → K),
      (∀ a : Fin (N+1), SchubertPrefix.space e a.val ∈ L.quotientFieldBorelChevalleyFlag D m hm K) ∧
      ∃ hs : (L.quotientFieldBorelChevalleyFlag D m hm K).Pairwise (· ≤ ·),
      ∀ (w v : Equiv.Perm (Fin N))
        (f : kTest ⟶ AffineEtaleReduction.affine (A := K) (MvPolynomial (SchubertPivot.inversionIndex w) K))
        (g : kTest ⟶ AffineEtaleReduction.affine (A := K) (MvPolynomial (SchubertPivot.inversionIndex v) K)),
        f ≫ L.quotientFieldSchubertInversionFlag D m hm K e w
          (L.quotientFieldBorelChevalleyFlag D m hm K) hs =
        g ≫ L.quotientFieldSchubertInversionFlag D m hm K e v
          (L.quotientFieldBorelChevalleyFlag D m hm K) hs → w = v := by
  obtain ⟨N,e,he,hs,hc,_⟩ := L.quotientFieldBorelSchubertRecovery D m hm K
  exact ⟨N,e,he,hs,fun w v f g h =>
    L.quotientFieldSchubertInversionFlag_field_label_unique D m hm K e w _ hs hc v f g h⟩
end LocalDensityMass.BasedLattice
