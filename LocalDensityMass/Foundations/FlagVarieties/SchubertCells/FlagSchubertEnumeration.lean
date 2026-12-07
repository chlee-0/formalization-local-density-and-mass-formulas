import LocalDensityMass.Foundations.FlagVarieties.SchubertCells.FlagSchubertOrder

/-! A finite increasing enumeration of the Schubert rank order.
Initial segments are downsets. A linear extension does not make incomparable
rank receivers comparable and does not itself construct their closed union. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module MonoidalCategory
  CartesianMonoidalCategory Opposite
open scoped BigOperators TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.SchubertPivot
variable {n : ℕ}

/-- The negative sum of the COMPLETE literal rank table, with integer subtraction. -/
def rankWeight (w : Equiv.Perm (Fin n)) : ℤ :=
  - ∑ ab : Fin (n+1) × Fin (n+1), (rankCount w ab.1.val ab.2.val : ℤ)

/-- Reverse rank-count comparison increases this finite weight. -/
theorem rankWeight_mono {v w : Equiv.Perm (Fin n)} (h : rankLE v w) :
    rankWeight v ≤ rankWeight w := by
  apply neg_le_neg
  exact Finset.sum_le_sum (fun ab _ => Int.ofNat_le.mpr (h ab.1 ab.2))

/-- Equal weights of comparable labels force equality of the permutations. -/
theorem rankWeight_eq_of_rankLE {v w : Equiv.Perm (Fin n)} (h : rankLE v w)
    (he : rankWeight v = rankWeight w) : v = w := by
  have hs : (∑ ab : Fin (n+1) × Fin (n+1), (rankCount w ab.1.val ab.2.val : ℤ)) =
      ∑ ab : Fin (n+1) × Fin (n+1), (rankCount v ab.1.val ab.2.val : ℤ) := by
    unfold rankWeight at he
    omega
  have hi := (Finset.sum_eq_sum_iff_of_le
    (fun ab (_ : ab ∈ (Finset.univ : Finset (Fin (n+1) × Fin (n+1)))) =>
      Int.ofNat_le.mpr (h ab.1 ab.2))).mp hs
  apply rankCount_injective
  intro a b
  exact (Int.ofNat_inj.mp (hi (a,b) (Finset.mem_univ _))).symm

/-- A tie breaker changes no comparison in the partial order. -/
def rankKey (w : Equiv.Perm (Fin n)) : ℤ ×ₗ Fin (Fintype.card (Equiv.Perm (Fin n))) :=
  toLex (rankWeight w, Fintype.equivFin _ w)

theorem rankKey_injective : Function.Injective (rankKey (n := n)) := by
  intro v w h
  apply (Fintype.equivFin (Equiv.Perm (Fin n))).injective
  exact congrArg (fun z => (ofLex z).2) h

/-- Every rank comparison is retained by the lexicographic key. -/
theorem rankKey_mono {v w : Equiv.Perm (Fin n)} (h : rankLE v w) : rankKey v ≤ rankKey w := by
  apply Prod.Lex.toLex_le_toLex.mpr
  obtain he | hl := (rankWeight_mono h).eq_or_lt
  · have hw := rankWeight_eq_of_rankLE h he
    subst w
    exact Or.inr ⟨rfl,le_rfl⟩
  · exact Or.inl hl

/-- Finite linear extension. No public order instance is changed. -/
@[instance_reducible] def rankLinearOrder : LinearOrder (Equiv.Perm (Fin n)) :=
  LinearOrder.lift' rankKey rankKey_injective

/-- Every permutation occurs exactly once, including n=0. -/
def rankEnumeration : Fin (Fintype.card (Equiv.Perm (Fin n))) ≃ Equiv.Perm (Fin n) := by
  letI := rankLinearOrder (n := n)
  exact (Fintype.orderIsoFinOfCardEq (Equiv.Perm (Fin n)) rfl).toEquiv

/-- Rank comparisons occur in increasing positions in the finite enumeration. -/
theorem rankEnumeration_increasing {v w : Equiv.Perm (Fin n)} (h : rankLE v w) :
    rankEnumeration.symm v ≤ rankEnumeration.symm w := by
  letI := rankLinearOrder (n := n)
  exact (Fintype.orderIsoFinOfCardEq (Equiv.Perm (Fin n)) rfl).symm.monotone (rankKey_mono h)

/-- Every initial segment is a downset for the rank-count partial order. -/
theorem rankEnumeration_initial_downset (k : ℕ) {v w : Equiv.Perm (Fin n)}
    (h : rankLE v w) (hw : (rankEnumeration.symm w).val < k) :
    (rankEnumeration.symm v).val < k :=
  lt_of_le_of_lt (rankEnumeration_increasing h) hw

/-- Distinct comparable labels occur in strictly increasing positions. -/
theorem rankEnumeration_strict {v w : Equiv.Perm (Fin n)} (h : rankLE v w) (hne : v ≠ w) :
    rankEnumeration.symm v < rankEnumeration.symm w := by
  apply lt_of_le_of_ne (rankEnumeration_increasing h)
  intro he
  exact hne (rankEnumeration.symm.injective he)
/-- Literal finite initial labels, for later whole closed unions. -/
def rankInitialLabels (k : ℕ) : Finset (Equiv.Perm (Fin n)) := by
  classical
  exact Finset.univ.filter (fun w => (rankEnumeration.symm w).val < k)

theorem mem_rankInitialLabels (k : ℕ) (w : Equiv.Perm (Fin n)) :
    w ∈ rankInitialLabels k ↔ (rankEnumeration.symm w).val < k := by
  classical
  simp [rankInitialLabels]

/-- The finite initial labels increase with the cutoff. -/
theorem rankInitialLabels_mono : Monotone (rankInitialLabels (n := n)) := by
  intro k l h w hw
  exact (mem_rankInitialLabels l w).mpr (lt_of_lt_of_le ((mem_rankInitialLabels k w).mp hw) h)

/-- The whole finite permutation family is exhausted at its cardinality. -/
theorem rankInitialLabels_full :
    rankInitialLabels (n := n) (Fintype.card (Equiv.Perm (Fin n))) = Finset.univ := by
  classical
  ext w
  simp only [mem_rankInitialLabels, Finset.mem_univ, iff_true]
  exact (rankEnumeration.symm w).isLt

/-- The initial finite label set starts empty. -/
theorem rankInitialLabels_zero : rankInitialLabels (n := n) 0 = ∅ := by
  classical
  ext w
  simp [mem_rankInitialLabels]

/-- Each finite step adds exactly the next permutation label. -/
theorem rankInitialLabels_succ (k : ℕ) (hk : k < Fintype.card (Equiv.Perm (Fin n))) :
    rankInitialLabels (n := n) (k+1) =
      Insert.insert (rankEnumeration ⟨k,hk⟩) (rankInitialLabels k) := by
  classical
  ext w
  rw [mem_rankInitialLabels,Finset.mem_insert,mem_rankInitialLabels]
  constructor
  · intro hw
    by_cases he : w = rankEnumeration ⟨k,hk⟩
    · exact Or.inl he
    · right
      have hn : (rankEnumeration.symm w).val ≠ k := by
        intro hval
        have hpos : rankEnumeration.symm w = ⟨k,hk⟩ := Fin.ext hval
        exact he ((rankEnumeration.apply_symm_apply w).symm.trans (congrArg rankEnumeration hpos))
      omega
  · rintro (rfl | hw)
    · simpa only [Equiv.symm_apply_apply] using Nat.lt_succ_self k
    · omega

/-- Initial membership is preserved by every predecessor in the rank order. -/
theorem rankInitialLabels_downset (k : ℕ) {v w : Equiv.Perm (Fin n)}
    (h : rankLE v w) (hw : w ∈ rankInitialLabels k) : v ∈ rankInitialLabels k :=
  (mem_rankInitialLabels k v).mpr
    (rankEnumeration_initial_downset k h ((mem_rankInitialLabels k w).mp hw))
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
variable (s : List (Submodule K (L.quotientFieldBorelLineIndex D m hm K → K)))

variable {N : ℕ} (e : Basis (Fin N) K (L.quotientFieldBorelLineIndex D m hm K → K))

/-- The increasing enumeration indexes receivers; incomparable labels remain incomparable. -/
theorem quotientFieldSchubert_enumeration_comparison
    (i j : Fin (Fintype.card (Equiv.Perm (Fin N))))
    (h : SchubertPivot.rankLE (SchubertPivot.rankEnumeration i) (SchubertPivot.rankEnumeration j)) :
    i ≤ j ∧
    ∃! z : L.quotientFieldFlagSchubertReceiver D m hm K s (prefixReferences e)
        (fun ia => finrank K (s.get ia.1) - SchubertPivot.rankCount (SchubertPivot.rankEnumeration i) ia.2.val (finrank K (s.get ia.1)) + 1) ⟶
      L.quotientFieldFlagSchubertReceiver D m hm K s (prefixReferences e)
        (fun ia => finrank K (s.get ia.1) - SchubertPivot.rankCount (SchubertPivot.rankEnumeration j) ia.2.val (finrank K (s.get ia.1)) + 1),
      z ≫ L.quotientFieldFlagSchubertInclusion D m hm K s (prefixReferences e)
        (fun ia => finrank K (s.get ia.1) - SchubertPivot.rankCount (SchubertPivot.rankEnumeration j) ia.2.val (finrank K (s.get ia.1)) + 1) =
      L.quotientFieldFlagSchubertInclusion D m hm K s (prefixReferences e)
        (fun ia => finrank K (s.get ia.1) - SchubertPivot.rankCount (SchubertPivot.rankEnumeration i) ia.2.val (finrank K (s.get ia.1)) + 1) ∧
      IsClosedImmersion z.left := by
  refine ⟨?_,L.quotientFieldSchubert_rankOrder_inclusion D m hm K s e _ _ h⟩
  simpa only [Equiv.symm_apply_apply] using SchubertPivot.rankEnumeration_increasing h

/-- Every initial receiver label contains all its rank-order predecessors. -/
theorem quotientFieldSchubert_initial_receiver
    (k : ℕ) (v w : Equiv.Perm (Fin N)) (h : SchubertPivot.rankLE v w)
    (hw : w ∈ SchubertPivot.rankInitialLabels k) :
    v ∈ SchubertPivot.rankInitialLabels k ∧
    ∃! z : L.quotientFieldFlagSchubertReceiver D m hm K s (prefixReferences e)
        (fun ia => finrank K (s.get ia.1) - SchubertPivot.rankCount v ia.2.val (finrank K (s.get ia.1)) + 1) ⟶
      L.quotientFieldFlagSchubertReceiver D m hm K s (prefixReferences e)
        (fun ia => finrank K (s.get ia.1) - SchubertPivot.rankCount w ia.2.val (finrank K (s.get ia.1)) + 1),
      z ≫ L.quotientFieldFlagSchubertInclusion D m hm K s (prefixReferences e)
        (fun ia => finrank K (s.get ia.1) - SchubertPivot.rankCount w ia.2.val (finrank K (s.get ia.1)) + 1) =
      L.quotientFieldFlagSchubertInclusion D m hm K s (prefixReferences e)
        (fun ia => finrank K (s.get ia.1) - SchubertPivot.rankCount v ia.2.val (finrank K (s.get ia.1)) + 1) ∧
      IsClosedImmersion z.left := by
  exact ⟨SchubertPivot.rankInitialLabels_downset k h hw,
    L.quotientFieldSchubert_rankOrder_inclusion D m hm K s e v w h⟩

/-- Same chosen Borel supplies reference data and the full increasing receiver indexing internally. -/
theorem quotientFieldBorelSchubert_enumeration :
    ∃ N : ℕ, ∃ e : Basis (Fin N) K (L.quotientFieldBorelLineIndex D m hm K → K),
      (∀ a : Fin (N+1), SchubertPrefix.space e a.val ∈ L.quotientFieldBorelChevalleyFlag D m hm K) ∧
      ∃ σ : Fin (Fintype.card (Equiv.Perm (Fin N))) ≃ Equiv.Perm (Fin N),
        (∀ v w, SchubertPivot.rankLE v w → σ.symm v ≤ σ.symm w) ∧
        ∀ (i j : Fin (Fintype.card (Equiv.Perm (Fin N)))), SchubertPivot.rankLE (σ i) (σ j) →
          i ≤ j ∧
    ∃! z : L.quotientFieldFlagSchubertReceiver D m hm K s (prefixReferences e)
        (fun ia => finrank K (s.get ia.1) - SchubertPivot.rankCount (σ i) ia.2.val (finrank K (s.get ia.1)) + 1) ⟶
      L.quotientFieldFlagSchubertReceiver D m hm K s (prefixReferences e)
        (fun ia => finrank K (s.get ia.1) - SchubertPivot.rankCount (σ j) ia.2.val (finrank K (s.get ia.1)) + 1),
      z ≫ L.quotientFieldFlagSchubertInclusion D m hm K s (prefixReferences e)
        (fun ia => finrank K (s.get ia.1) - SchubertPivot.rankCount (σ j) ia.2.val (finrank K (s.get ia.1)) + 1) =
      L.quotientFieldFlagSchubertInclusion D m hm K s (prefixReferences e)
        (fun ia => finrank K (s.get ia.1) - SchubertPivot.rankCount (σ i) ia.2.val (finrank K (s.get ia.1)) + 1) ∧
      IsClosedImmersion z.left := by
  obtain ⟨N,e,he⟩ := L.quotientFieldBorelSchubertPrefix_basis D m hm K
  exact ⟨N,e,he,SchubertPivot.rankEnumeration,
    fun _ _ h => SchubertPivot.rankEnumeration_increasing h,
    fun i j h => L.quotientFieldSchubert_enumeration_comparison D m hm K s e i j h⟩
end LocalDensityMass.BasedLattice
