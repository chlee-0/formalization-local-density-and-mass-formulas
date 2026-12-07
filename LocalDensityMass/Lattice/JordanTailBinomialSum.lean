import LocalDensityMass.Lattice.JordanRanks
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! The finite binomial tail-rank sum in `thm:volume-exponent`. Diagonal
choices and ordered cross-scale pairs are counted at each level below their
first occurring scale, using the intrinsic Jordan ranks. -/
noncomputable section
open scoped BigOperators
namespace LocalDensityMass.BasedLattice

private theorem choose_add_two (a b : ℕ) :
    (a+b).choose 2 = a.choose 2 + b.choose 2 + a*b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.add_succ, Nat.choose_succ_succ, Nat.choose_one_right, ih,
      Nat.choose_succ_succ, Nat.choose_one_right]
    simp only [Nat.succ_eq_add_one]
    ring

private theorem choose_sum_weights (S : Finset ℕ) (w : ℕ → ℕ) :
    (∑ j ∈ S, w j).choose 2 =
      (∑ j ∈ S, (w j).choose 2) +
        ∑ j ∈ S, ∑ k ∈ S.filter (fun k => j < k), w j * w k := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert x S hx ih =>
    have hn : x ∉ S := fun h => (lt_irrefl x) (hx x h)
    have htop : (insert x S).filter (fun k => x < k) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro k hk
      obtain ⟨hk, hxk⟩ := Finset.mem_filter.mp hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact (lt_irrefl _ hxk)
      · exact (lt_asymm (hx k hk) hxk)
    have hfilter (j : ℕ) (hj : j ∈ S) :
        (insert x S).filter (fun k => j < k) = insert x (S.filter (fun k => j < k)) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_insert]
      have hjx := hx j hj
      constructor
      · rintro ⟨hk, hjk⟩
        rcases hk with rfl | hk
        · exact Or.inl rfl
        · exact Or.inr ⟨hk, hjk⟩
      · rintro (rfl | ⟨hk, hjk⟩)
        · exact ⟨Or.inl rfl, hjx⟩
        · exact ⟨Or.inr hk, hjk⟩
    have hpair :
        (∑ j ∈ insert x S, ∑ k ∈ (insert x S).filter (fun k => j < k), w j * w k) =
          (∑ j ∈ S, ∑ k ∈ S.filter (fun k => j < k), w j * w k) +
            (∑ j ∈ S, w j) * w x := by
      rw [Finset.sum_insert hn, htop, Finset.sum_empty, zero_add]
      calc
        _ = ∑ j ∈ S, (w j * w x + ∑ k ∈ S.filter (fun k => j < k), w j * w k) := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [hfilter j hj, Finset.sum_insert (fun h => hn (Finset.mem_filter.mp h).1)]
        _ = _ := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul]
          exact Nat.add_comm _ _
    rw [Finset.sum_insert hn, choose_add_two, ih, Finset.sum_insert hn, hpair]
    ring

private theorem sum_tail_weights (S : Finset ℕ) (T : ℕ) (f : ℕ → ℕ)
    (hT : ∀ j ∈ S, j ≤ T) :
    (∑ i ∈ Finset.range T, ∑ j ∈ S.filter (fun j => i < j), f j) =
      ∑ j ∈ S, j * f j := by
  calc
    _ = ∑ i ∈ Finset.range T, ∑ j ∈ S, if i < j then f j else 0 := by
      simp_rw [Finset.sum_filter]
    _ = ∑ j ∈ S, ∑ i ∈ Finset.range T, if i < j then f j else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j hj
      have hfilter : (Finset.range T).filter (fun i => i < j) = Finset.range j := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_range]
        have hb := hT j hj
        omega
      rw [← Finset.sum_filter, hfilter]
      simp [nsmul_eq_mul]

private theorem tail_choose_two_sum (S : Finset ℕ) (T : ℕ) (w : ℕ → ℕ)
    (hT : ∀ j ∈ S, j ≤ T) :
    (∑ i ∈ Finset.range T, (∑ j ∈ S.filter (fun j => i < j), w j).choose 2) =
      (∑ j ∈ S, j * ((w j).choose 2)) +
        ∑ j ∈ S, ∑ k ∈ S.filter (fun k => j < k), j * w j * w k := by
  calc
    _ = ∑ i ∈ Finset.range T,
        ((∑ j ∈ S.filter (fun j => i < j), (w j).choose 2) +
          ∑ j ∈ S.filter (fun j => i < j),
            ∑ k ∈ S.filter (fun k => j < k), w j * w k) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [choose_sum_weights]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      have hij := (Finset.mem_filter.mp hj).2
      have hfilter :
          (S.filter (fun k => i < k)).filter (fun k => j < k) = S.filter (fun k => j < k) := by
        ext k
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨⟨hk, hik⟩, hjk⟩
          exact ⟨hk, hjk⟩
        · rintro ⟨hk, hjk⟩
          exact ⟨⟨hk, lt_trans hij hjk⟩, hjk⟩
      rw [hfilter]
    _ = (∑ j ∈ S, j * ((w j).choose 2)) +
        ∑ j ∈ S, j * (∑ k ∈ S.filter (fun k => j < k), w j * w k) := by
      rw [Finset.sum_add_distrib, sum_tail_weights S T _ hT, sum_tail_weights S T _ hT]
    _ = _ := by simp_rw [Finset.mul_sum, Nat.mul_assoc]

variable {A F κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- The exact source diagonal and ordered cross-scale expansion. No positive
scale, contiguous support or supplied bound is required. -/
theorem jordanTailRank_choose_two_sum :
    (∑ i ∈ Finset.range (L.jordanScaleBound D.uniformizer D.uniformizer_irreducible),
      (∑ j ∈ (L.jordanScales D).filter (fun j => i < j), L.jordanRank D j).choose 2) =
      (∑ j ∈ L.jordanScales D, j * ((L.jordanRank D j).choose 2)) +
        ∑ j ∈ L.jordanScales D,
          ∑ k ∈ (L.jordanScales D).filter (fun k => j < k),
            j * L.jordanRank D j * L.jordanRank D k := by
  apply tail_choose_two_sum
  intro j hj
  let J := L.jordanAssembly D.uniformizer D.uniformizer_irreducible
  change j ∈ Finset.univ.image J.scale at hj
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hj
  exact J.decomposition.scale_le_largest J.scale k

end LocalDensityMass.BasedLattice
