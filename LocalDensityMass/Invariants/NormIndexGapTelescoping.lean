import LocalDensityMass.Invariants.NormIndexGapMinimum
import Mathlib.Algebra.BigOperators.Intervals

/-! The gapwise positive-increment identity for the finite norm-congruence
lengths in the proof of `thm:volume-exponent`. -/
noncomputable section
open scoped BigOperators
namespace LocalDensityMass.BasedLattice

/-- A finite valley contributes no rises before its minimum. On the remaining
branch, natural subtraction telescopes without a unit-step hypothesis. -/
private theorem valley_positive_sum (a : ℕ → ℕ) (r k s : ℕ)
    (hrk : r ≤ k) (hks : k ≤ s)
    (hdown : ∀ i, r ≤ i → i < k → a (i+1) ≤ a i)
    (hup : ∀ i, k ≤ i → i < s → a i ≤ a (i+1)) :
    a k + (∑ i ∈ Finset.Ico r s, (a (i+1) - a i)) = a s := by
  have hzero : (∑ i ∈ Finset.Ico r k, (a (i+1) - a i)) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    exact Nat.sub_eq_zero_of_le (hdown i (Finset.mem_Ico.mp hi).1
      (Finset.mem_Ico.mp hi).2)
  have htel : ∀ t, k ≤ t → t ≤ s →
      a k + (∑ i ∈ Finset.Ico k t, (a (i+1) - a i)) = a t := by
    intro t hkt
    induction t, hkt using Nat.le_induction with
    | base => intro _; simp
    | succ t hkt ih =>
      intro hts
      rw [Finset.sum_Ico_succ_top hkt, ← Nat.add_assoc, ih (by omega)]
      have h := hup t hkt (by omega)
      omega
  have hsplit := Finset.sum_Ico_consecutive (fun i => a (i+1) - a i) hrk hks
  rw [hzero, zero_add] at hsplit
  rw [← hsplit]
  exact htel s hks le_rfl

variable {A F κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- On a consecutive Jordan gap, its minimum plus all positive
increments is the right endpoint. The fundamental-ideal value and
valley are produced internally, including either endpoint as a minimum. -/
theorem normCongruenceIndex_gap_positive_variation {r s : ℕ}
    (hrs : L.ConsecutiveJordanScales D r s) :
    ∃ f : ℕ, L.fundamentalGapValue D r s = ((f : ℤ) : WithTop ℤ) ∧
      (D.ramificationIndex - f / 2) +
        (∑ i ∈ Finset.Ico r s,
          ((L.normCongruenceIndex D (i+1)).toNat -
            (L.normCongruenceIndex D i).toNat)) =
        (L.normCongruenceIndex D s).toNat := by
  obtain ⟨k,f,hrk,hks,hdown,hup,hf,_hmin,hk⟩ := L.norm_index_eq_weighted_gap_minimum D hrs
  refine ⟨f,hf,?_⟩
  have h := valley_positive_sum (fun i => (L.normCongruenceIndex D i).toNat)
    r k s hrk hks hdown hup
  change (L.normCongruenceIndex D k).toNat = D.ramificationIndex - f / 2 at hk
  rwa [hk] at h

end LocalDensityMass.BasedLattice
