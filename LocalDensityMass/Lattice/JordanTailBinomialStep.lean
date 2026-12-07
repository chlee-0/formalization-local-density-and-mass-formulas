import LocalDensityMass.Lattice.JordanRanks
import LocalDensityMass.Invariants.NormCongruenceIndex
import Mathlib.Data.Nat.Choose.Basic

/-! Local binomial expansion in the proof of `thm:volume-exponent`.
The positive tail rank and unit variation give a nonnegative binomial
argument before passage to signed integer arithmetic. -/
noncomputable section
open scoped BigOperators
namespace LocalDensityMass.BasedLattice

private theorem binomial_unit_step (m a b : ℕ) (hm : 0 < m)
    (hba : b ≤ a+1) (hab : a ≤ b+1) :
    ((m+a-b : ℕ) : ℤ) = (m : ℤ) + (a : ℤ) - (b : ℤ) ∧
      ((m+a-b).choose 2 : ℤ) = (m.choose 2 : ℤ) +
        (m : ℤ) * ((a : ℤ) - (b : ℤ)) + ((b-a : ℕ) : ℤ) := by
  have hle : b ≤ m+a := by omega
  constructor
  · omega
  · by_cases he : a = b
    · subst b
      simp
    · by_cases hlt : a < b
      · have hb : b = a+1 := by omega
        subst b
        cases m with
        | zero => omega
        | succ k =>
          have harg : k+1+a-(a+1) = k := by omega
          have hinc : (a+1)-a = 1 := by omega
          rw [harg, hinc, Nat.choose_succ_succ, Nat.choose_one_right]
          simp only [Nat.cast_add, Nat.cast_one, Nat.cast_succ]
          ring
      · have ha : a = b+1 := by omega
        subst a
        have harg : m+(b+1)-b = m+1 := by omega
        have hinc : b-(b+1) = 0 := by omega
        rw [harg, hinc, Nat.choose_succ_succ, Nat.choose_one_right]
        simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero]
        ring

variable {A F κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ)

private theorem tail_rank_pos (i : ℕ)
    (hi : i < L.jordanScaleBound D.uniformizer D.uniformizer_irreducible) :
    0 < ∑ j ∈ (L.jordanScales D).filter (fun j => i < j), L.jordanRank D j := by
  let J := L.jordanAssembly D.uniformizer D.uniformizer_irreducible
  obtain ⟨j, hj⟩ := J.decomposition.largestScale_occurs J.scale
  have hs : J.scale j ∈ L.jordanScales D := by
    change J.scale j ∈ Finset.univ.image J.scale
    exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
  have hlast : J.scale j = L.jordanScaleBound D.uniformizer D.uniformizer_irreducible := hj
  apply Finset.sum_pos_iff.mpr
  refine ⟨J.scale j, Finset.mem_filter.mpr ⟨hs, ?_⟩,
    (L.mem_jordanScales D _).mp hs⟩
  rwa [hlast]

/-- The exact source expansion on its summation levels. The first clause rules
out truncation of the binomial argument. The positive part is natural b-a. -/
theorem jordanTailRank_normIndex_binomial_step (i : ℕ)
    (hi : i < L.jordanScaleBound D.uniformizer D.uniformizer_irreducible) :
    let m := ∑ j ∈ (L.jordanScales D).filter (fun j => i < j), L.jordanRank D j
    let a := (L.normCongruenceIndex D i).toNat
    let b := (L.normCongruenceIndex D (i+1)).toNat
    ((m+a-b : ℕ) : ℤ) = (m : ℤ) + (a : ℤ) - (b : ℤ) ∧
      ((m+a-b).choose 2 : ℤ) = (m.choose 2 : ℤ) +
        (m : ℤ) * ((a : ℤ) - (b : ℤ)) + ((b-a : ℕ) : ℤ) := by
  have hv := abs_le.mp (L.normCongruenceIndex_toNat_variation D i)
  exact binomial_unit_step
    (∑ j ∈ (L.jordanScales D).filter (fun j => i < j), L.jordanRank D j)
    (L.normCongruenceIndex D i).toNat (L.normCongruenceIndex D (i+1)).toNat
    (L.tail_rank_pos D i hi) (by omega) (by omega)

end LocalDensityMass.BasedLattice
