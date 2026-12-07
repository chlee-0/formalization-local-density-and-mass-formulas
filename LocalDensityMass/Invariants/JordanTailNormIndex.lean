import LocalDensityMass.Lattice.JordanRanks
import LocalDensityMass.Invariants.NormCongruenceIndex
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Weighted telescoping in the proof of `thm:volume-exponent`. The tail
ranks use the occurring scales and intrinsic ranks. The signed differences
use the lengths of the finite norm-congruence quotients. -/
noncomputable section
open scoped BigOperators
namespace LocalDensityMass.BasedLattice

private theorem weighted_tail_sum (S : Finset ℕ) (T : ℕ) (w a : ℕ → ℤ)
    (hT : ∀ j ∈ S, j ≤ T) :
    (∑ i ∈ Finset.range T, (∑ j ∈ S.filter (fun j => i < j), w j) *
      (a i - a (i+1))) = ∑ j ∈ S, w j * (a 0 - a j) := by
  calc
    _ = ∑ i ∈ Finset.range T, ∑ j ∈ S,
        if i < j then w j * (a i - a (i+1)) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_mul, Finset.sum_filter]
    _ = ∑ j ∈ S, ∑ i ∈ Finset.range T,
        if i < j then w j * (a i - a (i+1)) else 0 := Finset.sum_comm
    _ = ∑ j ∈ S, w j * (a 0 - a j) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hfilter : (Finset.range T).filter (fun i => i < j) = Finset.range j := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_range]
        have hb := hT j hj
        omega
      rw [← Finset.sum_filter, hfilter, ← Finset.mul_sum, Finset.sum_range_sub']

variable {A F κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ)

private theorem occurring_scale_le_bound (j : ℕ) (hj : j ∈ L.jordanScales D) :
    j ≤ L.jordanScaleBound D.uniformizer D.uniformizer_irreducible := by
  let J := L.jordanAssembly D.uniformizer D.uniformizer_irreducible
  change j ∈ Finset.univ.image J.scale at hj
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hj
  exact J.decomposition.scale_le_largest J.scale k

/-- Expand the source tail rank, interchange finite sums and telescope. Both
subtractions are in ℤ, so descending steps are retained with their sign. -/
theorem jordanTailRank_normCongruenceIndex_telescope :
    (∑ i ∈ Finset.range (L.jordanScaleBound D.uniformizer D.uniformizer_irreducible),
      (∑ j ∈ (L.jordanScales D).filter (fun j => i < j), (L.jordanRank D j : ℤ)) *
        (((L.normCongruenceIndex D i).toNat : ℤ) -
          ((L.normCongruenceIndex D (i+1)).toNat : ℤ))) =
      ∑ j ∈ L.jordanScales D, (L.jordanRank D j : ℤ) *
        (((L.normCongruenceIndex D 0).toNat : ℤ) -
          ((L.normCongruenceIndex D j).toNat : ℤ)) := by
  exact weighted_tail_sum (L.jordanScales D)
    (L.jordanScaleBound D.uniformizer D.uniformizer_irreducible)
    (fun j => (L.jordanRank D j : ℤ))
    (fun i => ((L.normCongruenceIndex D i).toNat : ℤ))
    (L.occurring_scale_le_bound D)

end LocalDensityMass.BasedLattice
