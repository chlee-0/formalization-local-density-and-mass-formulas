import LocalDensityMass.Invariants.JordanTailNormIndex
import LocalDensityMass.Lattice.JordanTailBinomialStep
import LocalDensityMass.Lattice.JordanTailBinomialSum
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! The finite level-binomial assembly in `thm:volume-exponent`, with the
positive increments still expressed as a sum. -/
noncomputable section
open scoped BigOperators
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- Sum the local expansion, diagonal/cross-scale count and weighted
telescope. The remaining positive-increment sum is intentionally unevaluated. -/
theorem normCongruenceIndex_level_binomial_sum :
    let S := L.jordanScales D
    let s := L.jordanScaleBound D.uniformizer D.uniformizer_irreducible
    let a : ℕ → ℕ := fun i => (L.normCongruenceIndex D i).toNat
    let m : ℕ → ℕ := fun i => ∑ j ∈ S.filter (fun j => i < j), L.jordanRank D j
    (∑ i ∈ Finset.range s, ((m i+a i-a (i+1)).choose 2 : ℤ)) =
      ((∑ j ∈ S, (j : ℤ) * ((L.jordanRank D j).choose 2 : ℤ)) +
        ∑ j ∈ S, ∑ k ∈ S.filter (fun k => j < k),
          (j : ℤ) * (L.jordanRank D j : ℤ) * (L.jordanRank D k : ℤ)) +
        (∑ j ∈ S, (L.jordanRank D j : ℤ) * ((a 0 : ℤ) - (a j : ℤ))) +
        ∑ i ∈ Finset.range s, ((a (i+1)-a i : ℕ) : ℤ) := by
  let S := L.jordanScales D
  let s := L.jordanScaleBound D.uniformizer D.uniformizer_irreducible
  let a : ℕ → ℕ := fun i => (L.normCongruenceIndex D i).toNat
  let m : ℕ → ℕ := fun i => ∑ j ∈ S.filter (fun j => i < j), L.jordanRank D j
  change (∑ i ∈ Finset.range s, ((m i+a i-a (i+1)).choose 2 : ℤ)) = _
  have hsplit :
      (∑ i ∈ Finset.range s, ((m i+a i-a (i+1)).choose 2 : ℤ)) =
        (∑ i ∈ Finset.range s, ((m i).choose 2 : ℤ)) +
          (∑ i ∈ Finset.range s, (m i : ℤ) * ((a i : ℤ) - (a (i+1) : ℤ))) +
          ∑ i ∈ Finset.range s, ((a (i+1)-a i : ℕ) : ℤ) := by
    calc
      _ = ∑ i ∈ Finset.range s,
          (((m i).choose 2 : ℤ) + (m i : ℤ) * ((a i : ℤ) - (a (i+1) : ℤ)) +
            ((a (i+1)-a i : ℕ) : ℤ)) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact (L.jordanTailRank_normIndex_binomial_step D i (Finset.mem_range.mp hi)).2
      _ = _ := by simp only [Finset.sum_add_distrib]
  have hbin :
      (∑ i ∈ Finset.range s, ((m i).choose 2 : ℤ)) =
        (∑ j ∈ S, (j : ℤ) * ((L.jordanRank D j).choose 2 : ℤ)) +
          ∑ j ∈ S, ∑ k ∈ S.filter (fun k => j < k),
            (j : ℤ) * (L.jordanRank D j : ℤ) * (L.jordanRank D k : ℤ) := by
    have h := congrArg (fun x : ℕ => (x : ℤ)) (L.jordanTailRank_choose_two_sum D)
    simpa only [S, s, m, Nat.cast_sum, Nat.cast_add, Nat.cast_mul] using h
  have hweighted :
      (∑ i ∈ Finset.range s, (m i : ℤ) * ((a i : ℤ) - (a (i+1) : ℤ))) =
        ∑ j ∈ S, (L.jordanRank D j : ℤ) * ((a 0 : ℤ) - (a j : ℤ)) := by
    simpa only [S, s, m, a, Nat.cast_sum] using
      (L.jordanTailRank_normCongruenceIndex_telescope D)
  rw [hsplit, hbin, hweighted]

end LocalDensityMass.BasedLattice
