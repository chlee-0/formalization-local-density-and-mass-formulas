import LocalDensityMass.Invariants.NormIndexLevelBinomialSum
import LocalDensityMass.Invariants.NormIndexGlobalPositiveVariation
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Substitution of the global gap identity into the finite level sum in
`thm:volume-exponent`, with the gap exponents derived from the lattice. -/
noncomputable section
open scoped BigOperators
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- Eliminate the positive-increment sum using the gap exponents.
Natural positive-part costs are cast intact. All signed endpoint arithmetic is in ℤ. -/
theorem normCongruenceIndex_level_gap_sum :
    let S := L.jordanScales D
    let s := L.jordanScaleBound D.uniformizer D.uniformizer_irreducible
    let a : ℕ → ℕ := fun i => (L.normCongruenceIndex D i).toNat
    let m : ℕ → ℕ := fun i => ∑ j ∈ S.filter (fun j => i < j), L.jordanRank D j
    ∃ f : (ℕ × ℕ) → ℕ,
      (∀ g ∈ L.jordanGaps D,
        L.fundamentalGapValue D g.1 g.2 = ((f g : ℤ) : WithTop ℤ)) ∧
      (∑ i ∈ Finset.range s, ((m i+a i-a (i+1)).choose 2 : ℤ)) +
        (∑ g ∈ L.jordanGaps D, ((D.ramificationIndex - f g / 2 : ℕ) : ℤ)) +
        (a 0 : ℤ) =
          ((∑ j ∈ S, (j : ℤ) * ((L.jordanRank D j).choose 2 : ℤ)) +
            ∑ j ∈ S, ∑ k ∈ S.filter (fun k => j < k),
              (j : ℤ) * (L.jordanRank D j : ℤ) * (L.jordanRank D k : ℤ)) +
          ∑ j ∈ S, ((L.jordanRank D j : ℤ) * ((a 0 : ℤ) - (a j : ℤ)) +
            (a j : ℤ)) := by
  classical
  let S := L.jordanScales D
  let s := L.jordanScaleBound D.uniformizer D.uniformizer_irreducible
  let a : ℕ → ℕ := fun i => (L.normCongruenceIndex D i).toNat
  let m : ℕ → ℕ := fun i => ∑ j ∈ S.filter (fun j => i < j), L.jordanRank D j
  obtain ⟨f,hf,hgap⟩ := L.normCongruenceIndex_global_positive_variation D
  refine ⟨f,hf,?_⟩
  change (∑ i ∈ Finset.range s, ((m i+a i-a (i+1)).choose 2 : ℤ)) +
      (∑ g ∈ L.jordanGaps D, ((D.ramificationIndex - f g / 2 : ℕ) : ℤ)) +
      (a 0 : ℤ) =
        ((∑ j ∈ S, (j : ℤ) * ((L.jordanRank D j).choose 2 : ℤ)) +
          ∑ j ∈ S, ∑ k ∈ S.filter (fun k => j < k),
            (j : ℤ) * (L.jordanRank D j : ℤ) * (L.jordanRank D k : ℤ)) +
        ∑ j ∈ S, ((L.jordanRank D j : ℤ) * ((a 0 : ℤ) - (a j : ℤ)) +
          (a j : ℤ))
  have hlevel :
      (∑ i ∈ Finset.range s, ((m i+a i-a (i+1)).choose 2 : ℤ)) =
        ((∑ j ∈ S, (j : ℤ) * ((L.jordanRank D j).choose 2 : ℤ)) +
          ∑ j ∈ S, ∑ k ∈ S.filter (fun k => j < k),
            (j : ℤ) * (L.jordanRank D j : ℤ) * (L.jordanRank D k : ℤ)) +
        (∑ j ∈ S, (L.jordanRank D j : ℤ) * ((a 0 : ℤ) - (a j : ℤ))) +
        ∑ i ∈ Finset.range s, ((a (i+1)-a i : ℕ) : ℤ) :=
    L.normCongruenceIndex_level_binomial_sum D
  have hgapZ :
      (a 0 : ℤ) +
        (∑ i ∈ Finset.range s, ((a (i+1)-a i : ℕ) : ℤ)) +
        (∑ g ∈ L.jordanGaps D, ((D.ramificationIndex - f g / 2 : ℕ) : ℤ)) =
          ∑ j ∈ S, (a j : ℤ) := by
    have h := congrArg (fun x : ℕ => (x : ℤ)) hgap
    simpa only [Nat.cast_add, Nat.cast_sum] using h
  rw [Finset.sum_add_distrib]
  omega

end LocalDensityMass.BasedLattice
