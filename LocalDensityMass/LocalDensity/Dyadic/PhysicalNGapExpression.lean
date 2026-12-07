import LocalDensityMass.LocalDensity.Dyadic.PhysicalNTailRankCancellation
import LocalDensityMass.Foundations.LatticeTheory.NormGapPartition

/-! Physical N after its initial positive prefix is absorbed.
The gap valleys/minima and closed weighted formula remain separate. -/
noncomputable section
open scoped BigOperators
namespace LocalDensityMass.BasedLattice
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- Same lattice exponent with every positive increment assigned to
its consecutive gap. No initial segment is omitted. -/
theorem physicalLatticeExponent_gap_expression :
    L.physicalLatticeExponent D =
      ((∑ s ∈ L.jordanScales D,(s:ℤ)*((L.jordanRank D s).choose 2:ℤ))+
        ∑ s ∈ L.jordanScales D,∑ k ∈ L.jordanScales D,
          if s < k then (s:ℤ)*(L.jordanRank D s:ℤ)*(L.jordanRank D k:ℤ) else 0)+
      (∑ s ∈ L.jordanScales D,(L.jordanRank D s:ℤ)*
        (((L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible s+
          L.canonicalWeightExponent D.uniformizer D.uniformizer_irreducible s)/2:ℕ):ℤ))+
      ((L.normCongruenceIndex D (L.firstJordanScale D)).toNat:ℤ)+
      ∑ g ∈ L.jordanGaps D,∑ i ∈ Finset.Ico g.1 g.2,
        (((L.normCongruenceIndex D (i+1)).toNat-
          (L.normCongruenceIndex D i).toNat:ℕ):ℤ) := by
  classical
  rw [L.physicalLatticeExponent_tail_rank_cancellation D,
    L.normIndex_positive_sum_partition D]
  have h := L.normIndex_initial_positive_sum D
  omega
end LocalDensityMass.BasedLattice
