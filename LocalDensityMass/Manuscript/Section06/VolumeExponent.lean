import LocalDensityMass.LocalDensity.Dyadic.PhysicalNWeightedGapDeficit
import LocalDensityMass.Invariants.NormIndexLevelGapSum

/-! The physical lattice-index exponent with the fundamental gap costs.
The invariant-form comparison and the left-endpoint index presentation
of the manuscript remain separate. No gap minimum is supplied by the caller. -/
noncomputable section
open scoped BigOperators
namespace LocalDensityMass.BasedLattice
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- The lattice-index exponent N is the sum of weighted block and gap contributions.
The gap exponents come from the fundamental ideals. The gap costs use the natural
positive part before coercion, and the weighted block terms are computed in ℤ. -/
theorem physicalLatticeExponent_weighted_gap_minimum :
    ∃ f : (ℕ × ℕ) → ℕ,
      (∀ g ∈ L.jordanGaps D,
        L.fundamentalGapValue D g.1 g.2 = ((f g : ℤ) : WithTop ℤ)) ∧
      L.physicalLatticeExponent D =
        (∑ s ∈ L.jordanScales D,
          ((s : ℤ) * ((L.jordanRank D s * (L.jordanRank D s + 1) / 2 : ℕ) : ℤ) +
          (D.ramificationIndex : ℤ) + ((L.jordanRank D s : ℤ) - 1) *
            ((((L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible s +
              L.canonicalWeightExponent D.uniformizer D.uniformizer_irreducible s) / 2 : ℕ) : ℤ) -
              (s : ℤ)))) +
        (∑ s ∈ L.jordanScales D, ∑ k ∈ L.jordanScales D,
          if s < k then (s : ℤ) * (L.jordanRank D s : ℤ) * (L.jordanRank D k : ℤ) else 0) -
        ∑ g ∈ L.jordanGaps D, ((D.ramificationIndex - f g / 2 : ℕ) : ℤ) := by
  classical
  obtain ⟨f, hf, _⟩ := L.normCongruenceIndex_level_gap_sum D
  refine ⟨f, hf, ?_⟩
  rw [L.physicalLatticeExponent_weighted_gap_deficit D]
  congr 1
  apply Finset.sum_congr rfl
  intro g hg
  obtain ⟨k, hk, hvar⟩ := L.normCongruenceIndex_gap_positive_variation D
    ((L.mem_jordanGaps D g.1 g.2).mp hg)
  have hfk : f g = k := by
    exact_mod_cast (WithTop.coe_inj.mp ((hf g hg).symm.trans hk))
  rw [← hfk] at hvar
  have hcast := congrArg (fun x : ℕ => (x : ℤ)) hvar
  rw [Nat.cast_add, Nat.cast_sum] at hcast
  omega

end LocalDensityMass.BasedLattice
