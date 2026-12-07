import LocalDensityMass.LocalDensity.Dyadic.PhysicalNLevelFormula
import LocalDensityMass.Foundations.LatticeTheory.TailBinomial
import LocalDensityMass.Invariants.NormIndexTailTelescoping
import LocalDensityMass.Foundations.LatticeTheory.NormStepBinomial

/-! Finite-sum expansion of the lattice-index level formula.
The gap positive-increment sum and invariant measure remain separate. -/
noncomputable section
open scoped BigOperators
namespace LocalDensityMass.BasedLattice
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- Jordan-tail expansion before the gap-minimum summation.
All finite-sum bounds and nonnegative norm-step dimensions are supplied internally. -/
theorem physicalLatticeExponent_tail_expansion :
    L.physicalLatticeExponent D =
      (n:ℤ)*(D.ramificationIndex:ℤ)+
      (∑ s∈L.jordanScales D,(L.jordanRank D s:ℤ)*(s:ℤ))-
      ((n-1:ℕ):ℤ)*((L.normCongruenceIndex D 0).toNat:ℤ)+
      (((∑ s∈L.jordanScales D,(s:ℤ)*((L.jordanRank D s).choose 2:ℤ))+
        ∑ s∈L.jordanScales D,∑ k∈L.jordanScales D,
          if s<k then (s:ℤ)*(L.jordanRank D s:ℤ)*(L.jordanRank D k:ℤ) else 0)+
        (∑ s∈L.jordanScales D,(L.jordanRank D s:ℤ)*
          (((L.normCongruenceIndex D 0).toNat:ℤ)-((L.normCongruenceIndex D s).toNat:ℤ)))+
        ∑ i∈Finset.range (L.jordanScaleBound D.uniformizer D.uniformizer_irreducible),
          (((L.normCongruenceIndex D (i+1)).toNat-
            (L.normCongruenceIndex D i).toNat:ℕ):ℤ)) := by
  classical
  rw [L.physicalLatticeExponent_level_formula D]
  have hsum :
      (∑ i∈Finset.range (L.jordanScaleBound D.uniformizer D.uniformizer_irreducible),
        (((∑ s∈L.jordanScales D,if i<s then L.jordanRank D s else 0)+
          (L.normCongruenceIndex D i).toNat-
          (L.normCongruenceIndex D (i+1)).toNat).choose 2:ℤ)) =
      (∑ i∈Finset.range (L.jordanScaleBound D.uniformizer D.uniformizer_irreducible),
        ((∑ s∈L.jordanScales D,if i<s then L.jordanRank D s else 0).choose 2:ℤ))+
      (∑ i∈Finset.range (L.jordanScaleBound D.uniformizer D.uniformizer_irreducible),
        (∑ s∈L.jordanScales D,if i<s then (L.jordanRank D s:ℤ) else 0)*
          (((L.normCongruenceIndex D i).toNat:ℤ)-
            ((L.normCongruenceIndex D (i+1)).toNat:ℤ)))+
      (∑ i∈Finset.range (L.jordanScaleBound D.uniformizer D.uniformizer_irreducible),
        (((L.normCongruenceIndex D (i+1)).toNat-
          (L.normCongruenceIndex D i).toNat:ℕ):ℤ)) := by
    calc
      _ = ∑ i∈Finset.range (L.jordanScaleBound D.uniformizer D.uniformizer_irreducible),
          (((∑ s∈L.jordanScales D,if i<s then L.jordanRank D s else 0).choose 2:ℤ)+
            (∑ s∈L.jordanScales D,if i<s then (L.jordanRank D s:ℤ) else 0)*
              (((L.normCongruenceIndex D i).toNat:ℤ)-
                ((L.normCongruenceIndex D (i+1)).toNat:ℤ))+
            (((L.normCongruenceIndex D (i+1)).toNat-
              (L.normCongruenceIndex D i).toNat:ℕ):ℤ)) := by
        apply Finset.sum_congr rfl
        intro i hi
        letI := L.normStepModule D i
        have h := L.normStep_dimension_binomial D i
        rw [L.normStep_dimension_eq D i] at h
        exact h
      _ = _ := by simp only [Finset.sum_add_distrib]
  rw [hsum,L.tail_binomial_sum D,L.normIndex_tail_telescope D]
end LocalDensityMass.BasedLattice
