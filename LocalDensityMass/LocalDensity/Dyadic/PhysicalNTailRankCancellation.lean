import LocalDensityMass.LocalDensity.Dyadic.PhysicalNTailExpansion
import LocalDensityMass.Lattice.JordanRankTotal
import LocalDensityMass.Invariants.NormIndexAtScale

/-! Rank and norm-index cancellation after the finite tail sums.
The gap-minimum summation and closed weighted N formula remain separate. -/
noncomputable section
open scoped BigOperators
namespace LocalDensityMass.BasedLattice
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- The physical N expression after rank-sum and at-scale lambda
substitution. The initial lambda0 and every positive increment are retained. -/
theorem physicalLatticeExponent_tail_rank_cancellation :
    L.physicalLatticeExponent D =
      ((∑ s∈L.jordanScales D,(s:ℤ)*((L.jordanRank D s).choose 2:ℤ))+
        ∑ s∈L.jordanScales D,∑ k∈L.jordanScales D,
          if s<k then (s:ℤ)*(L.jordanRank D s:ℤ)*(L.jordanRank D k:ℤ) else 0)+
      (∑ s∈L.jordanScales D,(L.jordanRank D s:ℤ)*
        (((L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible s+
          L.canonicalWeightExponent D.uniformizer D.uniformizer_irreducible s)/2:ℕ):ℤ))+
      ((L.normCongruenceIndex D 0).toNat:ℤ)+
      ∑ i∈Finset.range (L.jordanScaleBound D.uniformizer D.uniformizer_irreducible),
        (((L.normCongruenceIndex D (i+1)).toNat-
          (L.normCongruenceIndex D i).toNat:ℕ):ℤ) := by
  classical
  let S := L.jordanScales D
  let r : ℕ → ℤ := fun s => L.jordanRank D s
  let a : ℕ → ℤ := fun s => (L.normCongruenceIndex D s).toNat
  let f : ℕ → ℤ := fun s =>
    ((L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible s+
      L.canonicalWeightExponent D.uniformizer D.uniformizer_irreducible s)/2:ℕ)
  have hrNat := L.jordanRanks_sum D
  have hr : (∑ s∈S,r s)=(n:ℤ) := by
    simpa only [S,r,Nat.cast_sum] using
      congrArg (fun z : ℕ => (z : ℤ)) hrNat
  have ha (s : ℕ) (hs : s∈S) : a s=(D.ramificationIndex:ℤ)+(s:ℤ)-f s := by
    let J := L.finiteModularAssembly D.uniformizer D.uniformizer_irreducible
    change s∈L.jordanScales D at hs
    rw [L.jordanScales_eq D J] at hs
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hs
    exact L.normCongruenceIndex_at_scale_int D j
  have ht : (∑ s∈S,r s*(a 0-a s)) =
      (n:ℤ)*a 0-(n:ℤ)*(D.ramificationIndex:ℤ)-
        (∑ s∈S,r s*(s:ℤ))+(∑ s∈S,r s*f s) := by
    calc
      _ = ∑ s∈S,(((r s*a 0-r s*(D.ramificationIndex:ℤ))-
          r s*(s:ℤ))+r s*f s) := by
        apply Finset.sum_congr rfl
        intro s hs
        rw [ha s hs]
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib]
        rw [← Finset.sum_mul,← Finset.sum_mul,hr]
  have hn : ((n-1:ℕ):ℤ)=(n:ℤ)-1 := by
    rw [Nat.cast_sub (show 1≤n from L.rank_pos),Nat.cast_one]
  rw [L.physicalLatticeExponent_tail_expansion D]
  change (n:ℤ)*(D.ramificationIndex:ℤ)+(∑ s∈S,r s*(s:ℤ))-
    ((n-1:ℕ):ℤ)*a 0+(_+(∑ s∈S,r s*(a 0-a s))+_) = _
  rw [ht,hn]
  dsimp only [S,r,a,f]
  ring
end LocalDensityMass.BasedLattice
