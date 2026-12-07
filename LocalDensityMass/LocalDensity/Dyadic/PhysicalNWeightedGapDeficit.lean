import LocalDensityMass.LocalDensity.Dyadic.PhysicalNGapExpression

/-! The weighted block contribution with the exact remaining
gap deficit. No equality between the deficit and a fundamental minimum is claimed. -/
noncomputable section
open scoped BigOperators
namespace LocalDensityMass.BasedLattice
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- The same physical lattice-index N with the exact weighted
block terms. The unproved minimum substitution is isolated as a signed
gap deficit, not assumed as a caller certificate. -/
theorem physicalLatticeExponent_weighted_gap_deficit :
    L.physicalLatticeExponent D =
      (∑ s ∈ L.jordanScales D,
        ((s:ℤ)*((L.jordanRank D s*(L.jordanRank D s+1)/2:ℕ):ℤ)+
        (D.ramificationIndex:ℤ)+((L.jordanRank D s:ℤ)-1)*
          ((((L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible s+
            L.canonicalWeightExponent D.uniformizer D.uniformizer_irreducible s)/2:ℕ):ℤ)-
            (s:ℤ))))+
      (∑ s ∈ L.jordanScales D,∑ k ∈ L.jordanScales D,
        if s < k then (s:ℤ)*(L.jordanRank D s:ℤ)*(L.jordanRank D k:ℤ) else 0)-
      ∑ g ∈ L.jordanGaps D,
        (((L.normCongruenceIndex D g.2).toNat:ℤ)-
          ∑ i ∈ Finset.Ico g.1 g.2,
            (((L.normCongruenceIndex D (i+1)).toNat-
              (L.normCongruenceIndex D i).toNat:ℕ):ℤ)) := by
  classical
  let S := L.jordanScales D
  let r : ℕ → ℕ := L.jordanRank D
  let a : ℕ → ℤ := fun i => (L.normCongruenceIndex D i).toNat
  let f : ℕ → ℤ := fun s =>
    ((L.canonicalNormExponent D.uniformizer D.uniformizer_irreducible s+
      L.canonicalWeightExponent D.uniformizer D.uniformizer_irreducible s)/2:ℕ)
  let p : ℕ → ℤ := fun i =>
    ((L.normCongruenceIndex D (i+1)).toNat-(L.normCongruenceIndex D i).toNat:ℕ)
  let B : ℤ := ∑ s ∈ S,(s:ℤ)*((r s).choose 2:ℤ)
  let C : ℤ := ∑ s ∈ S,∑ k ∈ S,if s < k then (s:ℤ)*(r s:ℤ)*(r k:ℤ) else 0
  let W : ℤ := ∑ s ∈ S,(r s:ℤ)*f s
  let R : ℤ := ∑ s ∈ S,a s
  let E : ℤ := ∑ g ∈ L.jordanGaps D,a g.2
  let P : ℤ := ∑ g ∈ L.jordanGaps D,∑ i ∈ Finset.Ico g.1 g.2,p i
  let K : ℤ := ∑ g ∈ L.jordanGaps D,(a g.2-∑ i ∈ Finset.Ico g.1 g.2,p i)
  let T : ℤ := ∑ s ∈ S,((s:ℤ)*((r s*(r s+1)/2:ℕ):ℤ)+
    (D.ramificationIndex:ℤ)+((r s:ℤ)-1)*(f s-(s:ℤ)))
  have ha (s : ℕ) (hs : s ∈ S) : a s=(D.ramificationIndex:ℤ)+(s:ℤ)-f s := by
    let J := L.finiteModularAssembly D.uniformizer D.uniformizer_irreducible
    change s ∈ L.jordanScales D at hs
    rw [L.jordanScales_eq D J] at hs
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hs
    exact L.normCongruenceIndex_at_scale_int D j
  have htri (s : ℕ) : r s*(r s+1)/2 = r s+(r s).choose 2 := by
    calc
      _ = (r s+1)*r s/2 := by rw [Nat.mul_comm (r s) (r s+1)]
      _ = (r s+1).choose 2 := by rw [Nat.choose_two_right,Nat.add_sub_cancel]
      _ = _ := by simpa only [Nat.choose_one_right] using Nat.choose_succ_succ' (r s) 1
  have hc (s : ℕ) : ((r s*(r s+1)/2:ℕ):ℤ)=(r s:ℤ)+((r s).choose 2:ℤ) := by
    rw [htri,Nat.cast_add]
  have hlocal : B+W+R=T := by
    dsimp only [B,W,R,T]
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s hs
    rw [ha s hs,hc s]
    ring
  have he : a (L.firstJordanScale D)+E=R :=
    L.normIndex_gap_right_endpoints D
  have hk : K=E-P := by
    dsimp only [K,E,P]
    rw [Finset.sum_sub_distrib]
  have hn := L.physicalLatticeExponent_gap_expression D
  change L.physicalLatticeExponent D=B+C+W+a (L.firstJordanScale D)+P at hn
  change L.physicalLatticeExponent D=T+C-K
  rw [← hlocal,hk]
  omega
end LocalDensityMass.BasedLattice
