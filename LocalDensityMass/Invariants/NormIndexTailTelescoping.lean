import LocalDensityMass.Invariants.NormCongruenceIndex
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Finite-sum comparison for the volume exponent N. -/
noncomputable section
open scoped BigOperators
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- The signed weighted lambda telescope on the finite occurring set. -/
theorem normIndex_tail_telescope :
    (∑ i ∈ Finset.range (L.jordanScaleBound D.uniformizer D.uniformizer_irreducible),
      (∑ s ∈ L.jordanScales D, if i < s then (L.jordanRank D s : ℤ) else 0) *
        (((L.normCongruenceIndex D i).toNat : ℤ) -
          ((L.normCongruenceIndex D (i+1)).toNat : ℤ))) =
    ∑ s ∈ L.jordanScales D, (L.jordanRank D s : ℤ) *
      (((L.normCongruenceIndex D 0).toNat : ℤ) -
        ((L.normCongruenceIndex D s).toNat : ℤ)) := by
  classical
  let S := L.jordanScales D
  let t := L.jordanScaleBound D.uniformizer D.uniformizer_irreducible
  let a : ℕ → ℤ := fun i => ((L.normCongruenceIndex D i).toNat : ℤ)
  let r : ℕ → ℤ := fun s => L.jordanRank D s
  let J := L.finiteModularAssembly D.uniformizer D.uniformizer_irreducible
  have hfinite (i : ℕ) : L.normCongruenceIndex D i ≠ ⊤ := L.normCongruenceIndex_ne_top D i
  have hb (s : ℕ) (hs : s ∈ S) : s ≤ t := by
    change s ∈ L.jordanScales D at hs
    rw [L.jordanScales_eq D J] at hs
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hs
    have h := J.decomposition.scale_le_largest J.scale j
    have ht : L.modularScaleBound D.uniformizer D.uniformizer_irreducible ≤ t := by
      rw [← L.jordanScaleBound_eq_modularScaleBound]
    exact le_trans h ht
  have hcut (s : ℕ) (hs : s ∈ S) :
      (Finset.range t).filter (fun i => i < s) = Finset.range s := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_range]
    have h := hb s hs
    omega
  change (∑ i ∈ Finset.range t,(∑ s ∈ S,if i<s then r s else 0)*(a i-a (i+1))) =
    ∑ s ∈ S,r s*(a 0-a s)
  calc
    _ = ∑ s ∈ S,∑ i ∈ Finset.range t,if i<s then r s*(a i-a (i+1)) else 0 := by
      simp_rw [Finset.sum_mul,ite_mul,zero_mul]
      rw [Finset.sum_comm]
    _ = ∑ s ∈ S,r s*(∑ i ∈ Finset.range s,(a i-a (i+1))) := by
      apply Finset.sum_congr rfl
      intro s hs
      rw [← Finset.sum_filter,hcut s hs,Finset.mul_sum]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro s hs
      rw [Finset.sum_range_sub']
end LocalDensityMass.BasedLattice
