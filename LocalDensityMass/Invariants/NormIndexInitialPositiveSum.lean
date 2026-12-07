import LocalDensityMass.Lattice.JordanRankTotal
import LocalDensityMass.Invariants.NormIndexAtScale
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! The positive-increment sum before the first occurring Jordan scale.
The gap minima and the whole weighted exponent remain separate. -/
noncomputable section
open scoped BigOperators
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)

private theorem originalJordanScales_nonempty : (L.jordanScales D).Nonempty := by
  classical
  by_contra h
  have hz := Finset.not_nonempty_iff_eq_empty.mp h
  have hr := L.jordanRanks_sum D
  rw [hz,Finset.sum_empty] at hr
  exact (Nat.ne_of_gt L.rank_pos) hr.symm

/-- The same source first occurring scale,computed from the finite support. -/
def firstJordanScale : ℕ := (L.jordanScales D).min' (L.originalJordanScales_nonempty D)

/-- Initial lambda0 plus all positive increments before the first
scale is the index at that scale. The first-scale bound is internal. -/
theorem normIndex_initial_positive_sum :
    ((L.normCongruenceIndex D 0).toNat:ℤ)+
      (∑ i∈Finset.range (L.firstJordanScale D),
        (((L.normCongruenceIndex D (i+1)).toNat-
          (L.normCongruenceIndex D i).toNat:ℕ):ℤ)) =
    ((L.normCongruenceIndex D (L.firstJordanScale D)).toNat:ℤ) := by
  classical
  let t := L.firstJordanScale D
  let a : ℕ → ℤ := fun i => (L.normCongruenceIndex D i).toNat
  have hfirst (s : ℕ) (hs : s∈L.jordanScales D) : t≤s :=
    Finset.min'_le (L.jordanScales D) s hs
  have hmono (i : ℕ) (hi : i∈Finset.range t) :
      (L.normCongruenceIndex D i).toNat ≤ (L.normCongruenceIndex D (i+1)).toNat := by
    apply L.normCongruenceIndex_initial_mono D (by omega : i ≤ i+1)
    intro s hs
    have hi' : i<t := Finset.mem_range.mp hi
    exact le_trans (by omega : i+1≤t) (hfirst s hs)
  have hsum : (∑ i∈Finset.range t,
      (((L.normCongruenceIndex D (i+1)).toNat-
        (L.normCongruenceIndex D i).toNat:ℕ):ℤ)) =
      ∑ i∈Finset.range t,(a (i+1)-a i) := by
    apply Finset.sum_congr rfl
    intro i hi
    exact Nat.cast_sub (hmono i hi)
  change a 0+(∑ i∈Finset.range t,
    (((L.normCongruenceIndex D (i+1)).toNat-
      (L.normCongruenceIndex D i).toNat:ℕ):ℤ))=a t
  rw [hsum,Finset.sum_range_sub]
  omega
end LocalDensityMass.BasedLattice
