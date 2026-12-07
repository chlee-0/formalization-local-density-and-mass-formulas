import LocalDensityMass.Lattice.JordanRanks
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max

/-! Finite-binomial sum comparison. -/
noncomputable section
open scoped BigOperators
namespace LocalDensityMass

private theorem binomial_two_add (a b : ℕ) :
    (a+b).choose 2 = a.choose 2+b.choose 2+a*b := by
  simpa [Finset.Nat.antidiagonal_succ,Finset.Nat.antidiagonal_zero,
    Nat.choose_succ_succ,Nat.choose_one_right,add_comm,add_left_comm,add_assoc]
    using Nat.add_choose_eq a b 2

private theorem finite_tail_sum (S : Finset ℕ) (r : ℕ → ℕ) (t : ℕ)
    (hb : ∀ s∈S,s≤t) :
    (∑ i∈Finset.range t,∑ s∈S,if i<s then r s else 0) = ∑ s∈S,s*r s := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s hs
  have hcut : (Finset.range t).filter (fun i => i<s)=Finset.range s := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_range]
    have h := hb s hs
    omega
  rw [← Finset.sum_filter,hcut]
  simp

private theorem finite_tail_binomial (S : Finset ℕ) (r : ℕ → ℕ) (t : ℕ)
    (hb : ∀ s∈S,s≤t) :
    (∑ i∈Finset.range t,(∑ s∈S,if i<s then r s else 0).choose 2) =
      (∑ s∈S,s*(r s).choose 2)+
      ∑ s∈S,∑ k∈S,if s<k then s*r s*r k else 0 := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | @insert a S ha ih =>
    have hnot : a∉S := fun h => (lt_irrefl a) (ha a h)
    have hbS : ∀ s∈S,s≤t := fun s hs => hb s (Finset.mem_insert_of_mem hs)
    have hba : a≤t := hb a (Finset.mem_insert_self a S)
    have hzero (i : ℕ) (hai : a ≤ i) :
        (∑ s∈S,if i<s then r s else 0)=0 := by
      apply Finset.sum_eq_zero
      intro s hs
      exact if_neg (not_lt_of_ge (le_trans (ha s hs).le hai))
    have hpoint (i : ℕ) :
        (∑ s∈insert a S,if i<s then r s else 0).choose 2 =
          (∑ s∈S,if i<s then r s else 0).choose 2+
            (if i<a then (r a).choose 2 else 0)+
            (∑ s∈S,if i<s then r s else 0)*r a := by
      rw [Finset.sum_insert hnot]
      by_cases hi : i<a
      · simp only [if_pos hi]
        rw [binomial_two_add]
        ring
      · simp [hi,hzero i (le_of_not_gt hi)]
    have hconst : (∑ i∈Finset.range t,if i<a then (r a).choose 2 else 0)=
        a*(r a).choose 2 := by
      have hc : (Finset.range t).filter (fun i => i<a)=Finset.range a := by
        ext i
        simp only [Finset.mem_filter,Finset.mem_range]
        omega
      rw [← Finset.sum_filter,hc]
      simp
    have hpair :
        (∑ s∈insert a S,∑ k∈insert a S,if s<k then s*r s*r k else 0) =
          (∑ s∈S,∑ k∈S,if s<k then s*r s*r k else 0)+
            ∑ s∈S,s*r s*r a := by
      rw [Finset.sum_insert hnot]
      have hfirst : (∑ k∈insert a S,if a<k then a*r a*r k else 0)=0 := by
        rw [Finset.sum_insert hnot]
        simp only [lt_self_iff_false,if_false,zero_add]
        apply Finset.sum_eq_zero
        intro k hk
        exact if_neg (not_lt_of_ge (ha k hk).le)
      rw [hfirst,zero_add]
      have hrest : (∑ s∈S,∑ k∈insert a S,if s<k then s*r s*r k else 0)=
          ∑ s∈S,((s*r s*r a)+(∑ k∈S,if s<k then s*r s*r k else 0)) := by
        apply Finset.sum_congr rfl
        intro s hs
        rw [Finset.sum_insert hnot,if_pos (ha s hs)]
      rw [hrest,Finset.sum_add_distrib,add_comm]
    simp_rw [hpoint,Finset.sum_add_distrib]
    rw [← Finset.sum_mul,finite_tail_sum S r t hbS,ih hbS,hconst,
      Finset.sum_insert hnot,hpair,Finset.sum_mul]
    omega
end LocalDensityMass

namespace LocalDensityMass.BasedLattice
variable {A F κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- The finite binomial expansion in the N proof, on Jordan data. -/
theorem tail_binomial_sum :
    (∑ i∈Finset.range (L.jordanScaleBound D.uniformizer D.uniformizer_irreducible),
      ((∑ s∈L.jordanScales D,if i<s then L.jordanRank D s else 0).choose 2 : ℤ)) =
    (∑ s∈L.jordanScales D,(s:ℤ)*((L.jordanRank D s).choose 2:ℤ))+
    ∑ s∈L.jordanScales D,∑ k∈L.jordanScales D,
      if s<k then (s:ℤ)*(L.jordanRank D s:ℤ)*(L.jordanRank D k:ℤ) else 0 := by
  classical
  let J := L.finiteModularAssembly D.uniformizer D.uniformizer_irreducible
  have hb (s : ℕ) (hs : s∈L.jordanScales D) :
      s≤L.jordanScaleBound D.uniformizer D.uniformizer_irreducible := by
    rw [L.jordanScales_eq D J] at hs
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hs
    rw [L.jordanScaleBound_eq_modularScaleBound]
    exact J.decomposition.scale_le_largest J.scale j
  exact_mod_cast finite_tail_binomial (L.jordanScales D) (L.jordanRank D)
    (L.jordanScaleBound D.uniformizer D.uniformizer_irreducible) hb
end LocalDensityMass.BasedLattice
