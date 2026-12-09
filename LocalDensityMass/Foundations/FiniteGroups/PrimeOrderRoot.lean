import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Henselian

/-! Genuine primitive prime-order roots from a geometric polynomial; no extra
roots-of-unity import or root-existence certificate is used. -/
noncomputable section
open scoped BigOperators
universe u
namespace LocalDensityMass.PrimeOrderRoot

/-- A prime invertible in an algebraically closed field has a genuine scalar
of EXACT multiplicative order. The geometric polynomial excludes the root 1. -/
theorem exists_order (K : Type u) [Field K] [IsAlgClosed K] (l : ℕ)
    (hl : l.Prime) (hc : (l : K) ≠ 0) : ∃ z : K, orderOf z = l := by
  classical
  let q : Polynomial K := ∑ i ∈ Finset.range l, Polynomial.X ^ i
  have hcoeff : q.coeff 1 = 1 := by
    simp [q,Polynomial.coeff_X_pow,hl.one_lt]
  have hd : q.degree ≠ 0 := by
    intro h
    have he := Polynomial.eq_C_of_degree_le_zero (le_of_eq h)
    have hh := congrArg (fun p : Polynomial K => p.coeff 1) he
    change q.coeff 1 = (Polynomial.C (q.coeff 0)).coeff 1 at hh
    rw [hcoeff,Polynomial.coeff_C] at hh
    norm_num at hh
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root q hd
  have hs : ∑ i ∈ Finset.range l, z ^ i = 0 := by
    simpa only [q,Polynomial.IsRoot.def,Polynomial.eval_finsetSum,Polynomial.eval_pow,Polynomial.eval_X] using hz
  have hp : z ^ l = 1 := by
    have hg := geom_sum_mul z l
    rw [hs,zero_mul] at hg
    exact (sub_eq_zero.mp hg.symm)
  have hn : z ≠ 1 := by
    intro h
    rw [h] at hs
    simp only [one_pow,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] at hs
    exact hc hs
  letI : Fact l.Prime := ⟨hl⟩
  exact ⟨z,orderOf_eq_prime hp hn⟩

/-- Characteristic two excludes only the prime 2 in the root construction. -/
theorem exists_odd_prime_order (K : Type u) [Field K] [IsAlgClosed K] [CharP K 2]
    (l : ℕ) (hl : l.Prime) (hne : l ≠ 2) : ∃ z : K, orderOf z = l := by
  apply exists_order K l hl
  intro h
  have hd : 2 ∣ l := (CharP.cast_eq_zero_iff K 2 l).mp h
  exact hne ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hl).mp hd).symm
end LocalDensityMass.PrimeOrderRoot
