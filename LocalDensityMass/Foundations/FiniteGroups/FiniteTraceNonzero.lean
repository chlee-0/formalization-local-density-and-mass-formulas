import LocalDensityMass.Foundations.FiniteGroups.FiniteTraceZeroCount
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Tactic.Linarith

/-! Nonzero singular vectors from the accepted undivided zero count.
Rank at least four is essential; anisotropic binary forms are not included. -/
noncomputable section
open scoped BigOperators

namespace LocalDensityMass.FiniteTrace

universe u
variable {k V : Type u} [Field k] [Fintype k] [CharP k 2]
variable [AddCommGroup V] [Module k V] [FiniteDimensional k V]

/-- In dimension at least four, the literal zero-vector subtype has more
than one element, without a caller enumeration, basis or split certificate. -/
theorem one_lt_card_quadratic_zero (Q : QuadraticForm k V)
    (hB : Q.polarBilin.Nondegenerate) (r : ℕ)
    (hdim : Module.finrank k V = 2 * r) (hr : 2 ≤ r) :
    1 < Nat.card {v : V // Q v = 0} := by
  classical
  letI : Fintype V := Module.fintypeOfFintype (Module.finBasis k V)
  obtain ⟨b, C, hC, hee, hff, hef, hQ, hS, hc⟩ := card_quadratic_zero Q hB r hdim
  let q : ℤ := Nat.card k
  let z : ℤ := Nat.card {v : V // Q v = 0}
  have hq : 2 ≤ q := by
    have h := Finite.one_lt_card (α := k)
    dsimp [q]
    exact_mod_cast (by omega : 2 ≤ Nat.card k)
  have hA : q ^ 2 ≤ q ^ r := pow_le_pow_right₀ (by omega) hr
  have hAq : 2 * q ≤ q ^ r := by nlinarith
  have hphase : character k (∑ i, Q (b (Sum.inr i)) * Q (b (Sum.inl i))) = 1 ∨
      character k (∑ i, Q (b (Sum.inr i)) * Q (b (Sum.inl i))) = -1 := by
    rw [character_apply]
    exact neg_one_pow_eq_or ℂ _
  have hbound : q ^ (2 * r) - (q - 1) * q ^ r ≤ q * z := by
    rcases hphase with h | h
    · rw [h] at hc
      have hi : q * z = q ^ (2 * r) + (q - 1) * q ^ r * (1 : ℤ) := by
        dsimp [q, z]
        exact_mod_cast hc
      have hp : 0 ≤ (q - 1) * q ^ r :=
        mul_nonneg (by omega) (pow_nonneg (by omega) _)
      nlinarith
    · rw [h] at hc
      have hi : q * z = q ^ (2 * r) + (q - 1) * q ^ r * (-1 : ℤ) := by
        dsimp [q, z]
        exact_mod_cast hc
      nlinarith
  rw [mul_comm 2 r, pow_mul] at hbound
  have hp : 0 ≤ q ^ r * (q ^ r - 2 * q) :=
    mul_nonneg (pow_nonneg (by omega) _) (by omega)
  have ht : 0 ≤ q * (q ^ r - q) := mul_nonneg (by omega) (by omega)
  have hz : 1 < z := by
    by_contra hn
    have hn' : z ≤ 1 := by omega
    have hqz : q * z ≤ q := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hn' (by omega : 0 ≤ q)
    nlinarith [sq_nonneg q]
  dsimp [z] at hz
  exact_mod_cast hz

/-- The same quadratic form has a nonzero singular vector. -/
theorem exists_nonzero_quadratic_zero (Q : QuadraticForm k V)
    (hB : Q.polarBilin.Nondegenerate) (r : ℕ)
    (hdim : Module.finrank k V = 2 * r) (hr : 2 ≤ r) :
    ∃ v : V, v ≠ 0 ∧ Q v = 0 := by
  classical
  letI : Fintype V := Module.fintypeOfFintype (Module.finBasis k V)
  letI : Nontrivial {v : V // Q v = 0} :=
    Finite.one_lt_card_iff_nontrivial.mp (one_lt_card_quadratic_zero Q hB r hdim hr)
  obtain ⟨v, hv⟩ := exists_ne (⟨0, Q.map_zero⟩ : {v : V // Q v = 0})
  refine ⟨v.val, ?_, v.property⟩
  intro h
  exact hv (Subtype.ext h)

end LocalDensityMass.FiniteTrace
