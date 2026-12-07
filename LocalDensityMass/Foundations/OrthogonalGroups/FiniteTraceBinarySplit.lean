import LocalDensityMass.Foundations.FiniteGroups.FiniteTraceSplit
import LocalDensityMass.Foundations.FiniteGroups.FiniteTraceZeroCount
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! The binary reverse trace criterion on the quadratic space.
A positive Gauss sum produces a singular line. No binary classification is assumed. -/
noncomputable section
open scoped BigOperators

namespace LocalDensityMass.FiniteTrace

universe u
variable {k V : Type u} [Field k] [Fintype k] [CharP k 2]
variable [AddCommGroup V] [Module k V] [FiniteDimensional k V]

/-- In dimension two, literal splitness is equivalent to the canonical Gauss sum q.
The sum condition is the inverse implication's antecedent. -/
theorem isSplit_iff_sum_quadratic_finrank_two (Q : QuadraticForm k V)
    (hB : Q.polarBilin.Nondegenerate) (hdim : Module.finrank k V = 2) :
    letI : Fintype V := Module.fintypeOfFintype (Module.finBasis k V)
    ClassicalCriteria.FiniteQuadraticOrders.IsSplit Q ↔
      (∑ v : V, character k (Q v)) = (Nat.card k : ℂ) := by
  classical
  letI : Fintype V := Module.fintypeOfFintype (Module.finBasis k V)
  have hdim' : Module.finrank k V = 2 * 1 := by simpa using hdim
  constructor
  · intro hs
    simpa only [one_mul, pow_one] using
      sum_quadratic_of_isSplit Q hB 1 hdim' hs (1 : k) one_ne_zero
  · intro hs
    obtain ⟨b, C, hC, hee, hff, hef, hQ, hS, hc⟩ :=
      card_quadratic_zero Q hB 1 hdim'
    have hq2 : 2 ≤ Nat.card k := by
      have h := Finite.one_lt_card (α := k)
      omega
    have hq : (Nat.card k : ℂ) ≠ 0 := by
      exact_mod_cast (by omega : Nat.card k ≠ 0)
    have ht := hS (1 : k)
    simp only [one_mul, if_neg one_ne_zero, pow_one] at ht
    rw [hs] at ht
    have hphase : character k (∑ i, Q (b (Sum.inr i)) * Q (b (Sum.inl i))) = 1 := by
      apply mul_left_cancel₀ hq
      simpa only [mul_one] using ht.symm
    rw [hphase] at hc
    simp only [mul_one, pow_one] at hc
    have hzC : (Nat.card {v : V // Q v = 0} : ℂ) = 2 * (Nat.card k : ℂ) - 1 := by
      apply mul_left_cancel₀ hq
      calc
        (Nat.card k : ℂ) * (Nat.card {v : V // Q v = 0} : ℂ) =
            (Nat.card k : ℂ) ^ (2 * 1) + ((Nat.card k : ℂ) - 1) * (Nat.card k : ℂ) := hc
        _ = (Nat.card k : ℂ) * (2 * (Nat.card k : ℂ) - 1) := by ring
    have hz : (Nat.card {v : V // Q v = 0} : ℤ) = 2 * (Nat.card k : ℤ) - 1 := by
      exact_mod_cast hzC
    have hqZ : 2 ≤ (Nat.card k : ℤ) := by exact_mod_cast hq2
    have hzZ : 1 < (Nat.card {v : V // Q v = 0} : ℤ) := by omega
    have hcard : 1 < Nat.card {v : V // Q v = 0} := by exact_mod_cast hzZ
    letI : Nontrivial {v : V // Q v = 0} := Finite.one_lt_card_iff_nontrivial.mp hcard
    obtain ⟨v, hv⟩ := exists_ne (⟨0, Q.map_zero⟩ : {v : V // Q v = 0})
    have hv0 : v.val ≠ 0 := fun h => hv (Subtype.ext h)
    refine ⟨Submodule.span k ({v.val} : Set V), ?_, ?_⟩
    · rw [finrank_span_singleton hv0, hdim]
    · intro w
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp w.property
      rw [← ha, Q.map_smul, v.property, smul_zero]

end LocalDensityMass.FiniteTrace
