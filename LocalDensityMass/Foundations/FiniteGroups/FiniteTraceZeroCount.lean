import LocalDensityMass.Foundations.OrthogonalGroups.FiniteTraceQuadratic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card

/-! Zero-vector counts from the canonical trace character.
The undivided complex balance retains rank zero and both quadratic diagonals. -/
noncomputable section
open scoped BigOperators
open Module

namespace LocalDensityMass.FiniteTrace

universe u
variable {k V : Type u} [Field k] [Fintype k] [CharP k 2]
variable [AddCommGroup V] [Module k V] [FiniteDimensional k V]
local instance {I : Type*} : DecidableEq I := Classical.decEq I

private theorem sum_quadratic_scalars [Fintype V] (Q : QuadraticForm k V) :
    (∑ t : k, ∑ v : V, character k (t * Q v)) =
      (Nat.card k : ℂ) * (Nat.card {v : V // Q v = 0} : ℂ) := by
  classical
  calc
    (∑ t : k, ∑ v : V, character k (t * Q v)) =
        ∑ v : V, ∑ t : k, character k (Q v * t) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro v hv
      apply Finset.sum_congr rfl
      intro t ht
      rw [mul_comm]
    _ = ∑ v : V, if Q v = 0 then (Nat.card k : ℂ) else 0 := by
      apply Finset.sum_congr rfl
      intro v hv
      exact sum_character_mul k (Q v)
    _ = (Nat.card k : ℂ) * ∑ v : V, if Q v = 0 then (1 : ℂ) else 0 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v hv
      by_cases h : Q v = 0 <;> simp [h]
    _ = (Nat.card k : ℂ) * (Nat.card {v : V // Q v = 0} : ℂ) := by
      simp only [Finset.sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]

private theorem sum_scalar_ite (A B : ℂ) :
    (∑ t : k, if t = 0 then A else B) = A + ((Nat.card k : ℂ) - 1) * B := by
  classical
  calc
    (∑ t : k, if t = 0 then A else B) =
        ∑ t : k, (B + if t = 0 then A - B else 0) := by
      apply Finset.sum_congr rfl
      intro t ht
      by_cases h : t = 0
      · simp only [h, ite_true]
        ring
      · simp only [h, ite_false, add_zero]
    _ = (Nat.card k : ℂ) * B + (A - B) := by
      simp [Finset.sum_add_distrib, Nat.card_eq_fintype_card, nsmul_eq_mul]
    _ = A + ((Nat.card k : ℂ) - 1) * B := by ring

/-- The literal zero-vector subtype satisfies the undivided trace-Arf count,
with the entire internally constructed coordinate package and all-scalar sums. -/
theorem card_quadratic_zero (Q : QuadraticForm k V)
    (hB : Q.polarBilin.Nondegenerate) (r : ℕ)
    (hdim : Module.finrank k V = 2 * r) :
    letI : Fintype V := Module.fintypeOfFintype (Module.finBasis k V)
    ∃ (b : Basis (Fin r ⊕ Fin r) k V)
      (C : ((Fin r → k) × (Fin r → k)) ≃ₗ[k] V),
      (∀ x y, C (x, y) = (∑ i, x i • b (Sum.inr i)) + ∑ i, y i • b (Sum.inl i)) ∧
      (∀ i j, Q.polarBilin (b (Sum.inr i)) (b (Sum.inr j)) = 0) ∧
      (∀ i j, Q.polarBilin (b (Sum.inl i)) (b (Sum.inl j)) = 0) ∧
      (∀ i j, Q.polarBilin (b (Sum.inr i)) (b (Sum.inl j)) = if i = j then 1 else 0) ∧
      (∀ x y, Q (C (x, y)) = ∑ i,
        (Q (b (Sum.inr i)) * (x i)^2 + x i * y i + Q (b (Sum.inl i)) * (y i)^2)) ∧
      (∀ t : k, ∑ v : V, character k (t * Q v) =
        if t = 0 then (Nat.card k : ℂ) ^ (2 * r) else
          (Nat.card k : ℂ) ^ r * character k (∑ i, Q (b (Sum.inr i)) * Q (b (Sum.inl i)))) ∧
      (Nat.card k : ℂ) * (Nat.card {v : V // Q v = 0} : ℂ) =
        (Nat.card k : ℂ) ^ (2 * r) + ((Nat.card k : ℂ) - 1) * (Nat.card k : ℂ) ^ r *
          character k (∑ i, Q (b (Sum.inr i)) * Q (b (Sum.inl i))) := by
  classical
  letI : Fintype V := Module.fintypeOfFintype (Module.finBasis k V)
  obtain ⟨b, C, hC, hee, hff, hef, hQ, hS⟩ := sum_quadratic Q hB r hdim
  refine ⟨b, C, hC, hee, hff, hef, hQ, hS, ?_⟩
  calc
    (Nat.card k : ℂ) * (Nat.card {v : V // Q v = 0} : ℂ) =
        ∑ t : k, ∑ v : V, character k (t * Q v) := (sum_quadratic_scalars Q).symm
    _ = ∑ t : k, if t = 0 then (Nat.card k : ℂ) ^ (2 * r) else
        (Nat.card k : ℂ) ^ r * character k (∑ i, Q (b (Sum.inr i)) * Q (b (Sum.inl i))) := by
      apply Finset.sum_congr rfl
      intro t ht
      exact hS t
    _ = (Nat.card k : ℂ) ^ (2 * r) + ((Nat.card k : ℂ) - 1) * (Nat.card k : ℂ) ^ r *
        character k (∑ i, Q (b (Sum.inr i)) * Q (b (Sum.inl i))) := by
      simpa only [mul_assoc] using sum_scalar_ite (k := k) ((Nat.card k : ℂ) ^ (2 * r))
        ((Nat.card k : ℂ) ^ r * character k (∑ i, Q (b (Sum.inr i)) * Q (b (Sum.inl i))))

end LocalDensityMass.FiniteTrace
