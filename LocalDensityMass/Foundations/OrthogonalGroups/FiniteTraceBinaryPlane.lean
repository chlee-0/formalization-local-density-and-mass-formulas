import LocalDensityMass.Foundations.Representations.FiniteTraceCharacter

/-! The unnormalized binary-plane sum at the fixed absolute-trace character. -/
noncomputable section
open scoped BigOperators
universe u
namespace LocalDensityMass.FiniteTrace
variable (k : Type u) [Field k] [Fintype k] [CharP k 2]

/-- Every nonzero scalar gives the same literal phase, including zero a or b. -/
theorem sum_binary_of_ne_zero (a b t : k) (ht : t ≠ 0) :
    ∑ x : k, ∑ y : k, character k (t * (a * x ^ 2 + x * y + b * y ^ 2)) =
      (Nat.card k : ℂ) * character k (a * b) := by
  classical
  obtain ⟨c, hc⟩ := FiniteField.isSquare_of_char_two (ringChar.eq k 2) (t * a)
  have hsq : c ^ 2 = t * a := by simpa only [pow_two] using hc.symm
  have hlinear (x : k) : character k (t * a * x ^ 2) = character k (c * x) := by
    have he : t * a * x ^ 2 = (c * x) ^ 2 := by rw [← hsq]; ring
    rw [he, character_square]
  have hexpand (x y : k) :
      character k (t * (a * x ^ 2 + x * y + b * y ^ 2)) =
        character k (t * b * y ^ 2) * character k ((c + t * y) * x) := by
    have he : t * (a * x ^ 2 + x * y + b * y ^ 2) =
        t * a * x ^ 2 + (t * y) * x + t * b * y ^ 2 := by ring
    rw [he, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, hlinear,
      add_mul, AddChar.map_add_eq_mul]
    ring
  have hzero (y : k) : c + t * y = 0 ↔ y = c / t := by
    rw [CharTwo.add_eq_zero, eq_div_iff ht]
    constructor <;> intro h <;> simpa only [mul_comm] using h.symm
  have hphase : t * b * (c / t) ^ 2 = a * b := by
    apply (mul_right_cancel₀ ht)
    calc
      (t * b * (c / t) ^ 2) * t = b * c ^ 2 := by field_simp [ht]
      _ = (a * b) * t := by rw [hsq]; ring
  rw [Finset.sum_comm]
  calc
    (∑ y : k, ∑ x : k, character k (t * (a * x ^ 2 + x * y + b * y ^ 2))) =
        ∑ y : k, character k (t * b * y ^ 2) *
          (if c + t * y = 0 then (Nat.card k : ℂ) else 0) := by
      apply Finset.sum_congr rfl
      intro y hy
      simp_rw [hexpand]
      rw [← Finset.mul_sum, sum_character_mul]
    _ = ∑ y : k, if y = c / t then
        character k (t * b * y ^ 2) * (Nat.card k : ℂ) else 0 := by
      apply Finset.sum_congr rfl
      intro y hy
      simp only [hzero, mul_ite, mul_zero]
    _ = character k (t * b * (c / t) ^ 2) * (Nat.card k : ℂ) := by simp
    _ = (Nat.card k : ℂ) * character k (a * b) := by rw [hphase, mul_comm]

local instance : DecidableEq k := Classical.decEq k

/-- The zero-scalar boundary is q squared; no nonzero hypothesis is hidden. -/
theorem sum_binary (a b t : k) :
    ∑ x : k, ∑ y : k, character k (t * (a * x ^ 2 + x * y + b * y ^ 2)) =
      if t = 0 then (Nat.card k : ℂ) ^ 2 else
        (Nat.card k : ℂ) * character k (a * b) := by
  classical
  by_cases ht : t = 0
  · subst t
    simp [AddChar.map_zero_eq_one, Nat.card_eq_fintype_card, pow_two]
  · simpa only [if_neg ht] using sum_binary_of_ne_zero k a b t ht

end LocalDensityMass.FiniteTrace
