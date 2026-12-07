import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! The scalar character sum used in the recursion for odd diagonal norm counts. -/

open scoped BigOperators Classical

namespace LocalDensity.Odd

variable {F : Type*} [Field F] [Fintype F]

private def differenceOfSquaresEquiv (h₂ : (2 : F) ≠ 0) (t : F) :
    {p : F × F // p.2 ^ 2 = p.1 ^ 2 - t} ≃ {p : F × F // p.1 * p.2 = t} where
  toFun p := ⟨(p.val.1 - p.val.2, p.val.1 + p.val.2), by
    change (p.val.1 - p.val.2) * (p.val.1 + p.val.2) = t
    linear_combination -p.property⟩
  invFun p := ⟨((p.val.2 + p.val.1) / 2, (p.val.2 - p.val.1) / 2), by
    change ((p.val.2 - p.val.1) / 2) ^ 2 = ((p.val.2 + p.val.1) / 2) ^ 2 - t
    have h : ((p.val.2 + p.val.1) / 2) ^ 2 - ((p.val.2 - p.val.1) / 2) ^ 2 =
        p.val.1 * p.val.2 := by
      field_simp [h₂]
      ring
    linear_combination -h - p.property⟩
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · apply (div_eq_iff h₂).2
      ring
    · apply (div_eq_iff h₂).2
      ring
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · change (p.val.2 + p.val.1) / 2 - (p.val.2 - p.val.1) / 2 = p.val.1
      field_simp [h₂]
      ring
    · change (p.val.2 + p.val.1) / 2 + (p.val.2 - p.val.1) / 2 = p.val.2
      field_simp [h₂]
      ring

private def productFiberEquiv {t : F} (ht : t ≠ 0) :
    {p : F × F // p.1 * p.2 = t} ≃ {u : F // u ≠ 0} where
  toFun p := ⟨p.val.1, by
    intro hu
    exact ht (by simpa only [hu, zero_mul] using p.property.symm)⟩
  invFun u := ⟨(u.val, t / u.val), by
    change u.val * (t / u.val) = t
    rw [mul_comm, div_mul_cancel₀ _ u.property]⟩
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · have hu : p.val.1 ≠ 0 := by
        intro hu
        exact ht (by simpa only [hu, zero_mul] using p.property.symm)
      change t / p.val.1 = p.val.2
      exact (div_eq_iff hu).2 (p.property.symm.trans (mul_comm _ _))
  right_inv _ := rfl

/-- Summing the quadratic character over a translated square. -/
theorem sum_quadraticChar_sq_sub (hF : ringChar F ≠ 2) (t : F) :
    (∑ x : F, quadraticChar F (x ^ 2 - t)) =
      if t = 0 then (Fintype.card F : ℤ) - 1 else -1 := by
  classical
  by_cases ht : t = 0
  · subst t
    calc
      (∑ x : F, quadraticChar F (x ^ 2 - 0)) = ∑ x : F, (1 - if x = 0 then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro x _
        by_cases hx : x = 0
        · simp [hx]
        · simp [hx, quadraticChar_sq_one' hx]
      _ = _ := by simp [Finset.sum_sub_distrib]
  · let e := (Equiv.subtypeProdEquivSigmaSubtype (fun x y : F => y ^ 2 = x ^ 2 - t)).symm.trans
        ((differenceOfSquaresEquiv (Ring.two_ne_zero hF) t).trans (productFiberEquiv ht))
    have hcard := Fintype.card_congr e
    have hnonzero :
        Fintype.card {u : F // u ≠ 0} = Fintype.card F - 1 := by
      rw [Fintype.card_subtype_compl (fun u : F => u = 0), Fintype.card_subtype_eq]
    rw [Fintype.card_sigma, hnonzero] at hcard
    have hcard' := congrArg (fun n : ℕ => (n : ℤ)) hcard
    change ((∑ x : F, Fintype.card {y : F // y ^ 2 = x ^ 2 - t} : ℕ) : ℤ) =
      ((Fintype.card F - 1 : ℕ) : ℤ) at hcard'
    rw [Nat.cast_sum, Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr Fintype.card_ne_zero), Nat.cast_one]
      at hcard'
    have hs : (∑ x : F, (Fintype.card {y : F // y ^ 2 = x ^ 2 - t} : ℤ)) =
        ∑ x : F, (quadraticChar F (x ^ 2 - t) + 1) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [Fintype.card_subtype]
      simpa only [Set.toFinset_ofPred] using
        quadraticChar_card_sqrts hF (x ^ 2 - t)
    rw [hs, Finset.sum_add_distrib] at hcard'
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hcard'
    rw [ite_eq_right ht]
    omega

/-- The scalar character sum for adjoining the diagonal coefficient `a`. -/
theorem sum_quadraticChar_sub_mul_sq (hF : ringChar F ≠ 2) {a : F} (ha : a ≠ 0) (t : F) :
    (∑ x : F, quadraticChar F (t - a * x ^ 2)) =
      quadraticChar F (-a) * (if t = 0 then (Fintype.card F : ℤ) - 1 else -1) := by
  classical
  calc
    _ = ∑ x : F, quadraticChar F (-a) * quadraticChar F (x ^ 2 - t / a) := by
      apply Finset.sum_congr rfl
      intro x _
      have h : t - a * x ^ 2 = (-a) * (x ^ 2 - t / a) := by
        field_simp [ha]
        ring
      rw [h, map_mul]
    _ = _ := by
      rw [← Finset.mul_sum, sum_quadraticChar_sq_sub hF]
      simp [div_eq_zero_iff, ha]

end LocalDensity.Odd
