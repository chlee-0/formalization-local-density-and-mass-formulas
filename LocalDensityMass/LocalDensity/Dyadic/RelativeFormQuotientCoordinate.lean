import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.Span

noncomputable section

namespace LocalDensityMass.Manuscript.Section08

variable {O : Type*} [CommRing O] [IsDomain O]

/-- Equality of translated and scaled coordinates modulo a deeper
principal ideal is precisely divisibility of the parameter. -/
theorem choFinal_quotient_coordinate_iff (q : O) (hq : q ≠ 0)
    (r a : ℕ) (x z : O) :
    Ideal.Quotient.mk (Ideal.span {q ^ (r + a)}) (x + q ^ r * z) =
      Ideal.Quotient.mk (Ideal.span {q ^ (r + a)}) x ↔ q ^ a ∣ z := by
  rw [← sub_eq_zero, ← map_sub, add_sub_cancel_left, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_span_singleton, pow_add]
  constructor
  · rintro ⟨b, hb⟩
    exact ⟨b, mul_left_cancel₀ (pow_ne_zero _ hq)
      (by simpa only [mul_assoc] using hb)⟩
  · rintro ⟨b, hb⟩
    exact ⟨b, by rw [hb, mul_assoc]⟩


/-- The same coordinate calculation with the chart's depth convention. -/
theorem choFinal_quotient_coordinate_of_eq (q : O) (hq : q ≠ 0)
    (k a : ℕ) (x y z : O) (hy : y = x + q ^ (k + 1) * z) :
    Ideal.Quotient.mk (Ideal.span {q ^ (k + a + 1)}) y =
      Ideal.Quotient.mk (Ideal.span {q ^ (k + a + 1)}) x ↔ q ^ a ∣ z := by
  subst y
  rw [show k + a + 1 = (k + 1) + a by omega]
  exact choFinal_quotient_coordinate_iff q hq (k + 1) a x z

end LocalDensityMass.Manuscript.Section08
