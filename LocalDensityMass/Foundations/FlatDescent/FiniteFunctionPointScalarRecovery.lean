import LocalDensityMass.Foundations.Representations.SemilinearGroupSchemeActions

/-! Terminal field normalization cancels the coefficient twist on every
finite-function algebra point, over an arbitrary field. -/
noncomputable section
namespace LocalDensityMass.FiniteFunctionGroup
universe u
variable {E C : Type u} [Field E] [Fintype C] [DecidableEq C]

omit [Fintype C] in
/-- Images of the characteristic idempotents are fixed by every field automorphism. -/
theorem point_single_fixed (φ : (C → E) →ₐ[E] E) (τ : E ≃+* E) (c : C) :
    τ (φ (Pi.single c 1)) = φ (Pi.single c 1) := by
  have he : IsIdempotentElem (Pi.single c 1 : C → E) := by
    ext d
    simp only [Pi.mul_apply, Pi.single_apply]
    split_ifs <;> simp
  have hm : φ (Pi.single c 1) * (φ (Pi.single c 1) - 1) = 0 := by
    rw [mul_sub, mul_one, (he.map φ).eq, sub_self]
  rcases mul_eq_zero.mp hm with h | h
  · rw [h, map_zero]
  · rw [sub_eq_zero.mp h, map_one]

/-- All coefficients of every field-valued algebra point obey the twist law. -/
theorem point_coefficientTwist (φ : (C → E) →ₐ[E] E) (τ : E ≃+* E) (f : C → E) :
    φ (coefficientTwist τ f) = τ (φ f) := by
  have expand : ∀ b : C → E, b = ∑ c, algebraMap E (C → E) (b c) * Pi.single c 1 := by
    intro b
    ext c
    simp [Pi.single_apply]
  calc
    φ (coefficientTwist τ f) = ∑ c, φ (algebraMap E (C → E) (τ (f c)) * Pi.single c 1) := by
      conv_lhs => rw [expand (coefficientTwist τ f), map_sum]
      rfl
    _ = ∑ c, τ (φ (algebraMap E (C → E) (f c) * Pi.single c 1)) := by
      apply Finset.sum_congr rfl
      intro c hc
      rw [map_mul, map_mul, map_mul, φ.commutes, φ.commutes, point_single_fixed]
      rfl
    _ = τ (φ f) := by
      rw [← map_sum, ← map_sum, ← expand f]

/-- Whole inverse field normalization removes the twist; no point-label certificate. -/
theorem point_coefficientTwist_normalized (φ : (C → E) →ₐ[E] E) (τ : E ≃+* E) (f : C → E) :
    τ.symm (φ (coefficientTwist τ f)) = φ f := by
  rw [point_coefficientTwist, RingEquiv.symm_apply_apply]

end LocalDensityMass.FiniteFunctionGroup
