import LocalDensityMass.Foundations.LocalFields.IdealValuation
import Mathlib.RingTheory.FractionalIdeal.Operations

/-! The source quadratic-defect ideal is the intersection of all square
errors in the fraction field. Its normalized quotient is integral; its DVR
exponent includes infinity. No converse from zero defect to squareness is used. -/

noncomputable section
open nonZeroDivisors
namespace LocalDensityMass
namespace QuadraticDefect
variable {A F : Type*} [CommRing A] [fieldF : Field F]
    [algAF : Algebra A F] [fracAF : IsFractionRing A F]

/-- The intersection of `(x-z²)A`, over every field element z. -/
def ideal (x : F) : FractionalIdeal A⁰ F :=
  ⟨⨅ z : F, (FractionalIdeal.spanSingleton A⁰ (x-z^2) : Submodule A F),
    FractionalIdeal.isFractional_of_le (J := FractionalIdeal.spanSingleton A⁰ x)
      (by
        have h := iInf_le (fun z : F =>
          (FractionalIdeal.spanSingleton A⁰ (x-z^2) : Submodule A F)) 0
        rw [zero_pow (by decide : 2 ≠ 0), sub_zero] at h
        exact h)⟩

@[simp] theorem mem_ideal (x w : F) :
    w ∈ ideal (A := A) x ↔ ∀ z : F, w ∈ FractionalIdeal.spanSingleton A⁰ (x-z^2) := by
  change w ∈ (⨅ z : F, (FractionalIdeal.spanSingleton A⁰ (x-z^2) : Submodule A F)) ↔ _
  simp only [Submodule.mem_iInf]
  rfl

theorem ideal_le_error (x z : F) :
    ideal (A := A) x ≤ FractionalIdeal.spanSingleton A⁰ (x-z^2) := by
  intro w hw
  exact (mem_ideal x w).mp hw z

theorem le_ideal_iff (J : FractionalIdeal A⁰ F) (x : F) :
    J ≤ ideal (A := A) x ↔ ∀ z : F, J ≤ FractionalIdeal.spanSingleton A⁰ (x-z^2) := by
  constructor
  · intro h z
    exact h.trans (ideal_le_error x z)
  · intro h w hw
    exact (mem_ideal x w).mpr (fun z => h z hw)

theorem ideal_le_principal (x : F) :
    ideal (A := A) x ≤ FractionalIdeal.spanSingleton A⁰ x := by
  simpa using ideal_le_error (A := A) x 0

@[simp] theorem ideal_square (y : F) : ideal (A := A) (y^2) = 0 := by
  apply le_antisymm
  · have h := ideal_le_error (A := A) (y^2) y
    rw [sub_self, FractionalIdeal.spanSingleton_zero] at h
    exact h
  · exact bot_le

/-- Square scaling is proved by changing the field approximation variable. -/
theorem ideal_square_mul (x y : F) (hy : y ≠ 0) :
    ideal (A := A) (x*y^2) = FractionalIdeal.spanSingleton A⁰ (y^2) * ideal x := by
  ext w
  rw [FractionalIdeal.mem_singleton_mul]
  constructor
  · intro hw
    refine ⟨w / y^2, ?_, ?_⟩
    · apply (mem_ideal x _).mpr
      intro z
      obtain ⟨r, hr⟩ := (FractionalIdeal.mem_spanSingleton A⁰).mp
        ((mem_ideal (x*y^2) w).mp hw (z*y))
      apply (FractionalIdeal.mem_spanSingleton A⁰).mpr
      refine ⟨r, ?_⟩
      simp only [Algebra.smul_def] at hr ⊢
      rw [← hr]
      field_simp

    · field_simp
  · rintro ⟨v, hv, rfl⟩
    apply (mem_ideal (x*y^2) _).mpr
    intro z
    obtain ⟨r, hr⟩ := (FractionalIdeal.mem_spanSingleton A⁰).mp
      ((mem_ideal x v).mp hv (z/y))
    apply (FractionalIdeal.mem_spanSingleton A⁰).mpr
    refine ⟨r, ?_⟩
    simp only [Algebra.smul_def] at hr ⊢
    rw [← hr]
    field_simp


/-- The fractional quotient x⁻¹ d(x); also zero at x=0. -/
def normalized (x : F) : FractionalIdeal A⁰ F :=
  FractionalIdeal.spanSingleton A⁰ x⁻¹ * ideal x

theorem normalized_le_one (x : F) : normalized (A := A) x ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx, normalized]
  · calc
      normalized x ≤ FractionalIdeal.spanSingleton A⁰ x⁻¹ *
          FractionalIdeal.spanSingleton A⁰ x := mul_le_mul_right (ideal_le_principal x) _
      _ = 1 := by rw [FractionalIdeal.spanSingleton_mul_spanSingleton, inv_mul_cancel₀ hx,
        FractionalIdeal.spanSingleton_one]

/-- The unique integral ideal representing the normalized defect. -/
def normalizedIdeal (x : F) : Ideal A :=
  Classical.choose ((FractionalIdeal.le_one_iff_exists_coeIdeal).mp (normalized_le_one x))

theorem normalizedIdeal_coe (x : F) :
    (normalizedIdeal (A := A) x : FractionalIdeal A⁰ F) = normalized x :=
  Classical.choose_spec ((FractionalIdeal.le_one_iff_exists_coeIdeal).mp (normalized_le_one x))

@[simp] theorem normalized_square (y : F) : normalized (A := A) (y^2) = 0 := by
  simp [normalized]

@[simp] theorem normalizedIdeal_square (y : F) : normalizedIdeal (A := A) (y^2) = ⊥ := by
  apply FractionalIdeal.coeIdeal_injective (K := F)
  simp [normalizedIdeal_coe]

theorem normalized_square_mul (x y : F) (hy : y ≠ 0) :
    normalized (A := A) (x*y^2) = normalized x := by
  rw [normalized, ideal_square_mul x y hy, ← mul_assoc,
    FractionalIdeal.spanSingleton_mul_spanSingleton]
  have h : (x*y^2)⁻¹*y^2 = x⁻¹ := by
    rw [mul_inv_rev, mul_right_comm, inv_mul_cancel₀ (pow_ne_zero 2 hy), one_mul]
  rw [h]
  rfl

theorem normalizedIdeal_square_mul (x y : F) (hy : y ≠ 0) :
    normalizedIdeal (A := A) (x*y^2) = normalizedIdeal x := by
  apply FractionalIdeal.coeIdeal_injective (K := F)
  change (normalizedIdeal (A := A) (x*y^2) : FractionalIdeal A⁰ F) =
    (normalizedIdeal (A := A) x : FractionalIdeal A⁰ F)
  rw [normalizedIdeal_coe, normalizedIdeal_coe, normalized_square_mul x y hy]

theorem ideal_recover (x : F) (hx : x ≠ 0) :
    ideal (A := A) x = FractionalIdeal.spanSingleton A⁰ x *
      (normalizedIdeal (A := A) x : FractionalIdeal A⁰ F) := by
  rw [normalizedIdeal_coe, normalized, ← mul_assoc,
    FractionalIdeal.spanSingleton_mul_spanSingleton, mul_inv_cancel₀ hx,
    FractionalIdeal.spanSingleton_one, one_mul]

/-- Membership in the normalized intersection retains every field approximation. -/
theorem mem_normalized_iff (x w : F) (hx : x ≠ 0) :
    w ∈ normalized (A := A) x ↔ x*w ∈ ideal (A := A) x := by
  rw [normalized, FractionalIdeal.mem_singleton_mul]
  constructor
  · rintro ⟨v, hv, rfl⟩
    simpa [← mul_assoc, hx] using hv
  · intro hw
    refine ⟨x*w, hw, ?_⟩
    simp [hx]

theorem normalizedIdeal_mem_iff (x : F) (a : A) (hx : x ≠ 0) :
    a ∈ normalizedIdeal (A := A) x ↔
      ∀ z : F, x*algebraMap A F a ∈ FractionalIdeal.spanSingleton A⁰ (x-z^2) := by
  have hmem : algebraMap A F a ∈ (normalizedIdeal (A := A) x : FractionalIdeal A⁰ F) ↔
      a ∈ normalizedIdeal (A := A) x := by
    rw [FractionalIdeal.mem_coeIdeal]
    exact FractionalIdeal.exists_mem_algebraMap_eq F (le_refl A⁰)
  rw [← hmem, normalizedIdeal_coe, mem_normalized_iff x _ hx, mem_ideal]

@[simp] theorem normalizedIdeal_eq_bot_iff (x : F) :
    normalizedIdeal (A := A) x = ⊥ ↔ ideal (A := A) x = 0 := by
  constructor
  · intro h
    by_cases hx : x = 0
    · simpa [hx] using ideal_square (A := A) (0 : F)
    · rw [ideal_recover x hx, h]
      simp
  · intro h
    apply FractionalIdeal.coeIdeal_injective (K := F)
    simp [normalizedIdeal_coe, normalized, h]

variable [IsDomain A] [IsDiscreteValuationRing A] (π : A) (hπ : Irreducible π)
/-- Extended normalized defect exponent; squares have exponent infinity. -/
def exponent (x : F) : ℕ∞ := DVR.idealExponent π hπ (normalizedIdeal (A := A) x)

@[simp] theorem exponent_square (y : F) : exponent (A := A) π hπ (y^2) = ⊤ := by
  simp [exponent]

theorem exponent_square_mul (x y : F) (hy : y ≠ 0) :
    exponent (A := A) π hπ (x*y^2) = exponent π hπ x := by
  rw [exponent, exponent, normalizedIdeal_square_mul x y hy]

theorem exponent_eq_top_iff (x : F) :
    exponent (A := A) π hπ x = ⊤ ↔ ideal (A := A) x = 0 := by
  rw [exponent, DVR.idealExponent_eq_top_iff, normalizedIdeal_eq_bot_iff]

/-- A finite defect exponent gives the defect ideal xπᵏA. -/
theorem exponent_finite_spec (x : F) (hx : x ≠ 0)
    (h : exponent (A := A) π hπ x ≠ ⊤) :
    ∃ k : ℕ, exponent (A := A) π hπ x = k ∧
      ideal (A := A) x = FractionalIdeal.spanSingleton A⁰
        (x * algebraMap A F (π^k)) := by
  have hI : normalizedIdeal (A := A) x ≠ ⊥ := by
    intro hI
    exact h ((DVR.idealExponent_eq_top_iff π hπ _).mpr hI)
  obtain ⟨k, hk, hpow⟩ := DVR.idealExponent_spec π hπ hI
  refine ⟨k, hk, ?_⟩
  rw [ideal_recover x hx, hpow, FractionalIdeal.coeIdeal_span_singleton,
    FractionalIdeal.spanSingleton_mul_spanSingleton]

end QuadraticDefect
end LocalDensityMass
