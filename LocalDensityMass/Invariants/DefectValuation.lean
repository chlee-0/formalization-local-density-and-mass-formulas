import LocalDensityMass.Invariants.DefectApproximation
import Mathlib.Data.ENat.Lattice

/-! The normalized defect exponent is the supremum of the integral
parts of relative square-error ideals. Negative relative valuations are
clipped at zero. The approximation z=0 already contributes zero. This module
does not identify these values with a signed fraction-field valuation. -/

noncomputable section
open nonZeroDivisors
namespace LocalDensityMass
namespace DVR
variable {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
variable (π : A) (hπ : Irreducible π)

/-- Intersections of integral ideals take suprema of their exponents. -/
theorem idealExponent_iInf {ι : Sort*} (I : ι → Ideal A) :
    idealExponent π hπ (⨅ j, I j) = ⨆ j, idealExponent π hπ (I j) := by
  apply le_antisymm
  · by_cases h : (⨆ j, idealExponent π hπ (I j)) = ⊤
    · simp [h]
    obtain ⟨k,hk⟩ := ENat.ne_top_iff_exists.mp h
    rw [← hk, ← idealExponent_span_pow π hπ k, idealExponent_le_iff]
    apply le_iInf
    intro j
    apply (idealExponent_le_iff π hπ _ _).mp
    rw [idealExponent_span_pow, hk]
    exact le_iSup (fun j => idealExponent π hπ (I j)) j
  · apply iSup_le
    intro j
    exact idealExponent_antitone π hπ (iInf_le I j)

end DVR
namespace QuadraticDefect
variable {A F : Type*} [CommRing A]
    [Field F] [Algebra A F] [IsFractionRing A F]

/-- The intersection J ∩ A, pulled back along the fraction-field map. -/
def integralPart (J : FractionalIdeal A⁰ F) : Ideal A :=
  (J : Submodule A F).comap (Algebra.linearMap A F)

omit [IsFractionRing A F] in
@[simp] theorem mem_integralPart (J : FractionalIdeal A⁰ F) (a : A) :
    a ∈ integralPart J ↔ algebraMap A F a ∈ J := Iff.rfl

theorem integralPart_coe (I : Ideal A) :
    integralPart (I : FractionalIdeal A⁰ F) = I := by
  ext a
  rw [mem_integralPart, FractionalIdeal.mem_coeIdeal]
  exact FractionalIdeal.exists_mem_algebraMap_eq F (le_refl A⁰)

/-- Integral part of the relative error (x-z²)/x, not a root certificate. -/
def relativeErrorIdeal (x z : F) : Ideal A :=
  integralPart (FractionalIdeal.spanSingleton A⁰ (x⁻¹*(x-z^2)))

theorem mem_relativeErrorIdeal (x z : F) (a : A) (hx : x ≠ 0) :
    a ∈ relativeErrorIdeal (A := A) x z ↔
      x*algebraMap A F a ∈ FractionalIdeal.spanSingleton A⁰ (x-z^2) := by
  rw [relativeErrorIdeal, mem_integralPart,
    ← FractionalIdeal.spanSingleton_mul_spanSingleton,
    FractionalIdeal.mem_singleton_mul]
  constructor
  · rintro ⟨v,hv,hva⟩
    rw [hva]
    simpa [← mul_assoc, hx] using hv
  · intro h
    refine ⟨x*algebraMap A F a,h,?_⟩
    simp [hx]

/-- The normalized defect is exactly the intersection of relative error ideals. -/
theorem normalizedIdeal_eq_iInf (x : F) (hx : x ≠ 0) :
    normalizedIdeal (A := A) x = ⨅ z : F, relativeErrorIdeal x z := by
  ext a
  simp only [Submodule.mem_iInf, normalizedIdeal_mem_iff x a hx,
    mem_relativeErrorIdeal x _ a hx]

variable [IsDomain A] [IsDiscreteValuationRing A]
variable (π : A) (hπ : Irreducible π)

/-- Nonnegative part of the normalized valuation of a field square error. -/
def approximationExponent (x z : F) : ℕ∞ :=
  DVR.idealExponent π hπ (relativeErrorIdeal (A := A) x z)

/-- When a relative error is integral, its exponent is Mathlib's normalized addVal. -/
theorem approximationExponent_eq_addVal (x z : F) (a : A)
    (ha : x⁻¹*(x-z^2) = algebraMap A F a) :
    approximationExponent π hπ x z = IsDiscreteValuationRing.addVal A a := by
  rw [approximationExponent, relativeErrorIdeal, ha,
    ← FractionalIdeal.coeIdeal_span_singleton, integralPart_coe,
    DVR.idealExponent_span_eq_addVal]

/-- The field approximation z=0 contributes exactly zero precision. -/
theorem approximationExponent_zero (x : F) (hx : x ≠ 0) :
    approximationExponent π hπ x 0 = 0 := by
  have ha : x⁻¹*(x-(0 : F)^2) = algebraMap A F (1 : A) := by simp [hx]
  rw [approximationExponent_eq_addVal π hπ x 0 1 ha]
  exact (IsDiscreteValuationRing.addVal A).map_one

include π hπ in
/-- An error ideal exceeding A has integral part A, so negative precision is clipped. -/
theorem integralPart_eq_top_of_not_le_one (J : FractionalIdeal A⁰ F) (hJ : ¬J ≤ 1) :
    integralPart J = ⊤ := by
  have hπF : algebraMap A F π ≠ 0 := by
    simpa using (IsFractionRing.injective A F).ne hπ.ne_zero
  have hi := inv_uniformizer_mem_of_not_le_one π hπ J hJ
  have h1 : (1 : F) ∈ J := by
    change (1 : F) ∈ (J : Submodule A F)
    have h := (J : Submodule A F).smul_mem π hi
    simpa only [Algebra.smul_def, mul_inv_cancel₀ hπF] using h
  apply top_unique
  intro a _
  exact (mem_integralPart J a).mpr (by
    change algebraMap A F a ∈ (J : Submodule A F)
    simpa only [Algebra.smul_def, mul_one] using (J : Submodule A F).smul_mem a h1)

/-- Relative errors outside A contribute zero to the nonnegative supremum. -/
theorem approximationExponent_eq_zero_of_not_le_one (x z : F)
    (hE : ¬FractionalIdeal.spanSingleton A⁰ (x⁻¹*(x-z^2)) ≤ 1) :
    approximationExponent π hπ x z = 0 := by
  rw [approximationExponent, relativeErrorIdeal,
    integralPart_eq_top_of_not_le_one π hπ _ hE, DVR.idealExponent_top]

/-- The normalized defect exponent is the supremum of error exponents. -/
theorem exponent_eq_iSup (x : F) (hx : x ≠ 0) :
    exponent π hπ x = ⨆ z : F, approximationExponent π hπ x z := by
  rw [exponent, normalizedIdeal_eq_iInf x hx, DVR.idealExponent_iInf]
  rfl

include π hπ in
/-- A nonzero defect ideal is attained by a field square error. -/
theorem exists_best_error (x : F) (hD : ideal (A := A) x ≠ 0) :
    ∃ z : F, FractionalIdeal.spanSingleton A⁰ (x-z^2) = ideal (A := A) x := by
  obtain ⟨z,hz⟩ := exists_error_le π hπ x (ideal x) hD le_rfl
  exact ⟨z,le_antisymm hz (ideal_le_error x z)⟩

/-- Finite normalized defect has an attained, integral relative-error ideal. -/
theorem exists_best_relative_error (x : F) (_hx : x ≠ 0)
    (hδ : exponent π hπ x ≠ ⊤) :
    ∃ z : F, FractionalIdeal.spanSingleton A⁰ (x⁻¹*(x-z^2)) =
      (normalizedIdeal (A := A) x : FractionalIdeal A⁰ F) := by
  have hD : ideal (A := A) x ≠ 0 := by
    exact (exponent_eq_top_iff π hπ x).not.mp hδ
  obtain ⟨z,hz⟩ := exists_best_error π hπ x hD
  refine ⟨z,?_⟩
  rw [← FractionalIdeal.spanSingleton_mul_spanSingleton, hz,
    ← normalized, ← normalizedIdeal_coe]

/-- A finite exponent is achieved by one of the approximation exponents. -/
theorem exists_approximationExponent_eq (x : F) (hx : x ≠ 0)
    (hδ : exponent π hπ x ≠ ⊤) :
    ∃ z : F, approximationExponent π hπ x z = exponent π hπ x := by
  obtain ⟨z,hz⟩ := exists_best_relative_error π hπ x hx hδ
  refine ⟨z,?_⟩
  simp only [approximationExponent, relativeErrorIdeal, hz, integralPart_coe, exponent]

/-- Every positive precision below the defect is supplied by a field error. -/
theorem exists_relative_error_le (x : F) (hx : x ≠ 0) (m : ℕ)
    (hm : (m : ℕ∞) ≤ exponent π hπ x) :
    ∃ z : F, FractionalIdeal.spanSingleton A⁰ (x⁻¹*(x-z^2)) ≤
      (Ideal.span {π^m} : FractionalIdeal A⁰ F) := by
  have hI : normalizedIdeal (A := A) x ≤ Ideal.span {π^m} := by
    apply (DVR.idealExponent_le_iff π hπ _ _).mp
    simpa [exponent] using hm
  let K : FractionalIdeal A⁰ F := FractionalIdeal.spanSingleton A⁰ x *
    (Ideal.span {π^m} : FractionalIdeal A⁰ F)
  have hK : K ≠ 0 := by
    dsimp [K]
    rw [FractionalIdeal.coeIdeal_span_singleton,
      FractionalIdeal.spanSingleton_mul_spanSingleton,
      FractionalIdeal.spanSingleton_eq_zero_iff]
    exact mul_ne_zero hx (by simpa using
      (IsFractionRing.injective A F).ne (pow_ne_zero m hπ.ne_zero))
  have hD : ideal (A := A) x ≤ K := by
    rw [ideal_recover x hx]
    exact mul_le_mul_right ((FractionalIdeal.coeIdeal_le_coeIdeal F).mpr hI) _
  obtain ⟨z,hz⟩ := exists_error_le π hπ x K hK hD
  refine ⟨z,?_⟩
  have h := mul_le_mul_right hz (FractionalIdeal.spanSingleton A⁰ x⁻¹)
  simpa only [K, ← mul_assoc, FractionalIdeal.spanSingleton_mul_spanSingleton,
    inv_mul_cancel₀ hx, FractionalIdeal.spanSingleton_one, one_mul] using h

/-- Exact finite-precision criterion for the all-field defect. -/
theorem le_exponent_iff_approximation (x : F) (hx : x ≠ 0) (m : ℕ) :
    (m : ℕ∞) ≤ exponent π hπ x ↔ ∃ z : F,
      FractionalIdeal.spanSingleton A⁰ (x⁻¹*(x-z^2)) ≤
        (Ideal.span {π^m} : FractionalIdeal A⁰ F) := by
  constructor
  · exact exists_relative_error_le π hπ x hx m
  · rintro ⟨z,hz⟩
    have hI : relativeErrorIdeal (A := A) x z ≤ Ideal.span {π^m} := by
      intro a ha
      have hm := hz ((mem_integralPart _ a).mp ha)
      rw [FractionalIdeal.mem_coeIdeal] at hm
      exact (FractionalIdeal.exists_mem_algebraMap_eq F (le_refl A⁰)).mp hm
    have he := (DVR.idealExponent_le_iff π hπ _ _).mpr hI
    rw [DVR.idealExponent_span_pow] at he
    apply he.trans
    rw [exponent_eq_iSup π hπ x hx]
    exact le_iSup (fun z : F => approximationExponent π hπ x z) z

/-- Infinite defect means approximation at every finite precision; no root follows. -/
theorem exponent_eq_top_iff_approximation (x : F) (hx : x ≠ 0) :
    exponent π hπ x = ⊤ ↔ ∀ m : ℕ, ∃ z : F,
      FractionalIdeal.spanSingleton A⁰ (x⁻¹*(x-z^2)) ≤
        (Ideal.span {π^m} : FractionalIdeal A⁰ F) := by
  constructor
  · intro h m
    apply exists_relative_error_le π hπ x hx m
    simp [h]
  · intro h
    by_contra hn
    obtain ⟨k,hk⟩ := ENat.ne_top_iff_exists.mp hn
    have hc : ((k+1 : ℕ) : ℕ∞) ≤ (k : ℕ∞) := by
      rw [hk]
      exact (le_exponent_iff_approximation π hπ x hx (k+1)).mpr (h (k+1))
    have hcN : k+1 ≤ k := by exact_mod_cast hc
    omega

end QuadraticDefect
end LocalDensityMass
