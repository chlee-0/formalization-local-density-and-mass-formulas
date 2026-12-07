module

public import LocalDensityMass.Foundations.LocalFields.FiniteExtension
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace

import Mathlib.Analysis.AbsoluteValue.Equivalence
import Mathlib.Analysis.SpecificLimits.Normed

/-! The spectral and adic descriptions of the integers in a finite-place completion. -/

public section

noncomputable section

open IsDedekindDomain NumberField
open scoped WithZero

namespace LocalDensityMass.FiniteExtension

private theorem exists_rpow_norm_algebraMap_eq (K L : Type*)
    [NontriviallyNormedField K] [NormedField L] [Algebra K L]
    (hcontinuous : Continuous (algebraMap K L)) :
    ∃ c : ℝ, 0 < c ∧ ∀ a : K, ‖algebraMap K L a‖ ^ c = ‖a‖ := by
  let baseAbs := NormedField.toAbsoluteValue K
  let restrictedAbs := (NormedField.toAbsoluteValue L).under K
  have hnontrivial : baseAbs.IsNontrivial := by
    obtain ⟨a, ha⟩ := NormedField.exists_one_lt_norm K
    exact ⟨a, norm_pos_iff.mp (zero_lt_one.trans ha), ha.ne'⟩
  have hequiv : baseAbs.IsEquiv restrictedAbs := by
    apply AbsoluteValue.isEquiv_of_lt_one_imp hnontrivial
    intro a ha
    change ‖a‖ < 1 at ha
    change ‖algebraMap K L a‖ < 1
    apply tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.mp
    simpa only [Function.comp_def, map_pow, map_zero] using
      (hcontinuous.tendsto (0 : K)).comp (tendsto_pow_atTop_nhds_zero_of_norm_lt_one ha)
  obtain ⟨c, hc, h⟩ := AbsoluteValue.isEquiv_iff_exists_rpow_eq.mp hequiv.symm
  exact ⟨c, hc, fun a ↦ congrFun h a⟩

private def normRpowAbsoluteValue (L : Type*) [NormedField L] [IsUltrametricDist L]
    (c : ℝ) (hc : 0 < c) : AbsoluteValue L ℝ where
  toFun x := ‖x‖ ^ c
  map_mul' x y := by rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  nonneg' x := Real.rpow_nonneg (norm_nonneg x) c
  eq_zero' x := by
    rw [Real.rpow_eq_zero_iff_of_nonneg (norm_nonneg x), norm_eq_zero, and_iff_left hc.ne']
  add_le' x y := calc
    ‖x + y‖ ^ c ≤ (max ‖x‖ ‖y‖) ^ c :=
      Real.rpow_le_rpow (norm_nonneg _) (IsUltrametricDist.norm_add_le_max x y) hc.le
    _ = max (‖x‖ ^ c) (‖y‖ ^ c) := Real.rpow_max (norm_nonneg x) (norm_nonneg y) hc.le
    _ ≤ ‖x‖ ^ c + ‖y‖ ^ c := max_le
      (le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg y) c))
      (le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg x) c))

/-- With the continuous scalar embedding, the spectral norm unit ball in a finite-place
completion is its adic ring of integers. -/
theorem spectralNorm_le_one_iff_mem_adicCompletionIntegers (p : ℕ) [Fact p.Prime]
    (F : Type*) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    [Algebra ℚ_[p] (v.adicCompletion F)] [FiniteDimensional ℚ_[p] (v.adicCompletion F)]
    (hcontinuous : Continuous (algebraMap ℚ_[p] (v.adicCompletion F)))
    (x : v.adicCompletion F) :
    spectralNorm ℚ_[p] (v.adicCompletion F) x ≤ 1 ↔ x ∈ v.adicCompletionIntegers F := by
  obtain ⟨c, hc, hext⟩ := exists_rpow_norm_algebraMap_eq ℚ_[p] (v.adicCompletion F) hcontinuous
  have hnorm : ‖x‖ ^ c = spectralNorm ℚ_[p] (v.adicCompletion F) x :=
    spectralNorm_unique_field_norm_ext (f := normRpowAbsoluteValue (v.adicCompletion F) c hc)
      hext x
  calc
    spectralNorm ℚ_[p] (v.adicCompletion F) x ≤ 1 ↔ ‖x‖ ≤ 1 := by
      rw [← hnorm]
      simpa only [Real.one_rpow] using Real.rpow_le_rpow_iff (norm_nonneg x) zero_le_one hc
    _ ↔ x ∈ v.adicCompletionIntegers F :=
      (Valued.toNormedField.norm_le_one_iff (Γ₀ := ℤᵐ⁰) (x := x)).trans
        (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 F) F v).symm

local instance completion_integers_prime_two : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- The dyadic spectral-norm integers and the adic-completion integers are the same subring
of the completed field. -/
theorem integers_eq_adicCompletionIntegers (F : Type*) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F))
    [Algebra ℚ_[2] (v.adicCompletion F)] [FiniteDimensional ℚ_[2] (v.adicCompletion F)]
    (hcontinuous : Continuous (algebraMap ℚ_[2] (v.adicCompletion F))) :
    Integers (v.adicCompletion F) = (v.adicCompletionIntegers F).toSubring := by
  apply Subring.ext
  intro x
  exact (integer_mem_iff (v.adicCompletion F) x).trans
    (spectralNorm_le_one_iff_mem_adicCompletionIntegers 2 F v hcontinuous x)

end LocalDensityMass.FiniteExtension
