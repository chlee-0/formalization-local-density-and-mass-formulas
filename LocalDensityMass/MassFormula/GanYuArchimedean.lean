import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-! The real coefficient normalization in the orthogonal Gan–Yu mass comparison. -/

noncomputable section

open scoped BigOperators Nat

namespace LocalDensityMass.MassFormula

private def realGammaFactor (j : ℕ) : ℝ :=
  Real.pi ^ (((j : ℝ) + 1) / 2) / Real.Gamma (((j : ℝ) + 1) / 2)

/-- The rank-dependent part of Hanke's real SO volume, after factoring
out the strict-upper-coordinate factor and the power of the Gram determinant. -/
def archimedeanGammaFactor (n : ℕ) : ℝ :=
  (1 / 2) * ∏ j ∈ Finset.range n, realGammaFactor j

/-- Legendre duplication in the two new positions of the literal Gamma product. -/
theorem archimedeanGammaFactor_add_two (n : ℕ) :
    archimedeanGammaFactor (n + 2) =
      archimedeanGammaFactor n * ((2 : ℝ) ^ n * Real.pi ^ (n + 1) / (n ! : ℝ)) := by
  have hden := Real.Gamma_mul_Gamma_add_half (((n : ℝ) + 1) / 2)
  rw [show ((n : ℝ) + 1) / 2 + 1 / 2 = ((n : ℝ) + 2) / 2 by ring,
    show 2 * (((n : ℝ) + 1) / 2) = (n : ℝ) + 1 by ring,
    Real.Gamma_nat_eq_factorial,
    show 1 - ((n : ℝ) + 1) = -(n : ℝ) by ring,
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, Real.sqrt_eq_rpow] at hden
  have hnum :
      Real.pi ^ (((n : ℝ) + 1) / 2) * Real.pi ^ (((n : ℝ) + 2) / 2) =
        Real.pi ^ (n + 1) * Real.pi ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add Real.pi_pos, ← Real.rpow_natCast, ← Real.rpow_add Real.pi_pos]
    congr 1
    push_cast
    ring
  have hpair : realGammaFactor n * realGammaFactor (n + 1) =
      (2 : ℝ) ^ n * Real.pi ^ (n + 1) / (n ! : ℝ) := by
    unfold realGammaFactor
    rw [Nat.cast_add, Nat.cast_one,
      show ((n : ℝ) + 1 + 1) / 2 = ((n : ℝ) + 2) / 2 by ring,
      div_mul_div_comm, hnum, hden]
    have hf : (n ! : ℝ) ≠ 0 := by positivity
    have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
    have hπ : Real.pi ^ (1 / 2 : ℝ) ≠ 0 := by positivity
    field_simp <;> ring
  calc
    archimedeanGammaFactor (n + 2) =
        (1 / 2) * (((∏ j ∈ Finset.range n, realGammaFactor j) *
          realGammaFactor n) * realGammaFactor (n + 1)) := by
      unfold archimedeanGammaFactor
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
    _ = archimedeanGammaFactor n *
        ((2 : ℝ) ^ n * Real.pi ^ (n + 1) / (n ! : ℝ)) := by
      rw [← hpair]
      unfold archimedeanGammaFactor
      ring

/-- The initial odd and even ranks for the Gamma recurrence. -/
theorem archimedeanGammaFactor_initial :
    archimedeanGammaFactor 1 = 1 / 2 ∧ archimedeanGammaFactor 2 = Real.pi / 2 := by
  have hπ : Real.pi ^ (1 / 2 : ℝ) ≠ 0 := by positivity
  have hzero : realGammaFactor 0 = 1 := by
    norm_num [realGammaFactor, Real.Gamma_one_half_eq, Real.sqrt_eq_rpow, hπ]
  have hone : realGammaFactor 1 = Real.pi := by
    norm_num [realGammaFactor, Real.Gamma_one, Real.rpow_one]
  constructor
  · simp [archimedeanGammaFactor, Finset.prod_range_succ, hzero]
  · simp only [archimedeanGammaFactor, Finset.prod_range_succ, Finset.range_zero,
      Finset.prod_empty, hzero, hone, mul_one, one_mul]
    ring

end LocalDensityMass.MassFormula
