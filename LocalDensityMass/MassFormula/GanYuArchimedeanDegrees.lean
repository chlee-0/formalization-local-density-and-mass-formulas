import LocalDensityMass.MassFormula.GanYuArchimedean

/-! The connected orthogonal degrees and the orthogonal factor in Gan–Yu
§10.6 and Proposition 10.19. -/

noncomputable section

open scoped BigOperators Nat

namespace LocalDensityMass.MassFormula

private def degreeFactor (a : ℕ) : ℝ :=
  (2 * Real.pi) ^ a / ((a - 1)! : ℝ)

/-- Gan–Yu's `λ/μ` in rank `2*m+1`. Rank one has an empty degree product. -/
def ganYuOddDegreeRatio (m : ℕ) : ℝ :=
  (∏ j ∈ Finset.range m, degreeFactor (2 * (j + 1))) / (2 : ℝ) ^ (m + 1)

/-- Gan–Yu's `λ/μ` in rank `2*m+2`. The final degree `m+1` is included
even when it already occurs among the even degrees. -/
def ganYuEvenDegreeRatio (m : ℕ) : ℝ :=
  ((∏ j ∈ Finset.range m, degreeFactor (2 * (j + 1))) * degreeFactor (m + 1)) /
    (2 : ℝ) ^ (2 * (m + 1))

private theorem degreeFactor_succ (n : ℕ) :
    degreeFactor (n + 2) = degreeFactor (n + 1) * (2 * Real.pi / ((n : ℝ) + 1)) := by
  have hfac : ((n + 1) ! : ℝ) = ((n : ℝ) + 1) * (n ! : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  simp only [degreeFactor, show n + 2 - 1 = n + 1 by omega, show n + 1 - 1 = n by omega]
  rw [hfac, pow_succ (2 * Real.pi) (n + 1), div_mul_div_comm,
    mul_comm ((n : ℝ) + 1) (n ! : ℝ)]

private theorem degreeFactor_div_two (n : ℕ) :
    degreeFactor (n + 1) / 2 = (2 : ℝ) ^ n * Real.pi ^ (n + 1) / (n ! : ℝ) := by
  rw [degreeFactor, show n + 1 - 1 = n by omega, mul_pow, pow_succ (2 : ℝ) n]
  have hfac : (n ! : ℝ) ≠ 0 := by positivity
  field_simp [hfac] <;> ring

private theorem oddDegreeRatio_succ (m : ℕ) :
    ganYuOddDegreeRatio (m + 1) = ganYuOddDegreeRatio m * (degreeFactor (2 * (m + 1)) / 2) := by
  unfold ganYuOddDegreeRatio
  rw [Finset.prod_range_succ, pow_succ (2 : ℝ) (m + 1), div_mul_div_comm]

private theorem evenDegreeFactor (m : ℕ) :
    degreeFactor (2 * (m + 1)) * (2 * Real.pi / ((m : ℝ) + 1)) / 4 =
      degreeFactor (2 * (m + 1) + 1) / 2 := by
  have h := degreeFactor_succ (2 * m + 1)
  rw [show 2 * m + 1 + 2 = 2 * (m + 1) + 1 by omega,
    show 2 * m + 1 + 1 = 2 * (m + 1) by omega] at h
  have hd : ((2 * m + 1 : ℕ) : ℝ) + 1 = 2 * ((m : ℝ) + 1) := by
    push_cast
    ring
  rw [h, hd]
  have hm : (m : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hm] <;> ring

private theorem evenDegreeRatio_succ (m : ℕ) :
    ganYuEvenDegreeRatio (m + 1) =
      ganYuEvenDegreeRatio m * (degreeFactor (2 * (m + 1) + 1) / 2) := by
  have hpow : (2 : ℝ) ^ (2 * (m + 1 + 1)) = (2 : ℝ) ^ (2 * (m + 1)) * 4 := by
    rw [show 2 * (m + 1 + 1) = 2 * (m + 1) + 2 by omega, pow_add]
    norm_num
  rw [← evenDegreeFactor]
  unfold ganYuEvenDegreeRatio
  rw [Finset.prod_range_succ, degreeFactor_succ m, hpow]
  have hm : (m : ℝ) + 1 ≠ 0 := by positivity
  have hp : (2 : ℝ) ^ (2 * (m + 1)) ≠ 0 := by positivity
  field_simp [hm, hp] <;> ring

/-- The literal odd-degree product agrees with the checked real Gamma factor. -/
theorem ganYuOddDegreeRatio_eq_archimedeanGammaFactor (m : ℕ) :
    ganYuOddDegreeRatio m = archimedeanGammaFactor (2 * m + 1) := by
  induction m with
  | zero =>
      simpa [ganYuOddDegreeRatio] using archimedeanGammaFactor_initial.1.symm
  | succ m ih =>
      change ganYuOddDegreeRatio (m + 1) = archimedeanGammaFactor (2 * (m + 1) + 1)
      rw [oddDegreeRatio_succ, ih,
        show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega,
        archimedeanGammaFactor_add_two, ← degreeFactor_div_two,
        show 2 * m + 1 + 1 = 2 * (m + 1) by omega]

/-- The literal even-degree product agrees with the checked real Gamma factor.
The rank-two statement is the real coefficient identity. -/
theorem ganYuEvenDegreeRatio_eq_archimedeanGammaFactor (m : ℕ) :
    ganYuEvenDegreeRatio m = archimedeanGammaFactor (2 * (m + 1)) := by
  induction m with
  | zero =>
      rw [archimedeanGammaFactor_initial.2]
      norm_num [ganYuEvenDegreeRatio, degreeFactor] <;> ring
  | succ m ih =>
      change ganYuEvenDegreeRatio (m + 1) = archimedeanGammaFactor (2 * (m + 1 + 1))
      rw [evenDegreeRatio_succ, ih,
        show 2 * (m + 1 + 1) = 2 * (m + 1) + 2 by omega,
        archimedeanGammaFactor_add_two, ← degreeFactor_div_two]

end LocalDensityMass.MassFormula
