import QuadFormsKB.Tamagawa.MassFormula
import LocalDensityMass.MassFormula.GanYuArchimedeanDegrees
import QuadFormsKB.Tamagawa.NumberFieldNormProduct

/-! The real factor of Hanke's mass formula in Gan–Yu's
normalization and the ambient bilinear Gram. -/

noncomputable section

open scoped BigOperators
open NumberField

namespace LocalDensityMass.MassFormula

open QuadFormsKB (QuadForm)
open QuadFormsKB.Tamagawa (archVolSO detGram prod_norm_embeddings)

private theorem archVolSO_eq_gamma (n : ℕ) (d : ℝ) :
    QuadFormsKB.Tamagawa.archVolSO n d =
      ((2 : ℝ) ^ (n * (n - 1) / 2))⁻¹ * d ^ (-((n : ℝ) + 1) / 2) *
        archimedeanGammaFactor n := by
  let a := ((2 : ℝ) ^ (n * (n - 1) / 2))⁻¹
  let b := d ^ (-((n : ℝ) + 1) / 2)
  let p := ∏ j ∈ Finset.range n, Real.pi ^ (((j : ℝ) + 1) / 2) /
    Real.Gamma (((j : ℝ) + 1) / 2)
  change (1 / 2 : ℝ) * a * b * p = a * b * ((1 / 2 : ℝ) * p)
  ring

/-- The coefficient-coordinate factor and the literal type B degree product. -/
theorem archVolSO_eq_ganYu_odd (m : ℕ) (d : ℝ) :
    let n := 2 * m + 1
    QuadFormsKB.Tamagawa.archVolSO n d =
      ((2 : ℝ) ^ (n * (n - 1) / 2))⁻¹ * d ^ (-((n : ℝ) + 1) / 2) *
        ganYuOddDegreeRatio m := by
  dsimp only
  rw [ganYuOddDegreeRatio_eq_archimedeanGammaFactor]
  exact archVolSO_eq_gamma _ _

/-- The coefficient-coordinate factor and the literal type D degree product. -/
theorem archVolSO_eq_ganYu_even (m : ℕ) (d : ℝ) :
    let n := 2 * (m + 1)
    QuadFormsKB.Tamagawa.archVolSO n d =
      ((2 : ℝ) ^ (n * (n - 1) / 2))⁻¹ * d ^ (-((n : ℝ) + 1) / 2) *
        ganYuEvenDegreeRatio m := by
  dsimp only
  rw [ganYuEvenDegreeRatio_eq_archimedeanGammaFactor]
  exact archVolSO_eq_gamma _ _

/-- The determinant argument of the real factor uses the ambient
bilinear Gram when the Hessian is twice that Gram. -/
theorem detGram_eq_bilinear {F : Type} [Field F] [NumberField F] {n : ℕ}
    (Q₀ : QuadForm (𝓞 F) n) (H₀ : Matrix (Fin n) (Fin n) (𝓞 F))
    (hQ₀ : Q₀.hessian = (2 : 𝓞 F) • H₀) (σ : F →ₐ[ℚ] ℂ) :
    QuadFormsKB.Tamagawa.detGram Q₀ σ =
      ‖σ (algebraMap (𝓞 F) F H₀.det)‖ := by
  unfold QuadFormsKB.Tamagawa.detGram
  rw [hQ₀, Matrix.det_smul, Fintype.card_fin, map_mul, map_pow, map_ofNat]
  have htwo : ((2 : F) ^ n) ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [mul_comm ((2 : F) ^ n), mul_div_cancel_right₀ _ htwo]

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

/-- The determinant arguments of all the real factors multiply to
the absolute norm of the same ambient bilinear Gram determinant. -/
theorem prod_detGram_eq_abs_norm
    (Q₀ : QuadForm (𝓞 F) n) (H₀ : Matrix (Fin n) (Fin n) (𝓞 F))
    (hQ₀ : Q₀.hessian = (2 : 𝓞 F) • H₀) :
    (∏ σ : F →ₐ[ℚ] ℂ, detGram Q₀ σ) =
      |((Algebra.norm ℚ (algebraMap (𝓞 F) F H₀.det) : ℚ) : ℝ)| := by
  simp_rw [detGram_eq_bilinear Q₀ H₀ hQ₀]
  exact prod_norm_embeddings _

/-- The real factors have a single determinant weight with the ambient
Gram determinant used for the half-polar dual. -/
theorem prod_archVolSO_eq_gamma
    (Q₀ : QuadForm (𝓞 F) n) (H₀ : Matrix (Fin n) (Fin n) (𝓞 F))
    (hQ₀ : Q₀.hessian = (2 : 𝓞 F) • H₀) :
    (∏ σ : F →ₐ[ℚ] ℂ, archVolSO n (detGram Q₀ σ)) =
      ((((2 : ℝ) ^ (n * (n - 1) / 2))⁻¹ * archimedeanGammaFactor n) ^
        Fintype.card (F →ₐ[ℚ] ℂ)) *
      |((Algebra.norm ℚ (algebraMap (𝓞 F) F H₀.det) : ℚ) : ℝ)| ^
        (-((n : ℝ) + 1) / 2) := by
  let a := ((2 : ℝ) ^ (n * (n - 1) / 2))⁻¹
  let g := archimedeanGammaFactor n
  let e := -((n : ℝ) + 1) / 2
  have hVol (σ : F →ₐ[ℚ] ℂ) :
      archVolSO n (detGram Q₀ σ) = (a * g) * detGram Q₀ σ ^ e := by
    rw [archVolSO_eq_gamma]
    change a * detGram Q₀ σ ^ e * g = (a * g) * detGram Q₀ σ ^ e
    rw [mul_right_comm]
  have hNonneg (σ : F →ₐ[ℚ] ℂ) : 0 ≤ detGram Q₀ σ := by
    rw [detGram_eq_bilinear Q₀ H₀ hQ₀]
    exact norm_nonneg _
  simp_rw [hVol, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  rw [Real.finsetProd_rpow _ _ (fun σ _ => hNonneg σ), prod_detGram_eq_abs_norm Q₀ H₀ hQ₀]
  simp only [a, g, e, mul_pow]

end LocalDensityMass.MassFormula
