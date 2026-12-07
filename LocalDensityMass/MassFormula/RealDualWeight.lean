import LocalDensityMass.MassFormula.Archimedean
import LocalDensityMass.MassFormula.DualRelativeIndex

/-! The real determinant factor and the reciprocal covolume on the ambient form and the same integral lattice presentation. -/

noncomputable section

open NumberField Matrix
open scoped BigOperators Matrix nonZeroDivisors

namespace LocalDensityMass.MassFormula

open QuadFormsKB (QuadForm)
open QuadFormsKB.IdeleClass (FracIdeal)
open QuadFormsKB.LatCovol (covol covol_pos)
open QuadFormsKB.OMeara (dual)
open QuadFormsKB.Tamagawa (archVolSO detGram)

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] [Invertible (2 : F)]
variable {n : ℕ}

/-- The real product times the reciprocal covolume to the
power `n + 1` has exactly the half-polar dual-index weight. -/
theorem prod_archVolSO_mul_invCovol_pow
    (Q₀ : QuadForm (𝓞 F) n) (H₀ : Matrix (Fin n) (Fin n) (𝓞 F))
    (hQ₀ : Q₀.hessian = (2 : 𝓞 F) • H₀)
    (hH : IsUnit (H₀.map (algebraMap (𝓞 F) F)).det)
    (L : Submodule (𝓞 F) (Fin n → F)) (P : GL (Fin n) F) (a : Fin n → FracIdeal F)
    (hL : L = ⨆ i, ((a i).val : Submodule (𝓞 F) F) • Submodule.span (𝓞 F) {P.val.col i})
    (hInt : ∀ x ∈ L, ∀ y ∈ L,
      (H₀.map (algebraMap (𝓞 F) F)).toBilin' x y ∈ (1 : Submodule (𝓞 F) F)) :
    (∏ σ : F →ₐ[ℚ] ℂ, archVolSO n (detGram Q₀ σ)) * (covol P.val a)⁻¹ ^ (n + 1) =
      ((((2 : ℝ) ^ (n * (n - 1) / 2))⁻¹ * archimedeanGammaFactor n) ^
        Fintype.card (F →ₐ[ℚ] ℂ)) *
      (L.toAddSubgroup.relIndex
        (dual (Q₀.map (algebraMap (𝓞 F) F)).toQuadraticForm L).toAddSubgroup : ℝ) ^
        (-((n : ℝ) + 1) / 2) := by
  let ι := algebraMap (𝓞 F) F
  let H := H₀.map ι
  let Q := Q₀.map ι
  let s := -((n : ℝ) + 1) / 2
  have hQ : Q.hessian = (2 : F) • H := by
    change (Q₀.map ι).hessian = (2 : F) • H₀.map ι
    rw [QuadForm.hessian_map, hQ₀]
    ext i j
    have htwo : ι (2 : 𝓞 F) = (2 : F) := by rw [map_ofNat]
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, htwo]
  have hDet : (algebraMap (𝓞 F) F H₀.det) = H.det := by
    change ι H₀.det = (H₀.map ι).det
    rw [RingHom.map_det, RingHom.mapMatrix_apply]
  have hIdx := relIndex_dual_eq_covol_sq_mul_detNorm Q H hQ hH L P a hL hInt
  have hC : 0 ≤ covol P.val a :=
    (covol_pos P.val (P.isUnit.map Matrix.detMonoidHom).ne_zero a).le
  have hPower : (covol P.val a)⁻¹ ^ (n + 1) = (covol P.val a ^ 2) ^ s := by
    calc
      _ = covol P.val a ^ (-((n + 1 : ℕ) : ℝ)) := by
        rw [Real.rpow_neg_eq_inv_rpow, Real.rpow_natCast]
      _ = covol P.val a ^ ((2 : ℝ) * s) := by
        congr 1
        push_cast
        dsimp only [s]
        ring
      _ = _ := Real.rpow_natCast_mul hC 2 s
  rw [prod_archVolSO_eq_gamma Q₀ H₀ hQ₀, hDet]
  change _ = _ * (L.toAddSubgroup.relIndex (dual Q.toQuadraticForm L).toAddSubgroup : ℝ) ^ s
  rw [hIdx, Real.mul_rpow (pow_nonneg hC _) (abs_nonneg _), hPower]
  ring

end LocalDensityMass.MassFormula
