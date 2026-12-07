import LocalDensityMass.LocalDensity.Odd.FiniteFieldDiagonalNormCount
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

/-! Reflections and the nonzero-norm orbit on a supplied diagonal Gram. -/

open Matrix
open scoped BigOperators Matrix

namespace LocalDensity.Odd

variable {F : Type*} [Field F] {n : ℕ}

private def reflectionOuter (a u : Fin n → F) : Matrix (Fin n) (Fin n) F :=
  vecMulVec u (a * u)

/-- Reflection in the vector `u` for the diagonal Gram. -/
def diagonalReflection (a u : Fin n → F) : Matrix (Fin n) (Fin n) F :=
  1 - (2 / diagonalNorm a u) • reflectionOuter a u

private theorem diagonal_dot_self (a u : Fin n → F) :
    (a * u) ⬝ᵥ u = diagonalNorm a u := by
  simp only [dotProduct, diagonalNorm, Pi.mul_apply, pow_two, mul_assoc]

private theorem reflectionOuter_sq (a u : Fin n → F) :
    reflectionOuter a u * reflectionOuter a u = diagonalNorm a u • reflectionOuter a u := by
  rw [reflectionOuter, vecMulVec_mul_vecMulVec, vecMulVec_smul, diagonal_dot_self]

theorem diagonalReflection_mul_self (a u : Fin n → F) (hu : diagonalNorm a u ≠ 0) :
    diagonalReflection a u * diagonalReflection a u = 1 := by
  let c : F := 2 / diagonalNorm a u
  have hc : c * (c * diagonalNorm a u) = c + c := by
    dsimp [c]
    rw [div_mul_cancel₀ _ hu]
    ring
  change (1 - c • reflectionOuter a u) * (1 - c • reflectionOuter a u) = 1
  simp only [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
    reflectionOuter_sq, smul_sub, smul_smul, hc, add_smul]
  abel

private theorem diagonalReflection_isUnit (a u : Fin n → F) (hu : diagonalNorm a u ≠ 0) :
    IsUnit (diagonalReflection a u) := by
  have h := diagonalReflection_mul_self a u hu
  exact ⟨⟨diagonalReflection a u, diagonalReflection a u, h, h⟩, rfl⟩

private theorem reflectionOuter_adjoint (a u : Fin n → F) :
    (reflectionOuter a u)ᵀ * diagonal a = diagonal a * reflectionOuter a u := by
  ext i j
  simp only [mul_diagonal, diagonal_mul, transpose_apply, reflectionOuter, vecMulVec_apply,
    Pi.mul_apply]
  ring

theorem diagonalReflection_preserves (a u : Fin n → F) (hu : diagonalNorm a u ≠ 0) :
    (diagonalReflection a u)ᵀ * diagonal a * diagonalReflection a u = diagonal a := by
  have h : (diagonalReflection a u)ᵀ * diagonal a = diagonal a * diagonalReflection a u := by
    simp only [diagonalReflection, transpose_sub, transpose_one, transpose_smul, sub_mul, mul_sub,
      one_mul, mul_one, smul_mul_assoc, mul_smul_comm, reflectionOuter_adjoint]
  rw [h, Matrix.mul_assoc, diagonalReflection_mul_self a u hu, mul_one]

theorem diagonalReflection_mulVec (a u x : Fin n → F) :
    diagonalReflection a u *ᵥ x =
      x - ((2 / diagonalNorm a u) * ((a * u) ⬝ᵥ x)) • u := by
  rw [diagonalReflection, sub_mulVec, one_mulVec, smul_mulVec, reflectionOuter, vecMulVec_mulVec]
  ext i
  change x i - (2 / diagonalNorm a u) * (u i * ((a * u) ⬝ᵥ x)) =
    x i - ((2 / diagonalNorm a u) * ((a * u) ⬝ᵥ x)) * u i
  ring

private theorem diagonalNorm_sub (a x y : Fin n → F) :
    diagonalNorm a (x - y) =
      diagonalNorm a x + diagonalNorm a y - 2 * ((a * x) ⬝ᵥ y) := by
  unfold diagonalNorm dotProduct
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.sub_apply, Pi.mul_apply]
  ring

private theorem diagonalNorm_add (a x y : Fin n → F) :
    diagonalNorm a (x + y) =
      diagonalNorm a x + diagonalNorm a y + 2 * ((a * x) ⬝ᵥ y) := by
  unfold diagonalNorm dotProduct
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.add_apply, Pi.mul_apply]
  ring

private theorem diagonal_dot_sub_left (a x y : Fin n → F) :
    (a * (x - y)) ⬝ᵥ x = diagonalNorm a x - (a * x) ⬝ᵥ y := by
  unfold diagonalNorm dotProduct
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.sub_apply, Pi.mul_apply]
  ring

private theorem diagonal_dot_add_left (a x y : Fin n → F) :
    (a * (x + y)) ⬝ᵥ x = diagonalNorm a x + (a * x) ⬝ᵥ y := by
  unfold diagonalNorm dotProduct
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.add_apply, Pi.mul_apply]
  ring

/-- Any two vectors with the same nonzero norm lie in one orbit for the given Gram. -/
theorem exists_diagonalIsometry_mulVec (hF : ringChar F ≠ 2) (a x y : Fin n → F)
    (hxy : diagonalNorm a x = diagonalNorm a y) (hy : diagonalNorm a y ≠ 0) :
    ∃ U : Matrix (Fin n) (Fin n) F,
      IsUnit U ∧ Uᵀ * diagonal a * U = diagonal a ∧ U *ᵥ x = y := by
  by_cases hd : diagonalNorm a (x - y) = 0
  · have hv : diagonalNorm a (x + y) = 4 * diagonalNorm a y := by
      have hs := diagonalNorm_sub a x y
      rw [hd, hxy] at hs
      rw [diagonalNorm_add, hxy]
      linear_combination hs
    have h4 : (4 : F) ≠ 0 := by
      have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
      rw [show (4 : F) = 2 * 2 by norm_num]
      exact mul_ne_zero h2 h2
    have hp : diagonalNorm a (x + y) ≠ 0 := hv ▸ mul_ne_zero h4 hy
    have hpair : 2 * ((a * (x + y)) ⬝ᵥ x) = diagonalNorm a (x + y) := by
      rw [diagonal_dot_add_left, diagonalNorm_add, hxy]
      ring
    have hc : (2 / diagonalNorm a (x + y)) * ((a * (x + y)) ⬝ᵥ x) = 1 := by
      rw [div_mul_eq_mul_div₀, hpair, div_self hp]
    have hfirst : diagonalReflection a (x + y) *ᵥ x = -y := by
      rw [diagonalReflection_mulVec, hc, one_smul]
      abel
    have hsecond : diagonalReflection a y *ᵥ (-y) = y := by
      rw [mulVec_neg, diagonalReflection_mulVec, diagonal_dot_self, div_mul_cancel₀ _ hy]
      ext i
      simp only [Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    let P := diagonalReflection a (x + y)
    let S := diagonalReflection a y
    refine ⟨S * P, (diagonalReflection_isUnit a y hy).mul
      (diagonalReflection_isUnit a (x + y) hp), ?_, ?_⟩
    · calc
        (S * P)ᵀ * diagonal a * (S * P) = Pᵀ * (Sᵀ * diagonal a * S) * P := by
          rw [transpose_mul]
          simp only [Matrix.mul_assoc]
        _ = diagonal a := by
          dsimp [S, P]
          rw [diagonalReflection_preserves a y hy, diagonalReflection_preserves a (x + y) hp]
    · rw [← mulVec_mulVec]
      exact hfirst ▸ hsecond
  · have hpair : 2 * ((a * (x - y)) ⬝ᵥ x) = diagonalNorm a (x - y) := by
      rw [diagonal_dot_sub_left, diagonalNorm_sub, hxy]
      ring
    have hc : (2 / diagonalNorm a (x - y)) * ((a * (x - y)) ⬝ᵥ x) = 1 := by
      rw [div_mul_eq_mul_div₀, hpair, div_self hd]
    refine ⟨diagonalReflection a (x - y), diagonalReflection_isUnit a (x - y) hd,
      diagonalReflection_preserves a (x - y) hd, ?_⟩
    rw [diagonalReflection_mulVec, hc, one_smul]
    abel

/-- The first column can be any vector whose norm is the first coefficient. -/
theorem exists_diagonalIsometry_firstCol (hF : ringChar F ≠ 2)
    (a y : Fin (n + 1) → F) (ha : a 0 ≠ 0) (hy : diagonalNorm a y = a 0) :
    ∃ U : Matrix (Fin (n + 1)) (Fin (n + 1)) F,
      IsUnit U ∧ Uᵀ * diagonal a * U = diagonal a ∧ U.col 0 = y := by
  let e : Fin (n + 1) → F := Pi.single 0 1
  have he : diagonalNorm a e = a 0 := by
    unfold diagonalNorm
    rw [Finset.sum_eq_single 0]
    · simp [e]
    · intro i _ hi
      simp [e, Pi.single_eq_of_ne hi]
    · simp
  obtain ⟨U, hU, hGram, hcol⟩ := exists_diagonalIsometry_mulVec hF a e y
    (he.trans hy.symm) (hy ▸ ha)
  exact ⟨U, hU, hGram, by simpa only [e, mulVec_single_one] using hcol⟩

end LocalDensity.Odd
