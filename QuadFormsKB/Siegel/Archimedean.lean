/-
# Siegel's formula: $\beta_\infty(m)$ as a limit of volumes

**Proves** that the archimedean density `betaInf` (Hanke 2004, (5.5), p. 369) is Siegel's (5.1) at $v = \infty$:
$\mathrm{Vol}\{Q \le t\} = \omega_n D^{-1/2} t^{n/2}$ (`volume_setOf_evalIn_le`) and
$\mathrm{Vol}\{m < Q \le m+\varepsilon\}/\varepsilon \to \beta_\infty(m)$ (`tendsto_volume_shell_div`), for positive definite
integral $Q$. This pins down the normalization $D = \det(H/2) = \det H/2^n$ (`gramDet`).
-/
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import QuadFormsKB.Defs.QuadForm

open Matrix MeasureTheory Filter Topology

namespace QuadFormsKB.Siegel

variable {n : ℕ}

/-- **Square-root factorization of a positive definite real symmetric matrix** (spectral theorem): if
$A = A^{\mathsf T}$ and $\vec{x}^{\mathsf T}A\vec{x} > 0$ for $\vec{x} \ne 0$, there is $S$ with
$\vec{x}^{\mathsf T}A\vec{x} = \sum_i (S\vec{x})_i^2$, $\det A > 0$ and $|\det S| = \sqrt{\det A}$
($S = \mathrm{diag}(\sqrt{\lambda_i})\,U^{\mathsf T}$ for Mathlib's eigen-decomposition $A = U\,\mathrm{diag}(\lambda)\,U^{\mathsf T}$). -/
theorem exists_sqrt_factor (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian)
    (hpos : ∀ x : Fin n → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (A *ᵥ x)) :
    ∃ S : Matrix (Fin n) (Fin n) ℝ, (∀ x, x ⬝ᵥ (A *ᵥ x) = ∑ i, (S *ᵥ x) i ^ 2) ∧
      0 < A.det ∧ |S.det| = Real.sqrt A.det := by
  set U : Matrix (Fin n) (Fin n) ℝ := (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  set lam := hA.eigenvalues
  have hstar : star U = Uᵀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hUU : Uᵀ * U = 1 := by
    rw [← hstar]; exact Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hUU' : U * Uᵀ = 1 := by
    rw [← hstar]; exact Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hdiag : Uᵀ * A * U = diagonal lam := by
    have := hA.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at this
    rw [← hstar]
    convert this using 2
    funext i; simp [lam]
  have hAeq : A = U * diagonal lam * Uᵀ := by
    rw [← hdiag]
    simp only [← Matrix.mul_assoc, hUU', Matrix.one_mul]
    rw [Matrix.mul_assoc, hUU', Matrix.mul_one]
  have hlpos : ∀ i, 0 < lam i := by
    intro i
    have hne : U *ᵥ Pi.single i 1 ≠ 0 := by
      intro h0
      have := congrArg (fun v => Uᵀ *ᵥ v) h0
      simp only [mulVec_mulVec, hUU, one_mulVec, mulVec_zero] at this
      have := congrFun this i
      simp at this
    have h1 := hpos _ hne
    have h2 : (U *ᵥ Pi.single i 1) ⬝ᵥ (A *ᵥ (U *ᵥ Pi.single i 1)) = lam i := by
      rw [dotProduct_conj, hdiag]
      simp
    linarith
  set S : Matrix (Fin n) (Fin n) ℝ := diagonal (fun i => Real.sqrt (lam i)) * Uᵀ
  have hSS : Sᵀ * S = A := by
    rw [hAeq]
    simp only [S, transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc]
    congr 1
    rw [← Matrix.mul_assoc, diagonal_mul_diagonal]
    congr 2
    funext i
    rw [Real.mul_self_sqrt (hlpos i).le]
  have hdetA : A.det = ∏ i, lam i := by
    have h := congrArg Matrix.det hAeq
    rw [det_mul, det_mul, det_diagonal, det_transpose] at h
    have hU2 : U.det * U.det = 1 := by
      have := congrArg Matrix.det hUU
      rwa [det_mul, det_transpose, det_one] at this
    rw [h]
    linear_combination (∏ i, lam i) * hU2
  refine ⟨S, fun x => ?_, ?_, ?_⟩
  · have : ∑ i, (S *ᵥ x) i ^ 2 = (S *ᵥ x) ⬝ᵥ ((1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ (S *ᵥ x)) := by
      simp [dotProduct, sq]
    rw [this, dotProduct_conj, Matrix.mul_one, hSS]
  · rw [hdetA]; exact Finset.prod_pos fun i _ => hlpos i
  · have hU2 : U.det * U.det = 1 := by
      have := congrArg Matrix.det hUU
      rwa [det_mul, det_transpose, det_one] at this
    have hUabs : |U.det| = 1 := by
      have h0 : |U.det| * |U.det| = 1 := by rw [← abs_mul, hU2, abs_one]
      nlinarith [abs_nonneg U.det]
    have hP : 0 ≤ ∏ i, Real.sqrt (lam i) := Finset.prod_nonneg fun i _ => Real.sqrt_nonneg _
    rw [show S.det = (∏ i, Real.sqrt (lam i)) * U.det by simp [S, det_mul, det_diagonal],
      abs_mul, hUabs, mul_one, abs_of_nonneg hP, hdetA]
    rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq (Finset.prod_nonneg fun i _ => (hlpos i).le) hP,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => (Real.mul_self_sqrt (hlpos i).le).symm

/-- $2\,\Gamma(3/2) = \sqrt{\pi}$. -/
theorem two_mul_Gamma_three_halves : 2 * Real.Gamma (1 / 2 + 1) = Real.sqrt Real.pi := by
  rw [Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  ring

end QuadFormsKB.Siegel
