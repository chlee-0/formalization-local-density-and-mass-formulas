import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring

/-! Determinant identities for the diagonal perturbations in Lemma 7.2,
including the zero-dimensional trailing block. -/

namespace LocalDensityMass.PrincipalMinor

variable {R : Type*} [CommRing R]

/-- Add only to one diagonal entry of the matrix. -/
def addDiagonal {n : ℕ} (M : Matrix (Fin n) (Fin n) R) (i : Fin n) (a : R) :
    Matrix (Fin n) (Fin n) R := M.updateRow i (M i + Pi.single i a)

/-- Set only one diagonal entry of the matrix to zero. -/
def zeroDiagonal {n : ℕ} (M : Matrix (Fin n) (Fin n) R) (i : Fin n) :
    Matrix (Fin n) (Fin n) R := M.updateRow i (Function.update (M i) i 0)

private theorem addDiagonal_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) R)
    (i j k : Fin n) (a : R) :
    addDiagonal M i a j k = M j k + if j = i ∧ k = i then a else 0 := by
  by_cases hj : j = i <;> by_cases hk : k = i <;>
    simp [addDiagonal, Matrix.updateRow_apply, hj, hk]

private theorem zeroDiagonal_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) R)
    (i j k : Fin n) :
    zeroDiagonal M i j k = if j = i ∧ k = i then 0 else M j k := by
  by_cases hj : j = i <;> by_cases hk : k = i <;>
    simp [zeroDiagonal, Matrix.updateRow_apply, Function.update_apply, hj, hk]

/-- Laplace expansion along the row containing the changed diagonal entry. -/
theorem det_addDiagonal {n : ℕ} (M : Matrix (Fin (n+1)) (Fin (n+1)) R)
    (i : Fin (n+1)) (a : R) :
    (addDiagonal M i a).det =
      M.det + a * (M.submatrix i.succAbove i.succAbove).det := by
  have hself : M.updateRow i (M i) = M := by
    ext j k
    by_cases hj : j = i <;> simp [hj]
  unfold addDiagonal
  rw [Matrix.det_updateRow_add, hself]
  congr 1
  rw [Matrix.det_succ_row _ i]
  simp_rw [Matrix.updateRow_self, Matrix.submatrix_updateRow_succAbove]
  rw [Fintype.sum_eq_single i fun j hj => by
    rw [Pi.single_eq_of_ne hj, mul_zero, zero_mul]]
  rw [Pi.single_eq_same]
  have hsign : (-1 : R) ^ ((i : ℕ)+(i : ℕ)) = 1 := by
    rw [← Nat.two_mul, pow_mul]
    simp
  rw [hsign, one_mul]

/-- Two head perturbations, with both literal deleted principal minors. -/
theorem det_addTwoHeadDiagonals {n : ℕ}
    (M : Matrix (Fin (n+2)) (Fin (n+2)) R) (a b : R) :
    (addDiagonal (addDiagonal M 1 b) 0 a).det = M.det +
      a * (M.submatrix Fin.succ Fin.succ).det +
      b * (M.submatrix (1 : Fin (n+2)).succAbove (1 : Fin (n+2)).succAbove).det +
      a*b * (M.submatrix (Fin.succ ∘ Fin.succ) (Fin.succ ∘ Fin.succ)).det := by
  have hminor : (addDiagonal M 1 b).submatrix Fin.succ Fin.succ =
      addDiagonal (M.submatrix Fin.succ Fin.succ) 0 b := by
    ext j k
    simp only [Matrix.submatrix_apply, addDiagonal_apply]
    congr 1
    have hj : j.succ = (1 : Fin (n+2)) ↔ j = 0 := by
      change j.succ = (0 : Fin (n+1)).succ ↔ j = 0
      exact Fin.succ_inj
    have hk : k.succ = (1 : Fin (n+2)) ↔ k = 0 := by
      change k.succ = (0 : Fin (n+1)).succ ↔ k = 0
      exact Fin.succ_inj
    simp only [hj, hk]
  rw [det_addDiagonal, Fin.succAbove_zero, hminor,
    det_addDiagonal, det_addDiagonal, Fin.succAbove_zero,
    Matrix.submatrix_submatrix]
  ring

/-- The source k=1 identity on the matrix with its head diagonal zeroed. -/
theorem det_sub_det_zeroHead {n : ℕ}
    (M : Matrix (Fin (n+1)) (Fin (n+1)) R) :
    M.det - (zeroDiagonal M 0).det =
      M 0 0 * (M.submatrix Fin.succ Fin.succ).det := by
  have hrecover : addDiagonal (zeroDiagonal M 0) 0 (M 0 0) = M := by
    ext j k
    by_cases hj : j = 0 <;> by_cases hk : k = 0 <;>
      simp [addDiagonal_apply, zeroDiagonal_apply, hj, hk]
  have hminor : (zeroDiagonal M 0).submatrix Fin.succ Fin.succ =
      M.submatrix Fin.succ Fin.succ := by
    ext j k
    simp [Matrix.submatrix_apply, zeroDiagonal_apply]
  have h := det_addDiagonal (zeroDiagonal M 0) 0 (M 0 0)
  rw [hrecover, Fin.succAbove_zero, hminor] at h
  rw [h]
  ring

/-- The source k=2 identity, including det(empty)=1 when n=0. -/
theorem det_sub_det_zeroTwoHeads {n : ℕ}
    (M : Matrix (Fin (n+2)) (Fin (n+2)) R) :
    let M₀ := zeroDiagonal (zeroDiagonal M 0) 1
    M.det - M₀.det =
      M 0 0 * (M₀.submatrix Fin.succ Fin.succ).det +
      M 1 1 * (M₀.submatrix (1 : Fin (n+2)).succAbove
        (1 : Fin (n+2)).succAbove).det +
      M 0 0 * M 1 1 *
        (M.submatrix (Fin.succ ∘ Fin.succ) (Fin.succ ∘ Fin.succ)).det := by
  dsimp only
  let M₀ := zeroDiagonal (zeroDiagonal M 0) 1
  have hrecover : addDiagonal (addDiagonal M₀ 1 (M 1 1)) 0 (M 0 0) = M := by
    ext j k
    by_cases hj₀ : j = 0 <;> by_cases hk₀ : k = 0 <;>
      by_cases hj₁ : j = 1 <;> by_cases hk₁ : k = 1 <;>
        simp [M₀, addDiagonal_apply, zeroDiagonal_apply, hj₀, hk₀, hj₁, hk₁] at *
  have hminor : M₀.submatrix (Fin.succ ∘ Fin.succ) (Fin.succ ∘ Fin.succ) =
      M.submatrix (Fin.succ ∘ Fin.succ) (Fin.succ ∘ Fin.succ) := by
    ext j k
    have hj : j.succ.succ ≠ (1 : Fin (n+2)) := by
      change j.succ.succ ≠ (0 : Fin (n+1)).succ
      exact fun h => (Fin.succ_ne_zero j) (Fin.succ_inj.mp h)
    have hk : k.succ.succ ≠ (1 : Fin (n+2)) := by
      change k.succ.succ ≠ (0 : Fin (n+1)).succ
      exact fun h => (Fin.succ_ne_zero k) (Fin.succ_inj.mp h)
    simp [M₀, Matrix.submatrix_apply, zeroDiagonal_apply, Function.comp_def, hj, hk]
  have h := det_addTwoHeadDiagonals M₀ (M 0 0) (M 1 1)
  rw [hrecover, hminor] at h
  change M.det - M₀.det = _
  rw [h]
  ring

end LocalDensityMass.PrincipalMinor
