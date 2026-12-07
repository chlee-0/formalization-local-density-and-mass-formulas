module

public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Symmetric

/-! The strict analytic differential of the matrix Gram map.

The source and target use their ordinary entry coordinates. The symmetric
target is specified by the transpose equation. No measure, chart
pushforward or change of variables assertion is assumed here.
-/

@[expose] public noncomputable section

open scoped BigOperators Matrix.Norms.Elementwise

namespace LocalDensity.GramMapDifferential

variable {K : Type*} [NontriviallyNormedField K] {n : ℕ}

local notation "M" => Matrix (Fin n) (Fin n) K

/-- The continuous linear differential in the matrix entries. -/
def gramDerivative (G X : M) : M →L[K] M where
  toFun H := H.transpose * G * X + X.transpose * G * H
  map_add' := by
    intro H J
    simp only [Matrix.transpose_add, add_mul, mul_add]
    abel
  map_smul' := by
    intro a H
    simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_add,
      RingHom.id_apply]
  cont :=
    ((continuous_id.matrix_transpose.matrix_mul continuous_const).matrix_mul
      continuous_const).add (continuous_const.matrix_mul continuous_id)

@[simp]
theorem gramDerivative_apply (G X H : M) :
    gramDerivative G X H = H.transpose * G * X + X.transpose * G * H := rfl

/-- This is the strict Frechet derivative, over the normed field,
of the Gram map, not only its square-zero expansion. -/
theorem hasStrictFDerivAt_gram (G X : M) :
    HasStrictFDerivAt (fun Z : M => Z.transpose * G * Z) (gramDerivative G X) X := by
  classical
  let ev (i j : Fin n) : M →L[K] K :=
    (ContinuousLinearMap.proj j : (Fin n → K) →L[K] K).comp
      (ContinuousLinearMap.proj i : (Fin n → Fin n → K) →L[K] (Fin n → K))
  have hev (i j : Fin n) : HasStrictFDerivAt (fun Z : M => Z i j) (ev i j) X :=
    (ev i j).hasStrictFDerivAt
  apply hasStrictFDerivAt_pi''
  intro i
  apply hasStrictFDerivAt_pi''
  intro j
  have h := HasStrictFDerivAt.sum (u := Finset.univ) (fun b _ =>
    ((HasStrictFDerivAt.sum (u := Finset.univ) (fun a _ =>
      (hev a i).mul_const (G a b))).mul (hev b j)))
  convert h using 1
  · funext Z
    simp [Matrix.mul_apply, Matrix.transpose_apply]
  · ext H
    simp only [sum_apply, add_apply, smul_apply, Finset.sum_apply]
    change (H.transpose * G * X + X.transpose * G * H) i j =
      ∑ b, ((∑ a, X a i * G a b) * H b j + X b j * ∑ a, G a b * H a i)
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
    simp only [mul_comm, mul_left_comm, mul_assoc, add_comm]

/-- Subtracting the prescribed Gram does not change the strict derivative. -/
theorem hasStrictFDerivAt_gramError (G X : M) :
    HasStrictFDerivAt (fun Z : M => Z.transpose * G * Z - G)
      (gramDerivative G X) X :=
  (hasStrictFDerivAt_gram G X).sub_const G

/-- Every differential value is symmetric when the Gram is. -/
theorem gramDerivative_symmetric (G X H : M) (hG : G.IsSymm) :
    (gramDerivative G X H).IsSymm := by
  change (H.transpose * G * X + X.transpose * G * H).transpose =
    H.transpose * G * X + X.transpose * G * H
  simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose,
    hG.eq, Matrix.mul_assoc, add_comm]

/-- A continuous linear section on symmetric directions. Its inverse matrix
is taken over the base-field and does not assert an integral section. -/
def gramDerivativeRightInverse (G X : M) : M →L[K] M where
  toFun Y := (2 : K)⁻¹ • ((X.transpose * G)⁻¹ * Y)
  map_add' := by intros; simp only [mul_add, smul_add]
  map_smul' := by
    intro a Y
    change (2 : K)⁻¹ • ((X.transpose * G)⁻¹ * (a • Y)) =
      a • ((2 : K)⁻¹ • ((X.transpose * G)⁻¹ * Y))
    rw [Matrix.mul_smul, smul_comm]
  cont := (continuous_const : Continuous (fun _ : M => (2 : K)⁻¹)).smul
    (continuous_const.matrix_mul continuous_id)

@[simp]
theorem gramDerivativeRightInverse_apply (G X Y : M) :
    gramDerivativeRightInverse G X Y = (2 : K)⁻¹ • ((X.transpose * G)⁻¹ * Y) := rfl

/-- The section solves every symmetric target, including rank zero. -/
theorem gramDerivative_rightInverse (G X Y : M) (hG : G.IsSymm)
    (hGX : IsUnit (X.transpose * G).det) (hTwo : (2 : K) ≠ 0) (hY : Y.IsSymm) :
    gramDerivative G X (gramDerivativeRightInverse G X Y) = Y := by
  have hHalf : X.transpose * G * gramDerivativeRightInverse G X Y = (2 : K)⁻¹ • Y := by
    rw [gramDerivativeRightInverse_apply, Matrix.mul_smul,
      ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hGX, one_mul]
  have hOther : (gramDerivativeRightInverse G X Y).transpose * G * X =
      (2 : K)⁻¹ • Y := by
    have h := congrArg Matrix.transpose hHalf
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_smul,
      hG.eq, hY.eq, Matrix.mul_assoc] using h
  rw [gramDerivative_apply, hHalf, hOther, ← add_smul]
  have hScalar : (2 : K)⁻¹ + (2 : K)⁻¹ = 1 := by
    rw [← two_mul, mul_inv_cancel₀ hTwo]
  rw [hScalar, one_smul]

/-- The strict derivative attains exactly the full symmetric target. -/
theorem gramDerivative_range_iff (G X Y : M) (hG : G.IsSymm)
    (hGX : IsUnit (X.transpose * G).det) (hTwo : (2 : K) ≠ 0) :
    (∃ H : M, gramDerivative G X H = Y) ↔ Y.IsSymm := by
  constructor
  · rintro ⟨H, rfl⟩
    exact gramDerivative_symmetric G X H hG
  · intro hY
    exact ⟨gramDerivativeRightInverse G X Y, gramDerivative_rightInverse G X Y hG hGX hTwo hY⟩

/-- The hypothesis of the section follows from the two invertible
matrices. No right inverse is needed. -/
theorem gramDerivative_rightInverse_of_det (G X Y : M) (hG : G.IsSymm)
    (hGdet : G.det ≠ 0) (hXdet : X.det ≠ 0) (hTwo : (2 : K) ≠ 0) (hY : Y.IsSymm) :
    gramDerivative G X (gramDerivativeRightInverse G X Y) = Y := by
  apply gramDerivative_rightInverse G X Y hG _ hTwo hY
  rw [Matrix.det_mul, Matrix.det_transpose]
  exact isUnit_iff_ne_zero.mpr (mul_ne_zero hXdet hGdet)

/-- Left translating a direction uses the Gram at the same point. -/
theorem gramDerivative_leftTranslate (G X H : M) :
    gramDerivative G X (X * H) =
      H.transpose * (X.transpose * G * X) + (X.transpose * G * X) * H := by
  simp only [gramDerivative_apply, Matrix.transpose_mul, Matrix.mul_assoc]

/-- At an isometry, the analytic tangent kernel is precisely the
left translate of the skew-adjoint equation. -/
theorem gramDerivative_isometry_kernel (G X H : M) (hX : X.transpose * G * X = G) :
    gramDerivative G X (X * H) = 0 ↔ H.transpose * G + G * H = 0 := by
  rw [gramDerivative_leftTranslate, hX]

end LocalDensity.GramMapDifferential
