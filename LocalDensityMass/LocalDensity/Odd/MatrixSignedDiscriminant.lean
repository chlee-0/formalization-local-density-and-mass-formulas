import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.QuadraticForm.RegularFormClass.Discriminant

open TauCeti
open scoped Classical

namespace Matrix

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι] [Invertible (2 : K)]

private theorem associated_toQuadraticForm'_eq_toBilin' (S : Matrix ι ι K)
    (hS : S.IsSymm) : S.toQuadraticForm'.associated = S.toBilin' := by
  have hB := Matrix.isSymm_toBilin'_iff_isSymm.mpr hS
  exact QuadraticMap.associated_left_inverse K (LinearMap.BilinForm.isSymm_def.mp hB)

/-- A symmetric matrix of nonzero determinant gives a regular quadratic form. -/
theorem toQuadraticForm'_nondegenerate_of_det_ne_zero (S : Matrix ι ι K)
    (hS : S.IsSymm) (hd : S.det ≠ 0) : S.toQuadraticForm'.Nondegenerate := by
  rw [← QuadraticMap.nondegenerate_associated_iff, associated_toQuadraticForm'_eq_toBilin' S hS]
  exact LinearMap.BilinForm.nondegenerate_toBilin'_of_det_ne_zero' S hd

private theorem discr_toQuadraticForm'_eq_det (S : Matrix ι ι K) (hS : S.IsSymm) :
    S.toQuadraticForm'.discr (Pi.basisFun K ι) = S.det := by
  rw [QuadraticForm.discr_eq_discr', QuadraticForm.discr', QuadraticForm.toMatrix',
    associated_toQuadraticForm'_eq_toBilin' S hS]
  exact congrArg Matrix.det (LinearMap.BilinForm.toMatrix'_toBilin' S)

private theorem choose_two_even (r : ℕ) : (2 * r).choose 2 = r + 2 * (r * (r - 1)) := by
  cases r with
  | zero => decide
  | succ r =>
    change (2 * (r + 1)).choose 2 = (r + 1) + 2 * ((r + 1) * r)
    rw [Nat.choose_two_right, mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0 < 2),
      show 2 * (r + 1) - 1 = 2 * r + 1 by omega]
    ring

private theorem squareClass_eq_zero_iff_quadraticChar [Fintype K] (a : Kˣ) :
    squareClass a = 0 ↔ quadraticChar K (a : K) = 1 := by
  rw [squareClass_eq_zero_iff, quadraticChar_one_iff_isSquare a.ne_zero]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨(x : K), congrArg Units.val hx⟩
  · rintro ⟨x, hx⟩
    have hx0 : x ≠ 0 := fun h => a.ne_zero (by simpa [h] using hx)
    exact ⟨Units.mk0 x hx0, Units.ext hx⟩

/-- The signed discriminant in even rank is represented by `(-1)^r * det S`. -/
theorem signedDiscr_toQuadraticForm'_eq_zero_iff [Fintype K]
    (S : Matrix ι ι K) (hS : S.IsSymm) (hd : S.det ≠ 0)
    (r : ℕ) (hr : Fintype.card ι = 2 * r) (hQ : S.toQuadraticForm'.Nondegenerate) :
    (formClass S.toQuadraticForm' hQ).signedDiscr = 0 ↔
      quadraticChar K ((-1) ^ r * S.det) = 1 := by
  let d := Units.mk0 S.det hd
  have hdiscr : (d : K) = S.toQuadraticForm'.discr (Pi.basisFun K ι) :=
    (discr_toQuadraticForm'_eq_det S hS).symm
  have hdim : Module.finrank K (ι → K) = 2 * r :=
    (Module.finrank_fintype_fun_eq_card K).trans hr
  rw [RegularFormClass.signedDiscr_eq_sign_add_discr, rank_formClass, hdim,
    discr_formClass_eq_squareClass _ hQ _ hdiscr, ← squareClass_pow, ← squareClass_mul,
    choose_two_even, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
  simpa [d, Units.val_pow_eq_pow_val] using
    (squareClass_eq_zero_iff_quadraticChar ((-1 : Kˣ) ^ r * d))

end Matrix
