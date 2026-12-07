import QuadFormsKB.Equiv.Mathlib
import QuadFormsKB.Literature.OMeara.Sec82DualAdapted
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! The pseudo-basis of the half-polar dual, in the coordinates of
the ambient Gram used for the Tamagawa product. -/

noncomputable section

open Matrix
open scoped Matrix

namespace LocalDensityMass.MassFormula

open QuadFormsKB (QuadForm)
open QuadFormsKB.OMeara (bil dual dual_eq_of_adapted)

variable {F : Type*} [Field F] [Invertible (2 : F)] {n : ℕ}

/-- The half-polar pairing of Hanke's quadratic form has the source Gram.
The polar-to-Hessian calculation is the one in QuadFormsKB's Sec103Five. -/
theorem bilinear_eq_gram (Q : QuadForm F n)
    (H : Matrix (Fin n) (Fin n) F) (hQ : Q.hessian = (2 : F) • H)
    (x y : Fin n → F) :
    bil Q.toQuadraticForm x y = H.toBilin' x y := by
  rw [QuadFormsKB.OMeara.bil_eq_half, QuadForm.toQuadraticForm_apply,
    QuadForm.toQuadraticForm_apply, QuadForm.toQuadraticForm_apply]
  have hp := QuadForm.polar_eq_hessian F Q x y
  have hmap : Q.hessian.map (algebraMap F F) = Q.hessian := by
    ext i j
    simp
  rw [hmap, hQ] at hp
  unfold QuadForm.eval
  rw [hp, Matrix.toBilin'_apply', Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_div_cancel_left₀ _ (two_ne_zero' F)

private theorem pairing_columns (H P W : Matrix (Fin n) (Fin n) F) (i j : Fin n) :
    H.toBilin' (P.col i) (W.col j) = (Pᵀ * H * W) i j := by
  simp only [Matrix.toBilin'_apply', Matrix.col_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- O'Meara's dual of a full lattice presented by the columns of
`P` has the inverse coefficient ideals and the columns of `H⁻¹ (Pᵀ)⁻¹`.
The same dual matrix cancels the two determinant factors. -/
theorem dual_eq_pseudobasis {R : Type*} [CommRing R] [IsDedekindDomain R]
    [Algebra R F] [IsFractionRing R F]
    (Q : QuadForm F n) (H : Matrix (Fin n) (Fin n) F)
    (hQ : Q.hessian = (2 : F) • H) (hH : IsUnit H.det)
    (P : GL (Fin n) F) (a : Fin n → Submodule R F)
    (ha : ∀ i, (a i).FG ∧ a i ≠ ⊥) :
    let W := H⁻¹ * (P.valᵀ)⁻¹
    dual Q.toQuadraticForm (⨆ i, a i • Submodule.span R {P.val.col i}) =
      (⨆ i, (1 / a i) • Submodule.span R {W.col i}) ∧
    P.val.det * W.det * H.det = 1 := by
  let W := H⁻¹ * (P.valᵀ)⁻¹
  change dual Q.toQuadraticForm (⨆ i, a i • Submodule.span R {P.val.col i}) =
    (⨆ i, (1 / a i) • Submodule.span R {W.col i}) ∧ P.val.det * W.det * H.det = 1
  have hPdet := (Matrix.isUnit_iff_isUnit_det P.val).mp P.isUnit
  have hPtr : IsUnit (P.valᵀ).det := by simpa only [Matrix.det_transpose] using hPdet
  have hpair : P.valᵀ * H * W = 1 := by
    dsimp only [W]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc H, Matrix.mul_nonsing_inv _ hH,
      Matrix.one_mul, Matrix.mul_nonsing_inv _ hPtr]
  have hli : LinearIndependent F P.val.col := Matrix.linearIndependent_col_iff_isUnit.mpr P.isUnit
  have hsp : Submodule.span F (Set.range P.val.col) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank' (by simp [Module.finrank_pi])
  have hW (j : Fin n) : W.col j ∈ Submodule.span F (Set.range P.val.col) := by
    rw [hsp]
    exact Submodule.mem_top
  refine ⟨dual_eq_of_adapted Q.toQuadraticForm P.val.col hli a ha W.col hW
    (fun i j => ?_), ?_⟩
  · rw [bilinear_eq_gram Q H hQ, pairing_columns, hpair, Matrix.one_apply]
  · have hdet := congrArg Matrix.det hpair
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hdet
    simpa only [mul_right_comm P.val.det W.det H.det] using hdet

end LocalDensityMass.MassFormula
