import LocalDensityMass.Geometry.Smoothening.NaiveOrthogonalGroup
import LocalDensityMass.Foundations.LatticeTheory.IntegralSymmetrization
import Mathlib.Data.Fintype.Sum
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Bilinear
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.StdBasis

/-! Pointwise translation of the relative determinant along the Gram fibre. -/

noncomputable section

open Matrix
open scoped Matrix Kronecker

namespace LocalDensityMass.BasedLattice

universe u

variable {A F : Type u} [CommRing A] [IsDomain A] [Field F]
  [Algebra A F] [IsFractionRing A F] {n : ℕ} (L : BasedLattice A F n)

local notation "Mat" => Matrix (Fin n) (Fin n) F
local notation "Sym" => VolumeMatrices.symmetricLattice F n
local notation "G" => L.gram.map (algebraMap A F)
local notation "Point" => NaiveOrthogonal.Point L.gram F

/-- The full symmetric differential of the Gram map at a generic point. -/
def gramFibreDerivative (x : Point) : Mat →ₗ[F] Sym :=
  (VolumeMatrices.symMap F n).comp (mulLeftLinearMap (Fin n) F (x.matrix.transpose * G))

/-- Left multiplication by an isometry intertwines the Gram differentials. -/
theorem gramFibreDerivative_left (g x : Point) (N : Mat) :
    L.gramFibreDerivative (g * x) (g.matrix * N) = L.gramFibreDerivative x N := by
  change VolumeMatrices.symMap F n (((g.matrix * x.matrix).transpose * G) *
    (g.matrix * N)) = VolumeMatrices.symMap F n ((x.matrix.transpose * G) * N)
  have h : ((g.matrix * x.matrix).transpose * G) * (g.matrix * N) =
      (x.matrix.transpose * (g.matrix.transpose * G * g.matrix)) * N := by
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  rw [h, g.gram_eq]

/-- In characteristic zero the whole symmetric target has a lift at every point. -/
theorem gramFibreDerivative_surjective [CharZero F] (x : Point) :
    Function.Surjective (L.gramFibreDerivative x) := by
  intro S
  let W : Mat := (2 : F)⁻¹ • (G⁻¹ * S.val)
  refine ⟨x.matrix * W, ?_⟩
  have h := L.gramFibreDerivative_left x (1 : Point) W
  rw [mul_one] at h
  rw [h]
  have hGW : G * W = (2 : F)⁻¹ • S.val := by
    dsimp only [W]
    rw [Matrix.mul_smul, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr L.generic_det_ne_zero), one_mul]
  apply Subtype.ext
  simp only [gramFibreDerivative, NaiveOrthogonal.Point.one_matrix, Matrix.transpose_one,
    Matrix.one_mul, LinearMap.comp_apply]
  change G * W + (G * W).transpose = S.val
  rw [hGW, Matrix.transpose_smul, S.property, ← add_smul, ← two_mul,
    mul_inv_cancel₀ two_ne_zero, one_smul]

/-- The ambient left action multiplies the determinant by one copy per column. -/
theorem gramFibreLeftMatrix_det (g : Mat) :
    LinearMap.det (mulLeftLinearMap (Fin n) F g) = g.det ^ n := by
  classical
  let b := Matrix.stdBasis F (Fin n) (Fin n)
  have hc (X : Mat) (i j : Fin n) : b.repr X (i, j) = X i j := by
    change ((Pi.basis (fun _ : Fin n => Pi.basisFun F (Fin n))).reindex
      (Equiv.sigmaEquivProd _ _)).repr ((Matrix.ofLinearEquiv F).symm X) (i, j) = X i j
    simpa only [Module.Basis.repr_reindex_apply, Pi.basis_repr, Pi.basisFun_repr,
      Equiv.sigmaEquivProd_symm_apply] using
      (show ((Matrix.ofLinearEquiv F).symm X) i j = X i j from rfl)
  have hm : LinearMap.toMatrix b b (mulLeftLinearMap (Fin n) F g) =
      g ⊗ₖ (1 : Mat) := by
    ext ⟨i, j⟩ ⟨k, l⟩
    rw [LinearMap.toMatrix_apply, hc]
    change (g * (Matrix.stdBasis F (Fin n) (Fin n) (k, l))) i j = _
    rw [Matrix.stdBasis_eq_single]
    by_cases h : j = l
    · subst j
      simp [Matrix.mul_single_apply_same]
    · rw [Matrix.mul_single_apply_of_ne (1 : F) k l i j h]
      simp [h]
  rw [← LinearMap.det_toMatrix b, hm, Matrix.det_kronecker]
  simp

/-- Both determinant components are retained by the full matrix equation. -/
theorem gramFibrePoint_det_sq (g : Point) : g.matrix.det ^ 2 = 1 := by
  have h := congrArg Matrix.det g.gram_eq
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at h
  apply mul_right_cancel₀ L.generic_det_ne_zero
  calc
    g.matrix.det ^ 2 * Matrix.det G = g.matrix.det * Matrix.det G * g.matrix.det := by
      rw [pow_two]
      ac_rfl
    _ = Matrix.det G := h
    _ = 1 * Matrix.det G := (one_mul _).symm

variable {ι σ : Type u} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
  (matrixBasis : Module.Basis (ι ⊕ σ) F (Matrix (Fin n) (Fin n) F))
  (formsBasis : Module.Basis σ F (VolumeMatrices.symmetricLattice F n))

include matrixBasis formsBasis

/-- The matrix determinant divided by the determinant on the quotient columns.
For an adapted frame the first columns are tangent and the last columns lift
a basis of the symmetric target. -/
def gramFibreRelativeEvaluation (x : Point) (columns : ι ⊕ σ → Mat) : F :=
  matrixBasis.det columns /
    formsBasis.det (fun j => L.gramFibreDerivative x (columns (Sum.inr j)))

/-- Translation leaves the quotient determinant fixed and scales the matrix determinant. -/
theorem gramFibreRelativeEvaluation_left (g x : Point) (columns : ι ⊕ σ → Mat) :
    L.gramFibreRelativeEvaluation matrixBasis formsBasis (g * x)
      (fun i => g.matrix * columns i) =
    g.matrix.det ^ n * L.gramFibreRelativeEvaluation matrixBasis formsBasis x columns := by
  have hm : matrixBasis.det (fun i => g.matrix * columns i) =
      g.matrix.det ^ n * matrixBasis.det columns := by
    exact (matrixBasis.det_comp (mulLeftLinearMap (Fin n) F g.matrix) columns).trans
      (congrArg (fun z => z * matrixBasis.det columns) (gramFibreLeftMatrix_det g.matrix))
  simp only [gramFibreRelativeEvaluation, L.gramFibreDerivative_left, hm, mul_div_assoc]

/-- Divide by the determinant character on the orthogonal group. -/
def gramFibreInvariantEvaluation (x : Point) (columns : ι ⊕ σ → Mat) : F :=
  (x.matrix.det ^ n)⁻¹ * L.gramFibreRelativeEvaluation matrixBasis formsBasis x columns

/-- The normalized evaluation is invariant under every generic point. -/
theorem gramFibreInvariantEvaluation_left (g x : Point) (columns : ι ⊕ σ → Mat) :
    L.gramFibreInvariantEvaluation matrixBasis formsBasis (g * x)
      (fun i => g.matrix * columns i) =
    L.gramFibreInvariantEvaluation matrixBasis formsBasis x columns := by
  have hg : g.matrix.det ≠ 0 := by
    intro hz
    simpa [hz] using L.gramFibrePoint_det_sq g
  simp only [gramFibreInvariantEvaluation, L.gramFibreRelativeEvaluation_left,
    NaiveOrthogonal.Point.mul_matrix, Matrix.det_mul, mul_pow, _root_.mul_inv_rev]
  calc
    _ = ((g.matrix.det ^ n)⁻¹ * g.matrix.det ^ n) *
        ((x.matrix.det ^ n)⁻¹ * L.gramFibreRelativeEvaluation matrixBasis formsBasis x columns) := by
      ac_rfl
    _ = _ := by rw [inv_mul_cancel₀ (pow_ne_zero _ hg), one_mul]

theorem gramFibreInvariantEvaluation_one (columns : ι ⊕ σ → Mat) :
    L.gramFibreInvariantEvaluation matrixBasis formsBasis 1 columns =
      L.gramFibreRelativeEvaluation matrixBasis formsBasis 1 columns := by
  simp [gramFibreInvariantEvaluation]

/-- The normalized and raw evaluations differ by a square-one factor. -/
theorem gramFibreInvariantEvaluation_sq (x : Point) (columns : ι ⊕ σ → Mat) :
    (L.gramFibreInvariantEvaluation matrixBasis formsBasis x columns) ^ 2 =
      (L.gramFibreRelativeEvaluation matrixBasis formsBasis x columns) ^ 2 := by
  have hx : ((x.matrix.det ^ n)⁻¹) ^ 2 = 1 := by
    rw [inv_pow, ← pow_mul, mul_comm n 2, pow_mul, L.gramFibrePoint_det_sq, one_pow, inv_one]
  rw [gramFibreInvariantEvaluation, mul_pow, hx, one_mul]

end LocalDensityMass.BasedLattice
