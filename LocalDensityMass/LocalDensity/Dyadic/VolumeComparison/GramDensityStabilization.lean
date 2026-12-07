import LocalDensityMass.LocalDensity.Dyadic.Density
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! Premises for the all-matrix Gram counting application of Hanke's
quadratic counting Hensel theorem. This file does not identify quadratic-form
coefficient counts with Gram counts and does not yet prove stabilization. -/
noncomputable section
namespace LocalDensityMass.BasedLattice

variable {A F : Type*} [CommRing A] [IsDomain A] [Field F]
    [Algebra A F] [IsFractionRing A F] {n : ℕ} (L : BasedLattice A F n)

/-- Independent upper entries of a symmetric Gram matrix. -/
abbrev GramUpperIndex (n : ℕ) := {p : Fin n × Fin n // p.1 ≤ p.2}

/-- Gram map on all integral matrices. -/
def gramValue (X : Matrix (Fin n) (Fin n) A) : Matrix (Fin n) (Fin n) A :=
  X.transpose * L.gram * X

/-- Upper coordinates, with no factor of two on off-diagonal entries. -/
def gramUpperValue (X : Matrix (Fin n) (Fin n) A) : GramUpperIndex n → A :=
  fun p => L.gramValue X p.val.1 p.val.2

/-- The integral differential at a matrix X. -/
def gramDerivative (X : Matrix (Fin n) (Fin n) A) :
    Matrix (Fin n) (Fin n) A →ₗ[A] Matrix (Fin n) (Fin n) A where
  toFun W := W.transpose * L.gram * X + X.transpose * L.gram * W
  map_add' W V := by
    simp only [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]
    abel
  map_smul' a W := by
    simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_add]
    rfl

/-- Exact quadratic Taylor identity before any quotient or chosen lift. -/
theorem gramValue_taylor (X W : Matrix (Fin n) (Fin n) A) (c : A) :
    L.gramValue (X + c • W) = L.gramValue X +
      c • L.gramDerivative X W + c ^ 2 • L.gramValue W := by
  change (X + c • W).transpose * L.gram * (X + c • W) =
    X.transpose * L.gram * X +
      c • (W.transpose * L.gram * X + X.transpose * L.gram * W) +
      c ^ 2 • (W.transpose * L.gram * W)
  simp only [Matrix.transpose_add, Matrix.transpose_smul, Matrix.add_mul,
    Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul, pow_two]
  abel

/-- Upper-coordinate differential for the Hanke application, on the matrix domain. -/
def gramUpperDerivative (X : Matrix (Fin n) (Fin n) A) :
    Matrix (Fin n) (Fin n) A →ₗ[A] (GramUpperIndex n → A) where
  toFun W p := L.gramDerivative X W p.val.1 p.val.2
  map_add' W V := by
    funext p
    exact congrArg (fun T : Matrix (Fin n) (Fin n) A => T p.val.1 p.val.2)
      ((L.gramDerivative X).map_add W V)
  map_smul' a W := by
    funext p
    exact congrArg (fun T : Matrix (Fin n) (Fin n) A => T p.val.1 p.val.2)
      ((L.gramDerivative X).map_smul a W)

/-- The upper Gram coordinates satisfy the same quadratic Taylor law. -/
theorem gramUpperValue_taylor (X W : Matrix (Fin n) (Fin n) A) (c : A) :
    L.gramUpperValue (X + c • W) = L.gramUpperValue X +
      c • L.gramUpperDerivative X W + c ^ 2 • L.gramUpperValue W := by
  funext p
  exact congrArg (fun T : Matrix (Fin n) (Fin n) A => T p.val.1 p.val.2)
    (L.gramValue_taylor X W c)

/-- The full Gram map remains symmetric, including at singular matrices. -/
theorem gramValue_isSymm (X : Matrix (Fin n) (Fin n) A) :
    (L.gramValue X).IsSymm := by
  change (X.transpose * L.gram * X).transpose = X.transpose * L.gram * X
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, L.gram_symmetric.eq]
  exact (Matrix.mul_assoc _ _ _).symm

/-- An explicit integral derivative preimage, before the valuation/unit adjustment.
No invertibility of X, division by two or caller image certificate is used. -/
theorem gramDerivative_adjugate (X S : Matrix (Fin n) (Fin n) A)
    (hS : S.IsSymm) :
    L.gramDerivative X (X * (L.gramValue X).adjugate * S) =
      (2 * (L.gramValue X).det) • S := by
  let H := L.gramValue X
  have hH : H.IsSymm := L.gramValue_isSymm X
  have hleft : (X * H.adjugate * S).transpose * L.gram * X = H.det • S := by
    calc
      _ = S.transpose * H.adjugate.transpose * (X.transpose * L.gram * X) := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = S * (H.adjugate * H) := by rw [hS.eq, hH.adjugate.eq, Matrix.mul_assoc]; rfl
      _ = H.det • S := by rw [Matrix.adjugate_mul, Matrix.mul_smul, Matrix.mul_one]
  have hright : X.transpose * L.gram * (X * H.adjugate * S) = H.det • S := by
    calc
      _ = (H * H.adjugate) * S := by simp only [H, gramValue, Matrix.mul_assoc]
      _ = H.det • S := by rw [Matrix.mul_adjugate, Matrix.smul_mul, Matrix.one_mul]
  change (X * H.adjugate * S).transpose * L.gram * X +
    X.transpose * L.gram * (X * H.adjugate * S) = (2 * H.det) • S
  rw [hleft, hright, ← add_smul]
  congr 1
  ring

end LocalDensityMass.BasedLattice
