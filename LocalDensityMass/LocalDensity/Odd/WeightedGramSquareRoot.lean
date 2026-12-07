import LocalDensityMass.LocalDensity.Odd.WeightedGramAdjoint
import LocalDensityMass.LocalDensity.Odd.NilpotentSquareRoot

/-! The finite square root in the algebra of independent weighted entries. -/

noncomputable section

open LocalDensityMass Polynomial
open scoped BigOperators Matrix

namespace LocalDensity.Odd.JordanBasis

variable {A F : Type*} [CommRing A] [IsDomain A] [Field F]
  [Algebra A F] [IsFractionRing A F] {n : ℕ}
  {L : BasedLattice A F n} {π : A} (J : JordanBasis L π)
  {R : Type*} [CommRing R] [Algebra A R]

/-- The independent block coordinates equipped with weighted multiplication. -/
def WeightedEndCoordinates (R : Type*) := J.BlockCoordinates R

/-- Read the independent entries of a weighted algebra element. -/
def weightedEndEntries (x : J.WeightedEndCoordinates R) : J.BlockCoordinates R := x

instance : AddCommGroup (J.WeightedEndCoordinates R) :=
  inferInstanceAs (AddCommGroup (J.BlockCoordinates R))

private theorem weightedMul_zero_left (x : J.BlockCoordinates R) :
    J.weightedMul 0 x = 0 := by
  funext i j
  rw [J.weightedMul_apply]
  simp

private theorem weightedMul_zero_right (x : J.BlockCoordinates R) :
    J.weightedMul x 0 = 0 := by
  funext i j
  rw [J.weightedMul_apply]
  simp

private theorem weightedMul_add_right (x y z : J.BlockCoordinates R) :
    J.weightedMul x (y + z) = J.weightedMul x y + J.weightedMul x z := by
  funext i j
  simp only [J.weightedMul_apply, Pi.add_apply, Matrix.mul_add, smul_add, Finset.sum_add_distrib]

private theorem weightedMul_add_left (x y z : J.BlockCoordinates R) :
    J.weightedMul (x + y) z = J.weightedMul x z + J.weightedMul y z := by
  funext i j
  simp only [J.weightedMul_apply, Pi.add_apply, Matrix.add_mul, smul_add, Finset.sum_add_distrib]

private theorem weightedMul_smul_left (r : R) (x y : J.BlockCoordinates R) :
    J.weightedMul (r • x) y = r • J.weightedMul x y := by
  funext i j
  simp only [J.weightedMul_apply, Pi.smul_apply, Matrix.smul_mul, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ext a b
  simp only [Matrix.smul_apply, smul_eq_mul]
  ring

private theorem weightedMul_smul_right (r : R) (x y : J.BlockCoordinates R) :
    J.weightedMul x (r • y) = r • J.weightedMul x y := by
  funext i j
  simp only [J.weightedMul_apply, Pi.smul_apply, Matrix.mul_smul, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ext a b
  simp only [Matrix.smul_apply, smul_eq_mul]
  ring

instance : Ring (J.WeightedEndCoordinates R) where
  toAddCommGroup := inferInstanceAs (AddCommGroup (J.WeightedEndCoordinates R))
  one := J.blockIdentity
  mul := J.weightedMul
  mul_assoc := J.weightedMul_assoc
  one_mul := J.blockIdentity_weightedMul
  mul_one := J.weightedMul_blockIdentity
  zero_mul := J.weightedMul_zero_left
  mul_zero := J.weightedMul_zero_right
  left_distrib := J.weightedMul_add_right
  right_distrib := J.weightedMul_add_left

instance : Module R (J.WeightedEndCoordinates R) :=
  inferInstanceAs (Module R (J.BlockCoordinates R))

instance : Algebra R (J.WeightedEndCoordinates R) :=
  Algebra.ofModule J.weightedMul_smul_left J.weightedMul_smul_right

/-- Powers of a scalar multiple use the same central scalars as the coordinates. -/
theorem weightedEndCoordinates_smul_pow (r : R) (x : J.WeightedEndCoordinates R)
    (k : ℕ) : (r • x) ^ k = r ^ k • x ^ k := by
  have h : Commute (algebraMap R (J.WeightedEndCoordinates R) r) x := Algebra.commutes r x
  rw [Algebra.smul_def, h.mul_pow, ← map_pow, ← Algebra.smul_def]

/-- Evaluate the finite root polynomial on the weighted defect. -/
def weightedNilpotentSquareRoot (half : R) (x : J.WeightedEndCoordinates R)
    (k : ℕ) : J.WeightedEndCoordinates R :=
  aeval x (nilpotentSquareRootPolynomial half k)

/-- The weighted square is exactly one plus the defect. -/
theorem weightedNilpotentSquareRoot_mul_self {half : R} (hhalf : half + half = 1)
    (x : J.WeightedEndCoordinates R) (k : ℕ) (hx : x ^ (k + 1) = 0) :
    J.weightedMul (J.weightedEndEntries (J.weightedNilpotentSquareRoot half x k))
        (J.weightedEndEntries (J.weightedNilpotentSquareRoot half x k)) =
      (J.blockIdentity : J.BlockCoordinates R) + J.weightedEndEntries x := by
  have h := aeval_nilpotentSquareRootPolynomial_sq hhalf x k hx
  rw [pow_two] at h
  exact congrArg (J.weightedEndEntries (R := R)) h

/-- The root lies in the determinant open of weighted units. -/
theorem weightedNilpotentSquareRoot_det_isUnit {half : R} (hhalf : half + half = 1)
    (x : J.WeightedEndCoordinates R) (k : ℕ) (hx : x ^ (k + 1) = 0) :
    IsUnit (J.weightedUnitDet (J.weightedNilpotentSquareRoot half x k)) := by
  have h : IsUnit (J.weightedNilpotentSquareRoot half x k) :=
    isUnit_aeval_nilpotentSquareRootPolynomial hhalf x k hx
  exact (J.weightedUnitDet_isUnit_iff _).2
    ⟨(↑h.unit⁻¹ : J.WeightedEndCoordinates R), h.mul_val_inv, h.val_inv_mul⟩

private theorem weightedAdjoint_add_root (x y : J.BlockCoordinates R) :
    J.weightedAdjoint (x + y) = J.weightedAdjoint x + J.weightedAdjoint y := by
  funext i j a b
  simp only [weightedAdjoint, Pi.add_apply, Matrix.add_apply]
  ring

private theorem weightedAdjoint_sub_root (x y : J.BlockCoordinates R) :
    J.weightedAdjoint (x - y) = J.weightedAdjoint x - J.weightedAdjoint y := by
  funext i j a b
  simp only [weightedAdjoint, Pi.sub_apply, Matrix.sub_apply]
  ring

private theorem weightedAdjoint_smul_root (r : R) (x : J.BlockCoordinates R) :
    J.weightedAdjoint (r • x) = r • J.weightedAdjoint x := by
  funext i j a b
  simp only [weightedAdjoint, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private theorem weightedNilpotentSquareRoot_succ (half : R)
    (x : J.WeightedEndCoordinates R) (k : ℕ) :
    J.weightedNilpotentSquareRoot half x (k + 1) =
      J.weightedNilpotentSquareRoot half x k +
        half • (1 + x - J.weightedNilpotentSquareRoot half x k ^ 2) := by
  simp only [weightedNilpotentSquareRoot, nilpotentSquareRootPolynomial, map_add, map_one,
    aeval_X, map_sub, map_mul, map_pow, aeval_C]
  rw [← Algebra.commutes half _, ← Algebra.smul_def]

/-- The finite root of a self-adjoint defect is itself self-adjoint. -/
theorem weightedNilpotentSquareRoot_adjoint (half : R) (x : J.WeightedEndCoordinates R)
    (hx : J.weightedAdjoint (J.weightedEndEntries x) = J.weightedEndEntries x) (k : ℕ) :
    J.weightedAdjoint (J.weightedEndEntries (J.weightedNilpotentSquareRoot half x k)) =
      J.weightedEndEntries (J.weightedNilpotentSquareRoot half x k) := by
  induction k with
  | zero =>
    have h : J.weightedNilpotentSquareRoot half x 0 = 1 := by
      simp only [weightedNilpotentSquareRoot, nilpotentSquareRootPolynomial, map_one]
    rw [h]
    exact J.weightedAdjoint_blockIdentity (R := R)
  | succ k ih =>
    let p := J.weightedEndEntries (J.weightedNilpotentSquareRoot half x k)
    let y := J.weightedEndEntries x
    let I : J.BlockCoordinates R := J.blockIdentity
    have h : J.weightedEndEntries (J.weightedNilpotentSquareRoot half x (k + 1)) =
        p + half • (I + y - J.weightedMul p p) := by
      rw [J.weightedNilpotentSquareRoot_succ, pow_two]
      rfl
    rw [h, J.weightedAdjoint_add_root, J.weightedAdjoint_smul_root, J.weightedAdjoint_sub_root,
      J.weightedAdjoint_add_root, J.weightedAdjoint_weightedMul]
    have hI : J.weightedAdjoint I = I := J.weightedAdjoint_blockIdentity (R := R)
    change J.weightedAdjoint y = y at hx
    change J.weightedAdjoint p = p at ih
    rw [hI, hx, ih]

end LocalDensity.Odd.JordanBasis
