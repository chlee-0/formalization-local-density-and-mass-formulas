import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.Ring

/-! The finite coefficient comparison for the orthogonal specialization of Gan–Yu
Theorem 10.20. The source bilinear Gram and the polynomial coefficients are evaluated
on the same matrix, including on quotient rings in residue characteristic two. -/

namespace LocalDensityMass.MassFormula

open Matrix
open scoped Matrix

variable {R : Type*} [CommRing R] {n : ℕ}

/-- Polynomial coefficients of the symmetric bilinear Gram, in upper-triangular
order. The diagonal consists of the quadratic values. -/
def ganYuQuadraticCoefficients (H : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R :=
  fun i j => if i = j then H i i else if i < j then 2 * H i j else 0

/-- The coefficient equations in the column convention of QuadFormsKB's
`QuadForm.compMat`, with the values from `Q(x)=h(x,x)` and Hessian `2H`. -/
def ganYuColumnCoefficients (H X : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R :=
  fun i j =>
    if i = j then (fun l => X l i) ⬝ᵥ (H *ᵥ fun l => X l i)
    else if i < j then (fun l => X l i) ⬝ᵥ (((2 : R) • H) *ᵥ fun l => X l j)
    else 0

private theorem transpose_mul_gram_entry (H X : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    (Xᵀ * H * X) i j = (fun l => X l i) ⬝ᵥ (H *ᵥ fun l => X l j) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

/-- Pullback by `X` gives the same polynomial coefficients using the Gram
pullback and using the columns. -/
theorem ganYuColumnCoefficients_eq (H X : Matrix (Fin n) (Fin n) R) :
    ganYuColumnCoefficients H X = ganYuQuadraticCoefficients (Xᵀ * H * X) := by
  ext i j
  simp only [ganYuColumnCoefficients, ganYuQuadraticCoefficients]
  split_ifs
  · subst j
    exact (transpose_mul_gram_entry H X i i).symm
  · rw [← transpose_mul_gram_entry, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply,
      smul_eq_mul]
  · rfl

/-- The normalizations use the same scalar map on each coefficient, so the
comparison specializes to the literal coefficient quotients. -/
theorem ganYuQuadraticCoefficients_map {S : Type*} [CommRing S] (f : R →+* S)
    (H : Matrix (Fin n) (Fin n) R) :
    (ganYuQuadraticCoefficients H).map f = ganYuQuadraticCoefficients (H.map f) := by
  ext i j
  simp only [ganYuQuadraticCoefficients, Matrix.map_apply]
  split_ifs <;> simp only [map_mul, map_ofNat, map_zero]

/-- The coefficient condition in any receiver ring keeps the full diagonal and
multiplies every strict upper condition by two. -/
theorem ganYuColumnCoefficients_eq_iff (H X : Matrix (Fin n) (Fin n) R) :
    ganYuColumnCoefficients H X = ganYuQuadraticCoefficients H ↔
      (∀ i, (Xᵀ * H * X) i i = H i i) ∧
        (∀ i j, i < j → 2 * (Xᵀ * H * X) i j = 2 * H i j) := by
  rw [ganYuColumnCoefficients_eq]
  constructor
  · intro h
    constructor
    · intro i
      simpa [ganYuQuadraticCoefficients] using
        congrArg (fun M : Matrix (Fin n) (Fin n) R => M i i) h
    · intro i j hij
      simpa [ganYuQuadraticCoefficients, ne_of_lt hij, hij] using
        congrArg (fun M : Matrix (Fin n) (Fin n) R => M i j) h
  · rintro ⟨hd, ho⟩
    ext i j
    by_cases hij : i = j
    · subst j
      simpa [ganYuQuadraticCoefficients] using hd i
    · by_cases hlt : i < j
      · simpa [ganYuQuadraticCoefficients, hij, hlt] using ho i j hlt
      · simp [ganYuQuadraticCoefficients, hij, hlt]

/-- At odd places the polynomial and bilinear congruence sets are literally
equal on matrix entries because two is a unit in the receiver. -/
theorem ganYuColumnCoefficients_eq_iff_gram (H X : Matrix (Fin n) (Fin n) R)
    (hH : H.IsSymm) (htwo : IsUnit (2 : R)) :
    ganYuColumnCoefficients H X = ganYuQuadraticCoefficients H ↔ Xᵀ * H * X = H := by
  rw [ganYuColumnCoefficients_eq_iff]
  have hPull : (Xᵀ * H * X).IsSymm := by
    simp [Matrix.IsSymm, Matrix.transpose_mul, hH.eq, Matrix.mul_assoc]
  constructor
  · rintro ⟨hd, ho⟩
    ext i j
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact htwo.mul_left_cancel (ho i j hlt)
    · exact hd i
    · have hp := congrArg (fun M : Matrix (Fin n) (Fin n) R => M i j) hPull.eq
      have hh := congrArg (fun M : Matrix (Fin n) (Fin n) R => M i j) hH.eq
      exact hp.symm.trans ((htwo.mul_left_cancel (ho j i hgt)).trans hh)
  · intro h
    simp [h]

end LocalDensityMass.MassFormula
