import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic.Ring

/-! Finite polynomial square roots for nilpotent Gram defects. -/

open Polynomial

namespace LocalDensity.Odd

variable {R : Type*} [CommRing R]

/-- Correct the square by half its defect at each step. This construction
uses only the scalar half of one and applies in positive characteristic. -/
noncomputable def nilpotentSquareRootPolynomial (half : R) : ℕ → R[X]
  | 0 => 1
  | k + 1 =>
    let p := nilpotentSquareRootPolynomial half k
    p + (1 + X - p ^ 2) * C half

private theorem nilpotentSquareRootPolynomial_factors {half : R}
    (hhalf : half + half = 1) (k : ℕ) :
    ∃ a b : R[X], nilpotentSquareRootPolynomial half k - 1 = X * a ∧
      1 + X - nilpotentSquareRootPolynomial half k ^ 2 = X ^ (k + 1) * b := by
  induction k with
  | zero =>
    refine ⟨0, 1, ?_, ?_⟩ <;> simp [nilpotentSquareRootPolynomial]
  | succ k ih =>
    obtain ⟨a, b, ha, hb⟩ := ih
    let p := nilpotentSquareRootPolynomial half k
    let c : R[X] := C half
    let e : R[X] := 1 + X - p ^ 2
    have hc : c + c = 1 := by
      change C half + C half = 1
      rw [← C_add, hhalf, C_1]
    have ha' : p - 1 = X * a := ha
    have hb' : e = X ^ (k + 1) * b := hb
    have hp : 1 - p = -(X * a) := by
      rw [← ha']
      ring
    have hpow : (X : R[X]) ^ (k + 1) = X ^ k * X := pow_succ _ _
    have hpow' : (X : R[X]) ^ (k + 1 + 1) = X ^ k * X * X := by
      rw [pow_succ, hpow]
    refine ⟨a + X ^ k * b * c, -a * b - X ^ k * b ^ 2 * c ^ 2, ?_, ?_⟩
    · change p + e * c - 1 = _
      calc
        _ = (p - 1) + e * c := by ring
        _ = _ := by rw [ha', hb', hpow]; ring
    · change 1 + X - (p + e * c) ^ 2 = _
      have he : 1 + X - (p + e * c) ^ 2 = e * (1 - p) - (e * c) ^ 2 := by
        calc
          _ = e - p * e * (c + c) - (e * c) ^ 2 := by dsimp [e]; ring
          _ = _ := by rw [hc]; ring
      rw [he, hb', hp, hpow', hpow]
      ring

/-- The polynomial is one modulo its variable. -/
theorem nilpotentSquareRootPolynomial_sub_one {half : R}
    (hhalf : half + half = 1) (k : ℕ) :
    X ∣ nilpotentSquareRootPolynomial half k - 1 :=
  let ⟨a, _, ha, _⟩ := nilpotentSquareRootPolynomial_factors hhalf k
  ⟨a, ha⟩

/-- After k corrections the square agrees with one plus the variable
modulo its (k+1)-st power. -/
theorem nilpotentSquareRootPolynomial_defect {half : R}
    (hhalf : half + half = 1) (k : ℕ) :
    X ^ (k + 1) ∣ 1 + X - nilpotentSquareRootPolynomial half k ^ 2 :=
  let ⟨_, b, _, hb⟩ := nilpotentSquareRootPolynomial_factors hhalf k
  ⟨b, hb⟩

variable {B : Type*} [Ring B] [Algebra R B]

/-- The same polynomial gives an exact square root in any associative
test algebra at a defect killed by the stated power. -/
theorem aeval_nilpotentSquareRootPolynomial_sq {half : R} (hhalf : half + half = 1)
    (x : B) (k : ℕ) (hx : x ^ (k + 1) = 0) :
    aeval x (nilpotentSquareRootPolynomial half k) ^ 2 = 1 + x := by
  obtain ⟨b, hb⟩ := nilpotentSquareRootPolynomial_defect hhalf k
  have h := congrArg (aeval x) hb
  simp only [map_sub, map_add, map_one, aeval_X, map_pow, map_mul, hx, zero_mul] at h
  exact (sub_eq_zero.mp h).symm

/-- The evaluated root is a unit, since its square is one plus a nilpotent. -/
theorem isUnit_aeval_nilpotentSquareRootPolynomial {half : R} (hhalf : half + half = 1)
    (x : B) (k : ℕ) (hx : x ^ (k + 1) = 0) :
    IsUnit (aeval x (nilpotentSquareRootPolynomial half k)) := by
  rw [← isUnit_mul_self_iff, ← pow_two, aeval_nilpotentSquareRootPolynomial_sq hhalf x k hx]
  exact (show IsNilpotent x from ⟨k + 1, hx⟩).isUnit_one_add

end LocalDensity.Odd
