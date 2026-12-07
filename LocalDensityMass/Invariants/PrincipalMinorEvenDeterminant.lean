import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Tactic.Ring

/-! Odd principal minors in Lemma 7.2. Lift the alternating reduction
to a skew matrix over the base ring and cancel two in that
characteristic-zero domain. -/

namespace LocalDensityMass.PrincipalMinor

variable {R : Type*} [CommRing R]

/-- The strict upper triangle is retained; the lower triangle changes its sign. -/
def skewLift {n : ℕ} (M : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => if i < j then M i j else if j < i then -(M j i) else 0

private theorem skewLift_transpose {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
    (skewLift M).transpose = -(skewLift M) := by
  ext i j
  by_cases hij : i < j
  · have hji : ¬j < i := not_lt.mpr (le_of_lt hij)
    simp [skewLift, Matrix.transpose_apply, hij, hji]
  · by_cases hji : j < i
    · simp [skewLift, Matrix.transpose_apply, hij, hji]
    · simp [skewLift, Matrix.transpose_apply, hij, hji]

private theorem modTwo_skewLift {n : ℕ} (M : Matrix (Fin n) (Fin n) R)
    (hM : ∀ i j, M i j = M j i) (hd : ∀ i, (2 : R) ∣ M i i) :
    (Ideal.Quotient.mk (Ideal.span ({2} : Set R))).mapMatrix M =
      (Ideal.Quotient.mk (Ideal.span ({2} : Set R))).mapMatrix (skewLift M) := by
  let I : Ideal R := Ideal.span ({2} : Set R)
  let q := Ideal.Quotient.mk I
  have hneg (x : R) : q (-x) = q x := by
    apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr
    apply Ideal.mem_span_singleton.mpr
    exact ⟨-x, by ring⟩
  ext i j
  change q (M i j) = q (skewLift M i j)
  by_cases hij : i < j
  · simp [skewLift, hij]
  · by_cases hji : j < i
    · simp [skewLift, hij, hji, hneg, hM i j]
    · have heq : i = j := le_antisymm (not_lt.mp hji) (not_lt.mp hij)
      subst j
      have hzero : q (M i i) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (hd i))
      simpa [skewLift] using hzero

variable [IsDomain R] [CharZero R]

/-- Odd skew determinants vanish over the characteristic-zero domain. -/
theorem det_skewLift_eq_zero {n : ℕ} (M : Matrix (Fin n) (Fin n) R) (hn : Odd n) :
    (skewLift M).det = 0 := by
  have h : (skewLift M).det = -(skewLift M).det := by
    calc
      _ = (skewLift M).transpose.det := (Matrix.det_transpose _).symm
      _ = (-(skewLift M)).det := congrArg Matrix.det (skewLift_transpose M)
      _ = -(skewLift M).det := by
        rw [Matrix.det_neg, Fintype.card_fin, hn.neg_one_pow, neg_one_mul]
  have hz : (2 : R) * (skewLift M).det = 0 := by
    calc
      _ = (skewLift M).det + (skewLift M).det := by ring
      _ = -(skewLift M).det + (skewLift M).det :=
        congrArg (fun x => x + (skewLift M).det) h
      _ = 0 := neg_add_cancel _
  exact (mul_eq_zero.mp hz).resolve_left two_ne_zero

/-- A symmetric odd-order matrix whose diagonals lie in2R has determinant in2R. -/
theorem two_dvd_det_of_symmetric_odd {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (hn : Odd n)
    (hM : ∀ i j, M i j = M j i) (hd : ∀ i, (2 : R) ∣ M i i) :
    (2 : R) ∣ M.det := by
  let I : Ideal R := Ideal.span ({2} : Set R)
  let q := Ideal.Quotient.mk I
  apply Ideal.mem_span_singleton.mp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change q M.det = 0
  calc
    _ = (q.mapMatrix M).det := q.map_det M
    _ = (q.mapMatrix (skewLift M)).det := congrArg Matrix.det (modTwo_skewLift M hM hd)
    _ = q (skewLift M).det := (q.map_det _).symm
    _ = 0 := by rw [det_skewLift_eq_zero M hn, map_zero]

/-- The same divisibility holds for each odd principal submatrix.
Injectivity is not needed for this comparison, so principal embeddings qualify. -/
theorem two_dvd_det_principal_of_odd {n m : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (f : Fin m → Fin n) (hm : Odd m)
    (hM : ∀ i j, M i j = M j i) (hd : ∀ i, (2 : R) ∣ M i i) :
    (2 : R) ∣ (M.submatrix f f).det := by
  apply two_dvd_det_of_symmetric_odd _ hm
  · intro i j
    exact hM (f i) (f j)
  · intro i
    exact hd (f i)

end LocalDensityMass.PrincipalMinor
