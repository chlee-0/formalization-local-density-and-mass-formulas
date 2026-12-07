import TauCeti.Algebra.AlgebraicGroup.Dynamic.Smooth
import Mathlib.RingTheory.Polynomial.Basic

/-! # Smoothness of `P(λ)` and `U(λ)` (background for Milne 17.61(a))

For a cocharacter `l` of an affine group `G = Spec H` over a commutative ring `R`, with `H`
formally smooth over `R`:
* `formallySmooth_quotient_parabolicDefiningHopfIdeal`: `H ⧸ I(P(l))` is formally smooth
  (Milne 13.33; Conrad–Gabber–Prasad, Proposition 2.1.8(3));
* `formallySmooth_quotient_unipotentDefiningHopfIdeal`: `H ⧸ I(U(l))` is formally smooth.
No finite-type, field or reductivity hypothesis is used. WHOLE defining ideals.

Uses the public API of TauCeti for the formal smoothness of the whole parabolic and unipotent
quotients.
-/

open WithConv TauCeti TauCeti.Cocharacter

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761

universe u v

section LaurentHelpers

/-- If all coefficients away from `0` of two Laurent polynomials lie in a square-zero ideal, the
constant coefficient of their product is the product of their constant coefficients. -/
theorem laurent_coeff_zero_mul_of_coeff_mem {C : Type*} [CommRing C] {J : Ideal C}
    (hJ : J ^ 2 = ⊥) {x y : LaurentPolynomial C} (hx : ∀ n ≠ (0 : ℤ), x.coeff n ∈ J)
    (hy : ∀ n ≠ (0 : ℤ), y.coeff n ∈ J) :
    (x * y).coeff 0 = x.coeff 0 * y.coeff 0 := by
  classical
  have hzero {m n : ℤ} (hm : m ≠ 0) (hn : n ≠ 0) : x.coeff m * y.coeff n = 0 := by
    have hmem : x.coeff m * y.coeff n ∈ J ^ 2 := pow_two J ▸ Ideal.mul_mem_mul (hx m hm) (hy n hn)
    simpa [hJ] using hmem
  rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum_eq_single 0, Finsupp.sum_eq_single 0]
  · simp
  · intro n _ hn
    simp [hn]
  · simp
  · intro m _ hm
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    dsimp only
    split_ifs with hmn
    · exact hzero hm fun hn ↦ hm (by simpa [hn] using hmn)
    · rfl
  · simp

theorem laurent_coeff_mul_T {C : Type*} [CommRing C] (p : LaurentPolynomial C) (m k : ℤ) :
    (p * LaurentPolynomial.T m).coeff k = p.coeff (k - m) := by
  rw [LaurentPolynomial.T, AddMonoidAlgebra.coeff_mul_single_apply, mul_one, sub_eq_add_neg]

theorem laurent_coeff_toLaurent_zero {C : Type*} [CommRing C] (q : Polynomial C) :
    (Polynomial.toLaurent q).coeff 0 = q.coeff 0 := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq, Polynomial.coeff_add]
  | monomial n r =>
    rw [Polynomial.toLaurent_C_mul_T, laurent_coeff_mul_T, LaurentPolynomial.C_apply,
      Polynomial.coeff_monomial]
    by_cases hn : n = 0 <;> simp [hn]

end LaurentHelpers

variable {R : Type u} {H : Type v} [CommRing R] [CommRing H] [_root_.HopfAlgebra R H]

/-- Conjugation by the generic point sends the `n`-th coefficient of universal conjugation to a
monomial of degree `n`. -/
theorem conjugate_ofConv_coeff_conjugationAlgHom {A : Type*} [CommRing A] [Algebra R A]
    (l : H →ₐc[R] LaurentPolynomial R) (g : WithConv (H →ₐ[R] A)) (h : H) (n : ℤ) :
    (conjugate A l g).ofConv ((conjugationAlgHom l h).coeff n) =
      LaurentPolynomial.C (g.ofConv ((conjugationAlgHom l h).coeff n)) *
        LaurentPolynomial.T n :=
  TauCeti.Cocharacter.conjugate_ofConv_coeff_conjugationAlgHom l g h n

/-- The identity point is `algebraMap ∘ ε`. -/
theorem ofConv_one_apply {A : Type*} [CommRing A] [Algebra R A] (h : H) :
    (1 : WithConv (H →ₐ[R] A)).ofConv h = algebraMap R A (Coalgebra.counit (R := R) h) :=
  rfl

/-- **The dynamic parabolic of a formally smooth affine group is formally smooth.** Any
commutative base ring; no finite-type, field or reductivity hypothesis. -/
theorem formallySmooth_quotient_parabolicDefiningHopfIdeal (l : H →ₐc[R] LaurentPolynomial R)
    [Algebra.FormallySmooth R H] :
    Algebra.FormallySmooth R (H ⧸ (parabolicDefiningHopfIdeal l).toIdeal) :=
  inferInstance

/-- **The dynamic unipotent subgroup of a formally smooth affine group is formally smooth.**
Any commutative base ring; no finite-type, field or reductivity hypothesis. -/
theorem formallySmooth_quotient_unipotentDefiningHopfIdeal (l : H →ₐc[R] LaurentPolynomial R)
    [Algebra.FormallySmooth R H] :
    Algebra.FormallySmooth R (H ⧸ (BialgHom.unipotentDefiningHopfIdeal l).toIdeal) := by
  letI : Algebra.FormallySmooth R (H ⧸ (parabolicDefiningHopfIdeal l).toIdeal) := inferInstance
  infer_instance

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761
