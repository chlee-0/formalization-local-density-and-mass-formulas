import LocalDensityMass.Geometry.Components.RationalDescent.PrimitiveFrobeniusSkewModule
import Mathlib.Algebra.Polynomial.Degree.Operations
import Lean.Elab.Tactic.Omega

/-! Degree for the same Frobenius-skew ring. The ordinary polynomial
below only reads coefficients and addition;its multiplication is never used
as the skew multiplication. -/
noncomputable section
namespace LocalDensityMass.FrobeniusSkewDegree
open scoped LocalDensityMass.PrimitiveFrobeniusSkewModule BigOperators
universe u
variable {k : Type u} [Field k] [CharP k 2]

/-- Read the finite coefficients, without changing multiplication. -/
def coefficientPolynomial (p : SkewPolynomial k) : Polynomial k :=
  Polynomial.ofFinsupp (AddMonoidAlgebra.ofCoeff
    (PrimitiveFrobeniusSkewModule.coefficients k p))

@[simp] theorem coefficientPolynomial_coeff (p : SkewPolynomial k) (i : ℕ) :
    (coefficientPolynomial p).coeff i = SkewPolynomial.coeff p i := rfl

theorem coefficientPolynomial_injective :
    Function.Injective (coefficientPolynomial (k := k)) := by
  intro p q h
  apply SkewPolynomial.ext
  intro i
  exact congrArg (fun f : Polynomial k => f.coeff i) h

@[simp] theorem coefficientPolynomial_zero :
    coefficientPolynomial (0 : SkewPolynomial k) = 0 := by
  ext i
  rfl

/-- Natural degree uses zero=0;all strict remainder bounds explicitly retain zero. -/
def natDegree (p : SkewPolynomial k) : ℕ := (coefficientPolynomial p).natDegree

def leadingCoeff (p : SkewPolynomial k) : k := SkewPolynomial.coeff p (natDegree p)

@[simp] theorem natDegree_zero : natDegree (0 : SkewPolynomial k) = 0 := by
  simp [natDegree]

theorem leadingCoeff_ne_zero {p : SkewPolynomial k} (hp : p ≠ 0) : leadingCoeff p ≠ 0 := by
  have h : coefficientPolynomial p ≠ 0 := by
    intro h
    apply hp
    apply coefficientPolynomial_injective
    exact h.trans coefficientPolynomial_zero.symm
  exact Polynomial.leadingCoeff_ne_zero.mpr h

theorem coeff_eq_zero_of_lt {p : SkewPolynomial k} {i : ℕ} (h : natDegree p < i) :
    SkewPolynomial.coeff p i = 0 :=
  Polynomial.coeff_eq_zero_of_natDegree_lt h

theorem le_natDegree_of_coeff_ne_zero {p : SkewPolynomial k} {i : ℕ}
    (h : SkewPolynomial.coeff p i ≠ 0) : i ≤ natDegree p :=
  Polynomial.le_natDegree_of_ne_zero h

theorem natDegree_le_of_high_coeff_zero {p : SkewPolynomial k} {d : ℕ}
    (h : ∀ i, d < i → SkewPolynomial.coeff p i = 0) : natDegree p ≤ d := by
  by_cases hp : p = 0
  · subst p
    simp
  · by_contra hd
    exact leadingCoeff_ne_zero hp (h _ (Nat.lt_of_not_ge hd))

/-- Literal twisted monomial multiplication coefficient,including degree zero. -/
theorem coeff_monomial_mul (g : SkewPolynomial k) (n j : ℕ) (a : k) :
    SkewPolynomial.coeff (SkewPolynomial.monomial n a * g) (n+j) =
      a * (SkewPolynomial.coeff g j)^(2^n) := by
  change (SkewMonoidAlgebra.single (Multiplicative.ofAdd n) a * g).coeff
      (Multiplicative.ofAdd (n+j)) = _
  rw [SkewMonoidAlgebra.coeff_single_mul_aux g (fun z => by
    change n + z.toAdd = n+j ↔ z.toAdd = j
    omega)]
  rfl

theorem coeff_monomial_mul_zero_of_lt (g : SkewPolynomial k) (n i : ℕ) (a : k)
    (hi : n + natDegree g < i) :
    SkewPolynomial.coeff (SkewPolynomial.monomial n a * g) i = 0 := by
  have hn : n ≤ i := by omega
  have he : i = n+(i-n) := by omega
  rw [he,coeff_monomial_mul,coeff_eq_zero_of_lt (by omega)]
  simp

/-- Coefficient evaluation is additive, not a ring homomorphism. -/
def coefficientAddHom (i : ℕ) : SkewPolynomial k →+ k where
  toFun p := SkewPolynomial.coeff p i
  map_zero' := rfl
  map_add' p q := SkewPolynomial.coeff_add p q i

theorem coeff_mul_sum (p q : SkewPolynomial k) (i : ℕ) :
    SkewPolynomial.coeff (p*q) i =
      ∑ n ∈ p.support, SkewPolynomial.coeff
        (SkewPolynomial.monomial n (SkewPolynomial.coeff p n) * q) i := by
  classical
  conv_lhs => rw [← SkewPolynomial.sum_monomial p,SkewPolynomial.sum_def,Finset.sum_mul]
  exact map_sum (coefficientAddHom i) _ _

theorem coeff_mul_zero_of_lt (p q : SkewPolynomial k) {i : ℕ}
    (hi : natDegree p + natDegree q < i) : SkewPolynomial.coeff (p*q) i = 0 := by
  classical
  rw [coeff_mul_sum]
  apply Finset.sum_eq_zero
  intro n hn
  have hn' := le_natDegree_of_coeff_ne_zero (SkewPolynomial.mem_support_iff.mp hn)
  exact coeff_monomial_mul_zero_of_lt q n i _ (by omega)

theorem natDegree_mul_le (p q : SkewPolynomial k) :
    natDegree (p*q) ≤ natDegree p + natDegree q :=
  natDegree_le_of_high_coeff_zero (fun _ h => coeff_mul_zero_of_lt p q h)

/-- Top coefficient retains the full iterated Frobenius twist. -/
theorem coeff_mul_top (p q : SkewPolynomial k) :
    SkewPolynomial.coeff (p*q) (natDegree p + natDegree q) =
      leadingCoeff p * (leadingCoeff q)^(2^natDegree p) := by
  classical
  rw [coeff_mul_sum,Finset.sum_eq_single (natDegree p)]
  · exact coeff_monomial_mul q _ _ _
  · intro n hn hne
    have hn' := le_natDegree_of_coeff_ne_zero (SkewPolynomial.mem_support_iff.mp hn)
    exact coeff_monomial_mul_zero_of_lt q n _ _ (by omega)
  · intro hn
    have hz := SkewPolynomial.notMem_support_iff.mp hn
    rw [hz,map_zero,zero_mul,SkewPolynomial.coeff_zero]

theorem mul_ne_zero {p q : SkewPolynomial k} (hp : p ≠ 0) (hq : q ≠ 0) : p*q ≠ 0 := by
  intro h
  have ht := coeff_mul_top p q
  rw [h,SkewPolynomial.coeff_zero] at ht
  exact (_root_.mul_ne_zero (leadingCoeff_ne_zero hp)
    (pow_ne_zero _ (leadingCoeff_ne_zero hq))) ht.symm

theorem natDegree_mul {p q : SkewPolynomial k} (hp : p ≠ 0) (hq : q ≠ 0) :
    natDegree (p*q) = natDegree p + natDegree q := by
  apply le_antisymm (natDegree_mul_le p q)
  apply le_natDegree_of_coeff_ne_zero
  rw [coeff_mul_top]
  exact _root_.mul_ne_zero (leadingCoeff_ne_zero hp) (pow_ne_zero _ (leadingCoeff_ne_zero hq))

end LocalDensityMass.FrobeniusSkewDegree
