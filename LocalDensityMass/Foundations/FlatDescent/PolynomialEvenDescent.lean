import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Expand

/-! Whole finite-support exponent halving in characteristic two.
Only the literal coefficient equation 2=0 is used; coefficient rings may
be zero or nonreduced. No square roots of coefficients are taken. -/
noncomputable section
open MvPolynomial Finsupp
namespace LocalDensityMass.PolynomialEvenDescent
universe u v
variable {R : Type u} [CommRing R] {σ : Type v}

/-- Halving of every exponent in an arbitrary finitely supported monomial. -/
def half (d : σ →₀ ℕ) : σ →₀ ℕ := d.mapRange (fun n => n / 2) (by decide)
@[simp] theorem half_apply (d : σ →₀ ℕ) (i : σ) : half d i = d i / 2 := rfl

/-- The whole polynomial,with all coefficients retained during contraction. -/
def contract (p : MvPolynomial σ R) : MvPolynomial σ R :=
  ∑ d ∈ p.support, monomial (half d) (p.coeff d)

theorem cast_odd (h2 : (2 : R) = 0) {n : ℕ} (hn : n % 2 = 1) : (n : R) = 1 := by
  have h := congrArg (fun t : ℕ => (t : R)) (Nat.mod_add_div n 2)
  simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,hn,Nat.cast_one,h2,zero_mul,add_zero] using h.symm

/-- Zero partials kill every coefficient with ANY odd exponent. -/
theorem coeff_zero_of_odd (h2 : (2 : R) = 0) (p : MvPolynomial σ R)
    (hp : ∀ i, pderiv i p = 0) (d : σ →₀ ℕ) (i : σ) (hi : d i % 2 = 1) :
    p.coeff d = 0 := by
  classical
  have hpos : 1 ≤ d i := by omega
  have hle : Finsupp.single i 1 ≤ d := (Finsupp.single_le_iff).mpr hpos
  let m : σ →₀ ℕ := d - Finsupp.single i 1
  have hback : m + Finsupp.single i 1 = d := tsub_add_cancel_of_le hle
  have hmi : m i + 1 = d i := by
    change ((d - Finsupp.single i 1 : σ →₀ ℕ) i) + 1 = d i
    simp only [Finsupp.tsub_apply,Finsupp.single_eq_same]
    omega
  have h := congrArg (fun q : MvPolynomial σ R => q.coeff m) (hp i)
  rw [coeff_pderiv,hback] at h
  have hs : (m i : R) + 1 = 1 := by
    calc
      (m i : R) + 1 = ((m i + 1 : ℕ) : R) := by simp
      _ = (d i : R) := congrArg (fun t : ℕ => (t : R)) hmi
      _ = 1 := cast_odd h2 hi
  have hz : (0 : MvPolynomial σ R).coeff m = 0 := rfl
  simpa only [hs,mul_one,hz] using h

theorem exponents_even (h2 : (2 : R) = 0) (p : MvPolynomial σ R)
    (hp : ∀ i, pderiv i p = 0) (d : σ →₀ ℕ) (hd : p.coeff d ≠ 0) :
    ∀ i, d i % 2 = 0 := by
  intro i
  by_contra hi
  have hi' : d i % 2 = 1 := by omega
  exact hd (coeff_zero_of_odd h2 p hp d i hi')

theorem twice_half (d : σ →₀ ℕ) (hd : ∀ i, d i % 2 = 0) : 2 • half d = d := by
  ext i
  simp only [Finsupp.smul_apply,smul_eq_mul,half_apply]
  have h := Nat.mod_add_div (d i) 2
  rw [hd i,zero_add] at h
  exact h

/-- Constructed whole inverse to variable squaring on the derivative kernel. -/
theorem expand_contract (h2 : (2 : R) = 0) (p : MvPolynomial σ R)
    (hp : ∀ i, pderiv i p = 0) : expand 2 (contract p) = p := by
  classical
  unfold contract
  rw [map_sum]
  conv_rhs => rw [p.as_sum]
  apply Finset.sum_congr rfl
  intro d hd
  rw [expand_monomial]
  rw [twice_half d (exponents_even h2 p hp d (MvPolynomial.mem_support_iff.mp hd))]

/-- The halved polynomial is unique;no contraction or support certificate is supplied. -/
theorem exists_unique (h2 : (2 : R) = 0) (p : MvPolynomial σ R)
    (hp : ∀ i, pderiv i p = 0) : ∃! q, expand 2 q = p := by
  refine ⟨contract p,expand_contract h2 p hp,?_⟩
  intro q hq
  apply expand_injective (by decide : 0 < 2)
  rw [hq,expand_contract h2 p hp]

/-- Whole degree equality supplies the genuine decreasing recursion measure. -/
theorem degree_contract (h2 : (2 : R) = 0) (p : MvPolynomial σ R)
    (hp : ∀ i, pderiv i p = 0) : p.totalDegree = (contract p).totalDegree * 2 := by
  calc
    p.totalDegree = (expand 2 (contract p)).totalDegree :=
      congrArg MvPolynomial.totalDegree (expand_contract h2 p hp).symm
    _ = (contract p).totalDegree * 2 := totalDegree_expand _

theorem degree_contract_lt (h2 : (2 : R) = 0) (p : MvPolynomial σ R)
    (hp : ∀ i, pderiv i p = 0) (hpos : 0 < p.totalDegree) :
    (contract p).totalDegree < p.totalDegree := by
  have h := degree_contract h2 p hp
  omega
end LocalDensityMass.PolynomialEvenDescent
