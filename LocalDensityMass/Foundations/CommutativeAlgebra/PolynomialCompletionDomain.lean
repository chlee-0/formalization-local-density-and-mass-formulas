import LocalDensityMass.Foundations.CommutativeAlgebra.PolynomialCompletionCoefficients

/-! Domainhood of the same polynomial variable-adic completion.
Finite representative homogeneous parts supply the leading-term argument;
no formal power-series identification is assumed. -/
noncomputable section
namespace LocalDensityMass.PolynomialCompletionDomain
open MvPolynomial PolynomialVariableFiltration PolynomialCompletionCoefficients
universe u v
variable {A : Type u} {ι : Type v} [CommRing A]
local instance : DecidableEq ι := Classical.decEq ι

/-- The n-th homogeneous part is a finite polynomial from a finite projection. -/
def homogeneousPart
    (x : AdicCompletion (variableIdeal (A := A) (ι := ι)) (MvPolynomial ι A)) (n : ℕ) :
    MvPolynomial ι A :=
  AddMonoidAlgebra.ofCoeff
    ((Classical.choose (Ideal.Quotient.mk_surjective
      (AdicCompletion.evalₐ variableIdeal (n + 1) x))).coeff.filter (fun d => weight d = n))

/-- ALL coefficients of the finite homogeneous part are the literal completed ones. -/
theorem homogeneousPart_coeff
    (x : AdicCompletion (variableIdeal (A := A) (ι := ι)) (MvPolynomial ι A))
    (n : ℕ) (d : ι →₀ ℕ) :
    (homogeneousPart x n).coeff d = if weight d = n then completedCoefficient d x else 0 := by
  classical
  change (if weight d = n then (Classical.choose _ : MvPolynomial ι A).coeff d else 0) = _
  by_cases hd : weight d = n
  · rw [if_pos hd, if_pos hd]
    exact (completedCoefficient_representative d (n + 1) (by omega) x _
      (Classical.choose_spec (Ideal.Quotient.mk_surjective
        (AdicCompletion.evalₐ variableIdeal (n + 1) x))).symm).symm
  · rw [if_neg hd, if_neg hd]

/-- Every nonzero element has a nonzero finite initial part and ALL lower coefficients zero. -/
theorem exists_initial_part
    (x : AdicCompletion (variableIdeal (A := A) (ι := ι)) (MvPolynomial ι A)) (hx : x ≠ 0) :
    ∃ n, homogeneousPart x n ≠ 0 ∧
      ∀ d, weight d < n → completedCoefficient d x = 0 := by
  classical
  have he : ∃ n, ∃ d, weight d = n ∧ completedCoefficient d x ≠ 0 := by
    obtain ⟨d, hd⟩ := exists_coefficient_ne_zero x hx
    exact ⟨weight d, d, rfl, hd⟩
  refine ⟨Nat.find he, ?_, ?_⟩
  · obtain ⟨d, hd, hc⟩ := Nat.find_spec he
    intro hz
    have hp := homogeneousPart_coeff x (Nat.find he) d
    simp only [hz, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, if_pos hd] at hp
    exact hc hp.symm
  · intro d hd
    by_contra hc
    have hm := Nat.find_min' he (show ∃ e, weight e = weight d ∧ completedCoefficient e x ≠ 0
      from ⟨d, rfl, hc⟩)
    omega

/-- Products of finite homogeneous parts have no coefficient outside the sum degree. -/
theorem homogeneousPart_mul_coeff_zero
    (x y : AdicCompletion (variableIdeal (A := A) (ι := ι)) (MvPolynomial ι A))
    (m n : ℕ) (d : ι →₀ ℕ) (hd : weight d ≠ m + n) :
    (homogeneousPart x m * homogeneousPart y n).coeff d = 0 := by
  classical
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro de hde
  rw [homogeneousPart_coeff, homogeneousPart_coeff]
  have hw := congrArg weight (Finset.mem_antidiagonal.mp hde)
  rw [weight_add] at hw
  by_cases h1 : weight de.1 = m
  · rw [if_pos h1, if_neg (by omega), mul_zero]
  · rw [if_neg h1, zero_mul]

/-- The initial product coefficient is computed by the entire completed convolution. -/
theorem initial_product_coeff
    (x y : AdicCompletion (variableIdeal (A := A) (ι := ι)) (MvPolynomial ι A))
    (m n : ℕ)
    (hx : ∀ d, weight d < m → completedCoefficient d x = 0)
    (hy : ∀ d, weight d < n → completedCoefficient d y = 0)
    (d : ι →₀ ℕ) (hd : weight d = m + n) :
    (homogeneousPart x m * homogeneousPart y n).coeff d = completedCoefficient d (x * y) := by
  classical
  rw [coeff_mul, completedCoefficient_mul]
  apply Finset.sum_congr rfl
  intro de hde
  rw [homogeneousPart_coeff, homogeneousPart_coeff]
  have hw := congrArg weight (Finset.mem_antidiagonal.mp hde)
  rw [weight_add, hd] at hw
  by_cases h1 : weight de.1 < m
  · rw [if_neg (by omega), hx de.1 h1, zero_mul, zero_mul]
  · by_cases h2 : weight de.2 < n
    · rw [if_neg (by omega), hy de.2 h2]
      simp
    · rw [if_pos (by omega), if_pos (by omega)]

/-- Nonzero initial polynomials force a nonzero product in the completion. -/
theorem mul_ne_zero [IsDomain A]
    (x y : AdicCompletion (variableIdeal (A := A) (ι := ι)) (MvPolynomial ι A))
    (hx : x ≠ 0) (hy : y ≠ 0) : x * y ≠ 0 := by
  obtain ⟨m, hm, hmx⟩ := exists_initial_part x hx
  obtain ⟨n, hn, hny⟩ := exists_initial_part y hy
  intro hxy
  apply _root_.mul_ne_zero hm hn
  apply MvPolynomial.ext
  intro d
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  by_cases hd : weight d = m + n
  · rw [initial_product_coeff x y m n hmx hny d hd, hxy, completedCoefficient_zero]
  · exact homogeneousPart_mul_coeff_zero x y m n d hd

/-- Polynomial coefficients distinguish zero and one in the completion. -/
theorem zero_ne_one [Nontrivial A] :
    (0 : AdicCompletion (variableIdeal (A := A) (ι := ι)) (MvPolynomial ι A)) ≠ 1 := by
  intro h
  have hc := congrArg (completedCoefficient (A := A) (ι := ι) 0) h
  have ho : completedCoefficient (A := A) (ι := ι) 0 1 = 1 := by
    unfold completedCoefficient
    rw [map_one]
    exact (quotientCoefficient_mk _ 0 _ 1).trans (by simp)
  rw [completedCoefficient_zero, ho] at hc
  exact _root_.zero_ne_one hc

/-- The proved instance uses only domainhood of A, never a new completion-domain certificate. -/
instance isDomain [IsDomain A] :
    IsDomain (AdicCompletion (variableIdeal (A := A) (ι := ι)) (MvPolynomial ι A)) := by
  letI : Nontrivial (AdicCompletion (variableIdeal (A := A) (ι := ι)) (MvPolynomial ι A)) :=
    ⟨⟨0, 1, zero_ne_one⟩⟩
  letI : NoZeroDivisors (AdicCompletion (variableIdeal (A := A) (ι := ι)) (MvPolynomial ι A)) :=
    ⟨by
      intro x y h
      by_cases hx : x = 0
      · exact Or.inl hx
      · exact Or.inr (by by_contra hy; exact mul_ne_zero x y hx hy h)⟩
  exact (isDomain_iff_noZeroDivisors_and_nontrivial _).mpr ⟨inferInstance, inferInstance⟩

end LocalDensityMass.PolynomialCompletionDomain
