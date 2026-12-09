import LocalDensityMass.Foundations.CommutativeAlgebra.PolynomialVariableFiltration
import LocalDensityMass.Foundations.LocalFields.AdicParameterComparison
import Mathlib.Algebra.MvPolynomial.CommRing

/-! Polynomial coefficients descend to finite variable-power quotients,
and stabilize in the adic completion. -/
noncomputable section
namespace LocalDensityMass.PolynomialCompletionCoefficients
open MvPolynomial PolynomialVariableFiltration
universe u v
variable {A : Type u} {ι : Type v} [CommRing A]
local instance : DecidableEq ι := Classical.decEq ι

/-- A coefficient below m is independent of the quotient representative. -/
def quotientCoefficient (m : ℕ) (d : ι →₀ ℕ) (_hd : weight d < m)
    (x : MvPolynomial ι A ⧸ variableIdeal ^ m) : A :=
  (Classical.choose (Ideal.Quotient.mk_surjective x)).coeff d

@[simp] theorem quotientCoefficient_mk (m : ℕ) (d : ι →₀ ℕ) (hd : weight d < m)
    (p : MvPolynomial ι A) :
    quotientCoefficient m d hd (Ideal.Quotient.mk _ p) = p.coeff d := by
  have he := Classical.choose_spec (Ideal.Quotient.mk_surjective (Ideal.Quotient.mk
    (variableIdeal (A := A) (ι := ι) ^ m) p))
  have hz := (mem_pow_iff m _).mp (Ideal.Quotient.eq.mp he) d hd
  rw [coeff_sub] at hz
  exact sub_eq_zero.mp hz

/-- Every transition preserves ALL coefficients in its range. -/
theorem quotientCoefficient_factor {m n : ℕ} (h : m ≤ n) (d : ι →₀ ℕ)
    (hd : weight d < m) (x : MvPolynomial ι A ⧸ variableIdeal ^ n) :
    quotientCoefficient m d hd (Ideal.Quotient.factor (Ideal.pow_le_pow_right h) x) =
      quotientCoefficient n d (hd.trans_le h) x := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  simp only [Ideal.Quotient.factor_mk, quotientCoefficient_mk]

/-- The literal completed coefficient uses the first power at which it is visible. -/
def completedCoefficient (d : ι →₀ ℕ)
    (x : AdicCompletion (variableIdeal (A := A) (ι := ι)) (MvPolynomial ι A)) : A :=
  quotientCoefficient (weight d + 1) d (Nat.lt_succ_self _) (AdicCompletion.evalₐ _ (weight d + 1) x)

/-- All later projections have exactly the same coefficient. -/
theorem completedCoefficient_eval (d : ι →₀ ℕ) (m : ℕ) (hd : weight d < m)
    (x : AdicCompletion (variableIdeal (A := A) (ι := ι)) (MvPolynomial ι A)) :
    completedCoefficient d x = quotientCoefficient m d hd (AdicCompletion.evalₐ _ m x) := by
  have h : weight d + 1 ≤ m := hd
  have ht := quotientCoefficient_factor h d (Nat.lt_succ_self _)
    (AdicCompletion.evalₐ (variableIdeal (A := A) (ι := ι)) m x)
  rw [AdicParameterComparison.factor_eval variableIdeal h x] at ht
  exact ht

/-- Arbitrary finite representatives compute every coefficient below their power. -/
theorem completedCoefficient_representative (d : ι →₀ ℕ) (m : ℕ) (hd : weight d < m)
    (x : AdicCompletion (variableIdeal (A := A) (ι := ι)) (MvPolynomial ι A))
    (p : MvPolynomial ι A) (hp : AdicCompletion.evalₐ _ m x = Ideal.Quotient.mk _ p) :
    completedCoefficient d x = p.coeff d := by
  rw [completedCoefficient_eval d m hd, hp, quotientCoefficient_mk]

@[simp] theorem completedCoefficient_of (d : ι →₀ ℕ) (p : MvPolynomial ι A) :
    completedCoefficient d (AdicCompletion.of variableIdeal (MvPolynomial ι A) p) = p.coeff d := by
  unfold completedCoefficient
  rw [AdicCompletion.evalₐ_of, quotientCoefficient_mk]

@[simp] theorem completedCoefficient_zero (d : ι →₀ ℕ) :
    completedCoefficient (A := A) d 0 = 0 := by
  unfold completedCoefficient
  rw [map_zero]
  exact (quotientCoefficient_mk _ d _ 0).trans (by simp)

/-- Completed coefficients retain addition. -/
theorem completedCoefficient_add (d : ι →₀ ℕ)
    (x y : AdicCompletion (variableIdeal (A := A) (ι := ι)) (MvPolynomial ι A)) :
    completedCoefficient d (x + y) = completedCoefficient d x + completedCoefficient d y := by
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ _ (weight d + 1) x)
  obtain ⟨q, hq⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ _ (weight d + 1) y)
  have hs : AdicCompletion.evalₐ _ (weight d + 1) (x + y) = Ideal.Quotient.mk _ (p + q) := by
    rw [map_add, ← hp, ← hq, map_add]
  rw [completedCoefficient_representative d _ (Nat.lt_succ_self _) _ _ hs,
    completedCoefficient_representative d _ (Nat.lt_succ_self _) _ _ hp.symm,
    completedCoefficient_representative d _ (Nat.lt_succ_self _) _ _ hq.symm, MvPolynomial.coeff_add]

/-- Finite antidiagonal convolution holds for the completion. -/
theorem completedCoefficient_mul (d : ι →₀ ℕ)
    (x y : AdicCompletion (variableIdeal (A := A) (ι := ι)) (MvPolynomial ι A)) :
    completedCoefficient d (x * y) = ∑ de ∈ Finset.antidiagonal d,
      completedCoefficient de.1 x * completedCoefficient de.2 y := by
  classical
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ _ (weight d + 1) x)
  obtain ⟨q, hq⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ _ (weight d + 1) y)
  have hs : AdicCompletion.evalₐ _ (weight d + 1) (x * y) = Ideal.Quotient.mk _ (p * q) := by
    rw [map_mul, ← hp, ← hq, map_mul]
  rw [completedCoefficient_representative d _ (Nat.lt_succ_self _) _ _ hs, coeff_mul]
  apply Finset.sum_congr rfl
  intro de hde
  have hw := congrArg weight (Finset.mem_antidiagonal.mp hde)
  rw [weight_add] at hw
  rw [completedCoefficient_representative de.1 _ (by omega) _ _ hp.symm,
    completedCoefficient_representative de.2 _ (by omega) _ _ hq.symm]

/-- The entire coefficient family detects zero, including empty parameter sets. -/
theorem completed_eq_zero_iff
    (x : AdicCompletion (variableIdeal (A := A) (ι := ι)) (MvPolynomial ι A)) :
    x = 0 ↔ ∀ d, completedCoefficient d x = 0 := by
  constructor
  · rintro rfl d
    exact completedCoefficient_zero d
  · intro hx
    apply AdicCompletion.ext_evalₐ
    intro m
    obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ _ m x)
    rw [map_zero, ← hp]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply (mem_pow_iff m p).mpr
    intro d hd
    exact (completedCoefficient_representative d m hd x p hp.symm).symm.trans (hx d)

/-- A nonzero completed element has a nonzero monomial coefficient. -/
theorem exists_coefficient_ne_zero
    (x : AdicCompletion (variableIdeal (A := A) (ι := ι)) (MvPolynomial ι A)) (hx : x ≠ 0) :
    ∃ d, completedCoefficient d x ≠ 0 := by
  by_contra h
  apply hx
  exact (completed_eq_zero_iff x).mpr (by simpa using h)

end LocalDensityMass.PolynomialCompletionCoefficients
