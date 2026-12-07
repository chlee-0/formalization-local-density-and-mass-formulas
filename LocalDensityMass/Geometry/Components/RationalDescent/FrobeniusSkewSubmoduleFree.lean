import LocalDensityMass.Geometry.Components.RationalDescent.FrobeniusSkewRightDivision
import LocalDensityMass.Foundations.GroupSchemes.LeftPrincipalSubmoduleFree

/-! Skew instantiation of the noncommutative submodule theorem.
No domain,principal-ideal or submodule-freeness certificate is supplied. -/
noncomputable section
namespace LocalDensityMass.FrobeniusSkewSubmoduleFree
open scoped LocalDensityMass.PrimitiveFrobeniusSkewModule
universe u v
variable {k : Type u} [Field k] [CharP k 2]

/-- Product nonvanishing gives this existing domain property. -/
def nativeNoZeroDivisors : NoZeroDivisors (SkewPolynomial k) where
  eq_zero_or_eq_zero_of_mul_eq_zero {a b} hab := by
    by_cases ha : a=0
    · exact Or.inl ha
    · right
      by_contra hb
      exact FrobeniusSkewDegree.mul_ne_zero ha hb hab

/-- All finite-coordinate submodules are finite free modules. -/
theorem free_finite_pi (n : ℕ) (N : Submodule (SkewPolynomial k) (Fin n → SkewPolynomial k)) :
    Module.Free (SkewPolynomial k) N ∧ Module.Finite (SkewPolynomial k) N := by
  letI := nativeNoZeroDivisors (k := k)
  letI := FrobeniusSkewRightDivision.principalLeftIdealRing (k := k)
  exact LeftPrincipalSubmoduleFree.free_finite_pi n N

/-- Milne14.50 for every finite free left module over same ring. -/
theorem free_finite {M : Type v} [AddCommGroup M] [Module (SkewPolynomial k) M]
    [Module.Free (SkewPolynomial k) M] [Module.Finite (SkewPolynomial k) M]
    (N : Submodule (SkewPolynomial k) M) :
    Module.Free (SkewPolynomial k) N ∧ Module.Finite (SkewPolynomial k) N := by
  letI := nativeNoZeroDivisors (k := k)
  letI := FrobeniusSkewRightDivision.principalLeftIdealRing (k := k)
  exact LeftPrincipalSubmoduleFree.free_finite N

end LocalDensityMass.FrobeniusSkewSubmoduleFree
