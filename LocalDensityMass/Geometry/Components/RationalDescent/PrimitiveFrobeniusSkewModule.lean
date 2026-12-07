import LocalDensityMass.Geometry.Components.RationalDescent.PrimitiveFrobeniusCoordinates
import Mathlib.Algebra.SkewPolynomial.Basic
import Mathlib.Algebra.Module.End
import Mathlib.Algebra.Module.Hom
import Mathlib.Algebra.Module.RingHom
import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.Algebra.CharP.Frobenius

noncomputable section
namespace LocalDensityMass.PrimitiveFrobeniusSkewModule
universe u
open PrimitiveFrobeniusCoordinates
variable (k : Type u) [Field k] [CharP k 2]

/-- The coefficient twist is the iterated Frobenius, including degree zero. -/
scoped instance coefficientAction : MulSemiringAction (Multiplicative ℕ) k where
  smul n c := iterateFrobenius k 2 n.toAdd c
  one_smul c := iterateFrobenius_zero_apply k 2 c
  mul_smul n m c := iterateFrobenius_add_apply k 2 n.toAdd m.toAdd c
  smul_zero n := map_zero (iterateFrobenius k 2 n.toAdd)
  smul_add n c d := map_add (iterateFrobenius k 2 n.toAdd) c d
  smul_one n := map_one (iterateFrobenius k 2 n.toAdd)
  smul_mul n c d := map_mul (iterateFrobenius k 2 n.toAdd) c d

open scoped PrimitiveFrobeniusSkewModule

 theorem coefficientAction_value (j : ℕ) (c : k) :
    (Multiplicative.ofAdd j) • c = c^(2^j) := rfl

 theorem twist_value (c : k) : SkewPolynomial.φ c = c^2 := by
  change c^(2^1) = c^2
  rw [pow_one]

/-- Skew multiplication has the characteristic-two Frobenius twist. -/
theorem variable_constant (c : k) :
    (SkewPolynomial.X : SkewPolynomial k) * SkewPolynomial.C c =
      SkewPolynomial.C (c^2) * SkewPolynomial.X := by
  rw [SkewPolynomial.X, SkewPolynomial.monomial_mul_C,
    SkewPolynomial.C_mul_monomial]
  simp [coefficientAction_value]

/-- Finite coefficients, with only the multiplicative-natural index renamed. -/
def coefficients (p : SkewPolynomial k) : ℕ →₀ k :=
  (SkewMonoidAlgebra.coeff p).equivMapDomain ⟨Multiplicative.toAdd, Multiplicative.ofAdd, fun _ => rfl, fun _ => rfl⟩

theorem coefficients_value (p : SkewPolynomial k) (j : ℕ) :
    coefficients k p j = SkewPolynomial.coeff p j := rfl

theorem coefficients_eq_zero_iff (p : SkewPolynomial k) : coefficients k p = 0 ↔ p = 0 := by
  constructor
  · intro h
    apply SkewMonoidAlgebra.coeff_injective
    ext j
    have hj := congrArg (fun a : ℕ →₀ k => a j.toAdd) h
    change (SkewMonoidAlgebra.coeff p) j = 0 at hj
    exact hj
  · rintro rfl
    simp [coefficients]

variable (R : Type u) [CommRing R] [HopfAlgebra k R]

/-- The additive endomorphism monoid retains the whole Frobenius iterate. -/
def iterateEnd : Multiplicative ℕ →* AddMonoid.End (Carrier k R) where
  toFun j := @HPow.hPow (AddMonoid.End (Carrier k R)) ℕ
    (AddMonoid.End (Carrier k R)) inferInstance (frobenius k R) j.toAdd
  map_one' := pow_zero _
  map_mul' j l := pow_add _ j.toAdd l.toAdd

theorem iterateEnd_value (j : ℕ) (r : Carrier k R) :
    iterateEnd k R (Multiplicative.ofAdd j) r = (frobenius k R)^[j] r := rfl

/-- The skew ring representation on primitives, constructed from semilinearity. -/
def representation : SkewPolynomial k →+* AddMonoid.End (Carrier k R) :=
  SkewMonoidAlgebra.liftNCRingHom (Module.toAddMonoidEnd k (Carrier k R))
    (iterateEnd k R) (by
      intro c j
      apply AddMonoidHom.ext
      intro r
      change c^(2^j.toAdd) • (frobenius k R)^[j.toAdd] r =
        (frobenius k R)^[j.toAdd] (c • r)
      exact (iterate_smul k R j.toAdd c r).symm)

/-- No module certificate is received: restrict the endomorphism action. -/
scoped instance primitiveModule : Module (SkewPolynomial k) (Carrier k R) :=
  Module.compHom (Carrier k R) (representation k R)

 theorem monomial_smul (j : ℕ) (c : k) (r : Carrier k R) :
    (SkewPolynomial.monomial j c) • r = c • (frobenius k R)^[j] r := by
  change (SkewMonoidAlgebra.liftNC
    (Module.toAddMonoidEnd k (Carrier k R)).toAddMonoidHom (iterateEnd k R)
    (SkewMonoidAlgebra.single (Multiplicative.ofAdd j) c)) r = _
  rw [SkewMonoidAlgebra.liftNC_single]
  rfl

 theorem constant_smul (c : k) (r : Carrier k R) :
    (SkewPolynomial.C c) • r = c • r := monomial_smul k R 0 c r

 theorem variable_smul (r : Carrier k R) :
    (SkewPolynomial.X : SkewPolynomial k) • r = frobenius k R r := by
  rw [SkewPolynomial.X, monomial_smul]
  simp

/-- The module action is exactly the whole finite coefficient action. -/
theorem smul_eq_finiteAction (p : SkewPolynomial k) (r : Carrier k R) :
    p • r = finiteAction k R (coefficients k p) r := by
  classical
  conv_lhs => rw [← SkewPolynomial.sum_monomial p]
  simp only [SkewPolynomial.sum_def, Finset.sum_smul, monomial_smul]
  rw [finiteAction, coefficients, Finsupp.sum_equivMapDomain]
  exact (SkewPolynomial.sum_def p (fun j c => c • (frobenius k R)^[j] r)).symm

 theorem smul_value (p : SkewPolynomial k) (r : Carrier k R) :
    ((p • r : Carrier k R) : R) = Polynomial.aeval (r : R) (linearizedPolynomial k (coefficients k p)) := by
  rw [smul_eq_finiteAction, finiteAction_value]

variable [IsReduced R] [PreconnectedSpace (PrimeSpectrum R)]

 theorem smul_eq_zero_iff (p : SkewPolynomial k) (r : Carrier k R) :
    p • r = 0 ↔ p = 0 ∨ r = 0 := by
  rw [smul_eq_finiteAction, finiteAction_eq_zero_iff, coefficients_eq_zero_iff]

/-- Noncommutative torsion-freeness, derived from the whole no-annihilator law. -/
theorem primitiveTorsionFree : Module.IsTorsionFree (SkewPolynomial k) (Carrier k R) :=
  Module.IsTorsionFree.of_smul_eq_zero (fun p r h => (smul_eq_zero_iff k R p r).mp h)

end LocalDensityMass.PrimitiveFrobeniusSkewModule
