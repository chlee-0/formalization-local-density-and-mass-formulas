import LocalDensityMass.Geometry.Components.RationalDescent.PrimitiveFrobeniusSkewModule

/-! Skew action on every commutative scalar algebra by squaring.
No central coefficient algebra on the skew ring and no action certificate. -/
noncomputable section
namespace LocalDensityMass.FrobeniusSkewAlgebraAction
open scoped LocalDensityMass.PrimitiveFrobeniusSkewModule
universe u
variable (k T : Type u) [Field k] [CharP k 2] [CommRing T] [Algebra k T]

def square : T →+ T where
  toFun x := x^2
  map_zero' := zero_pow (by decide)
  map_add' x y := by
    simp only [add_sq,PrimitiveFrobeniusCoordinates.two_eq_zero k T,zero_mul,add_zero]

theorem square_iterate (n : ℕ) (x : T) : (square k T)^[n] x = x^(2^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change ((square k T)^[n] x)^2 = _
    rw [ih,← pow_mul,pow_succ]

def iterateEnd : Multiplicative ℕ →* AddMonoid.End T where
  toFun j := @HPow.hPow (AddMonoid.End T) ℕ (AddMonoid.End T) inferInstance (square k T) j.toAdd
  map_one' := pow_zero _
  map_mul' j l := pow_add _ j.toAdd l.toAdd

def representation : SkewPolynomial k →+* AddMonoid.End T :=
  SkewMonoidAlgebra.liftNCRingHom (Module.toAddMonoidEnd k T)
    (iterateEnd k T) (by
      intro c j
      apply AddMonoidHom.ext
      intro x
      change c^(2^j.toAdd) • (square k T)^[j.toAdd] x =
        (square k T)^[j.toAdd] (c • x)
      simp only [square_iterate,Algebra.smul_def,mul_pow,map_pow])

def algebraModule : Module (SkewPolynomial k) T := Module.compHom T (representation k T)
local instance : Module (SkewPolynomial k) T := algebraModule k T

theorem monomial_smul (j : ℕ) (c : k) (x : T) :
    (SkewPolynomial.monomial j c) • x = c • x^(2^j) := by
  change (SkewMonoidAlgebra.liftNC
    (Module.toAddMonoidEnd k T).toAddMonoidHom (iterateEnd k T)
    (SkewMonoidAlgebra.single (Multiplicative.ofAdd j) c)) x = _
  rw [SkewMonoidAlgebra.liftNC_single]
  exact congrArg (fun y : T => c • y) (square_iterate k T j x)

theorem constant_smul (c : k) (x : T) : (SkewPolynomial.C c) • x = c • x := by
  simpa using monomial_smul k T 0 c x

theorem variable_smul (x : T) : (SkewPolynomial.X : SkewPolynomial k) • x = x^2 := by
  rw [SkewPolynomial.X,monomial_smul]
  simp

variable {k T} {R : Type u} [CommRing R] [HopfAlgebra k R]
open PrimitiveFrobeniusCoordinates

theorem compatible_iterate (f : Carrier k R →ₗ[k] T)
    (hf : ∀ m, f (frobenius k R m)=f m^2) (j : ℕ) (m : Carrier k R) :
    f ((frobenius k R)^[j] m)=f m^(2^j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply',hf,ih,← pow_mul,pow_succ]

/-- A compatible linear map respects the entire skew action. -/
def compatible (f : Carrier k R →ₗ[k] T)
    (hf : ∀ m, f (frobenius k R m)=f m^2) : Carrier k R →ₗ[SkewPolynomial k] T where
  toFun := f
  map_add' := f.map_add
  map_smul' p m := by
    classical
    conv_lhs => rw [← SkewPolynomial.sum_monomial p]
    conv_rhs => rw [← SkewPolynomial.sum_monomial p]
    simp only [SkewPolynomial.sum_def,Finset.sum_smul,map_sum,
      PrimitiveFrobeniusSkewModule.monomial_smul,map_smul,RingHom.id_apply,compatible_iterate f hf,
      monomial_smul]

/-- Algebra postcomposition preserves the whole skew action. -/
theorem algHom_smul {V : Type u} [CommRing V] [Algebra k V]
    (φ : T →ₐ[k] V) (p : SkewPolynomial k) (x : T) :
    letI := algebraModule k V
    φ (p • x)=p • φ x := by
  letI := algebraModule k V
  classical
  conv_lhs => rw [← SkewPolynomial.sum_monomial p]
  conv_rhs => rw [← SkewPolynomial.sum_monomial p]
  simp only [SkewPolynomial.sum_def,Finset.sum_smul,map_sum,monomial_smul,map_smul,map_pow]

end LocalDensityMass.FrobeniusSkewAlgebraAction
