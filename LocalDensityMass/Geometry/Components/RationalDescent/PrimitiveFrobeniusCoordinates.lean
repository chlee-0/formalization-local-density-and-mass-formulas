import LocalDensityMass.Foundations.GroupSchemes.AugmentedConnectedTranscendence
import Mathlib.RingTheory.Bialgebra.Primitive
import Mathlib.RingTheory.HopfAlgebra.Basic

/-! Primitive submodule, semilinear squaring and entire finite
Frobenius-polynomial relations. No Ore module or classification is assumed. -/
noncomputable section
open scoped TensorProduct BigOperators
namespace LocalDensityMass.PrimitiveFrobeniusCoordinates
universe u
variable (k R : Type u) [Field k] [CommRing R] [HopfAlgebra k R]

abbrev Carrier := Coalgebra.skewPrimitive k (1 : R) 1

theorem mem_iff (r : R) : r ∈ Carrier k R ↔ Bialgebra.IsPrimitiveElem k r := Iff.rfl

variable [CharP k 2]

/-- The coefficient equation includes zero receiving rings; no CharP R instance. -/
theorem two_eq_zero (T : Type u) [CommRing T] [Algebra k T] : (2 : T) = 0 := by
  have hk : (1 : k)+1 = 0 := one_add_one_eq_two.trans (CharP.ofNat_eq_zero k 2)
  calc
    (2 : T) = (algebraMap k T) ((1 : k)+1) := by rw [map_add,map_one,one_add_one_eq_two]
    _ = 0 := by rw [hk,map_zero]

theorem square_primitive (r : R) (hr : Bialgebra.IsPrimitiveElem k r) :
    Bialgebra.IsPrimitiveElem k (r^2) := by
  apply Bialgebra.isPrimitiveElem_iff_comul_eq_tmul_add_tmul.mpr
  change (Bialgebra.comulAlgHom k R) (r^2) = _
  rw [map_pow,show (Bialgebra.comulAlgHom k R) r = (1 : R) ⊗ₜ[k] r + r ⊗ₜ[k] (1 : R)
    from hr.comul_eq_tmul_add_tmul,add_sq]
  simp only [Algebra.TensorProduct.tmul_pow,one_pow,two_eq_zero k (R ⊗[k] R),zero_mul,add_zero]

/-- Squaring is additive on the primitive submodule. -/
def frobenius : Carrier k R →+ Carrier k R where
  toFun r := ⟨r.1^2,square_primitive k R r.1 r.2⟩
  map_zero' := by apply Subtype.ext; exact zero_pow (by decide)
  map_add' r s := by
    apply Subtype.ext
    change (r.1+s.1)^2 = r.1^2+s.1^2
    simp only [add_sq,two_eq_zero k R,zero_mul,add_zero]

theorem frobenius_value (r : Carrier k R) : (frobenius k R r : R) = (r : R)^2 := rfl

/-- F(c r)=c^2 F(r), retaining the base Frobenius. -/
theorem frobenius_smul (c : k) (r : Carrier k R) :
    frobenius k R (c • r) = c^2 • frobenius k R r := by
  apply Subtype.ext
  change (c • (r : R))^2 = c^2 • (r : R)^2
  simp only [Algebra.smul_def,mul_pow,map_pow]

theorem iterate_value (n : ℕ) (r : Carrier k R) :
    ((frobenius k R)^[n] r : R) = (r : R)^(2^n) := by
  induction n with
  | zero => simp
  | succ n hn =>
    rw [Function.iterate_succ_apply']
    change (((frobenius k R)^[n] r : Carrier k R) : R)^2 = _
    rw [hn,← pow_mul,pow_succ 2 n]

theorem iterate_smul (n : ℕ) (c : k) (r : Carrier k R) :
    (frobenius k R)^[n] (c • r) = c^(2^n) • (frobenius k R)^[n] r := by
  apply Subtype.ext
  simp only [iterate_value,Submodule.coe_smul,Algebra.smul_def,mul_pow,map_pow]

/-- The finite coefficient action used in Milne's Frobenius-polynomial module. -/
def finiteAction (a : ℕ →₀ k) (r : Carrier k R) : Carrier k R :=
  a.sum fun n c => c • (frobenius k R)^[n] r

def linearizedPolynomial (a : ℕ →₀ k) : Polynomial k :=
  a.sum fun n c => Polynomial.monomial (2^n) c

theorem power_index_injective : Function.Injective (fun n : ℕ => 2^n) := by
  intro i j h
  rcases lt_trichotomy i j with hij|hij|hij
  · exact False.elim ((ne_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) hij)) h)
  · exact hij
  · exact False.elim ((ne_of_gt (Nat.pow_lt_pow_right (by decide : 1 < 2) hij)) h)

/-- Every Frobenius coefficient is recovered, not only the leading one. -/
theorem linearized_coeff (a : ℕ →₀ k) (n : ℕ) :
    (linearizedPolynomial k a).coeff (2^n) = a n := by
  classical
  simp only [linearizedPolynomial,Finsupp.sum,Polynomial.finsetSum_coeff,Polynomial.coeff_monomial]
  rw [Finset.sum_eq_single n]
  · simp
  · intro i hi hin
    rw [Finsupp.single_apply, if_neg (fun h => hin (power_index_injective h))]
  · intro hn
    simp only [Finsupp.mem_support_iff,not_not] at hn
    simp [hn]

theorem linearized_injective : Function.Injective (linearizedPolynomial k) := by
  intro a b h
  ext n
  have he := congrArg (fun P : Polynomial k => P.coeff (2^n)) h
  simpa only [linearized_coeff] using he

theorem finiteAction_value (a : ℕ →₀ k) (r : Carrier k R) :
    (finiteAction k R a r : R) = Polynomial.aeval (r : R) (linearizedPolynomial k a) := by
  classical
  simp [finiteAction,linearizedPolynomial,Finsupp.sum,iterate_value,Algebra.smul_def]

theorem finiteAction_zero (r : Carrier k R) : finiteAction k R 0 r = 0 := by
  simp [finiteAction]
theorem finiteAction_on_zero (a : ℕ →₀ k) : finiteAction k R a 0 = 0 := by
  classical
  simp [finiteAction,Finsupp.sum]

section ConnectedReduced
variable [IsReduced R] [PreconnectedSpace (PrimeSpectrum R)]

theorem primitive_aeval_injective (r : Carrier k R) (hr : r ≠ 0) :
    Function.Injective (Polynomial.aeval (r : R) : Polynomial k →ₐ[k] R) := by
  apply AugmentedConnectedTranscendence.aeval_injective (Bialgebra.counitAlgHom k R) r.1
  · exact r.2.counit_eq_zero
  · intro h
    exact hr (Subtype.ext h)

/-- Entire no-annihilator statement on primitive coordinates. No size certificate. -/
theorem finiteAction_eq_zero_iff (a : ℕ →₀ k) (r : Carrier k R) :
    finiteAction k R a r = 0 ↔ a = 0 ∨ r = 0 := by
  constructor
  · intro h
    by_cases hr : r = 0
    · exact Or.inr hr
    · left
      have he : Polynomial.aeval (r : R) (linearizedPolynomial k a) =
          Polynomial.aeval (r : R) (linearizedPolynomial k 0) := by
        rw [← finiteAction_value,← finiteAction_value,h,finiteAction_zero]
      exact linearized_injective k ((primitive_aeval_injective k R r hr) he)
  · rintro (rfl|rfl)
    · exact finiteAction_zero k R r
    · exact finiteAction_on_zero k R a
end ConnectedReduced
end LocalDensityMass.PrimitiveFrobeniusCoordinates
