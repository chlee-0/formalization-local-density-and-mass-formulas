import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.RingTheory.Etale.StandardEtale

/-! The analytic inverse step for a standard étale polynomial presentation.
Unlike a strictly differentiable chart alone, the analytic inverse theorem
gives an analytic function on a neighborhood of every point of the cylinder.
This is the local analytic step behind Cho 3.25. -/

noncomputable section

open Filter Function Set
open scoped Topology

namespace LocalDensityMass.Manuscript.Section08

section Implicit

variable {K E : Type*} [NontriviallyNormedField K] [CompleteSpace K]
  [NormedAddCommGroup E] [NormedSpace K E] [CompleteSpace E] [FiniteDimensional K E]

/-- A continuous choice of a simple root of an analytic equation is analytic.
The inverse is the analytic inverse of (base coordinates, equation), not an
arbitrarily chosen differentiable parametrization. -/
theorem choCylinder_simpleRoot_analyticAt
    (q : E × K → K) (r : E → K) (a : E)
    (hq : AnalyticAt K q (a, r a)) (hr : ContinuousAt r a)
    (hzero : ∀ᶠ x in 𝓝 a, q (x, r x) = 0)
    (hder : fderiv K q (a, r a) (0, 1) ≠ 0) :
    AnalyticAt K r a := by
  let P (z : E × K) := (z.1, q z)
  let T := fderiv K q (a, r a)
  let D : (E × K) →L[K] (E × K) := (ContinuousLinearMap.fst K E K).prod T
  have hker : D.ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro z hz
    have h₁ : z.1 = 0 := congrArg Prod.fst hz
    have h₂ : T z = 0 := congrArg Prod.snd hz
    have he : z = z.2 • ((0, 1) : E × K) := by
      apply Prod.ext
      · simpa using h₁
      · simp
    rw [he, map_smul, smul_eq_mul, mul_eq_zero] at h₂
    exact Prod.ext h₁ (h₂.resolve_right hder)
  have hrange : D.range = ⊤ :=
    LinearMap.range_eq_top.mpr (LinearMap.surjective_of_injective (LinearMap.ker_eq_bot.mp hker))
  let d : (E × K) ≃L[K] (E × K) := ContinuousLinearEquiv.ofBijective D hker hrange
  have hd : d.toContinuousLinearMap = D := ContinuousLinearEquiv.coe_ofBijective _ _ _
  have ha : AnalyticAt K P (a, r a) := analyticAt_fst.prod hq
  have hD : fderiv K P (a, r a) = D :=
    (hasFDerivAt_fst.prodMk hq.hasStrictFDerivAt.hasFDerivAt).fderiv
  have hStrict : HasStrictFDerivAt P d.toContinuousLinearMap (a, r a) := by
    rw [hd, ← hD]
    exact ha.hasStrictFDerivAt
  let e := hStrict.toOpenPartialHomeomorph P
  have he : (e : E × K → E × K) = P := hStrict.toOpenPartialHomeomorph_coe
  have hs : (a, r a) ∈ e.source := hStrict.mem_toOpenPartialHomeomorph_source
  have hv : e (a, r a) = (a, 0) := by
    rw [he]
    have hz : (fun x : E => q (x, r x)) =ᶠ[𝓝 a] (fun _ => (0 : K)) := hzero
    exact Prod.ext rfl hz.eq_of_nhds
  have hInv := e.analyticAt_symm' hs (he.symm ▸ ha)
    (show fderiv K e (a, r a) = d.toContinuousLinearMap by rw [he]; exact hStrict.hasFDerivAt.fderiv)
  rw [hv] at hInv
  have hpair : AnalyticAt K (fun x : E => (x, (0 : K))) a := analyticAt_id.prod analyticAt_const
  have hComp : AnalyticAt K (fun x : E => e.symm (x, 0)) a :=
    AnalyticAt.comp (f := fun x : E => (x, (0 : K))) (g := (e.symm : E × K → E × K)) hInv hpair
  have hFun : AnalyticAt K (fun x : E => (e.symm (x, 0)).2) a :=
    AnalyticAt.comp (f := fun x : E => e.symm (x, 0)) (g := Prod.snd) analyticAt_snd hComp
  apply hFun.congr
  have hNear : ∀ᶠ x in 𝓝 a, (x, r x) ∈ e.source :=
    (continuousAt_id.prodMk hr).eventually_mem (e.open_source.mem_nhds hs)
  filter_upwards [hNear, hzero] with x hx hxzero
  have hh : e (x, r x) = (x, 0) := by rw [he]; exact Prod.ext rfl hxzero
  rw [← hh, e.left_inv hx]

end Implicit

section PolynomialEvaluation

variable {K E R : Type*} [NontriviallyNormedField K] [NormedAddCommGroup E]
  [NormedSpace K E] [CommRing R]

/-- Evaluation of a polynomial with analytic varying coefficients and argument. -/
theorem choCylinder_polynomial_analyticAt (c : E → R →+* K) (t : E → K) (a : E)
    (hc : ∀ b : R, AnalyticAt K (fun x => c x b) a)
    (ht : AnalyticAt K t a) (p : Polynomial R) :
    AnalyticAt K (fun x => p.eval₂ (c x) (t x)) a := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa only [Polynomial.eval₂_add] using hp.fun_add hq
  | monomial n b =>
    simpa only [Polynomial.eval₂_monomial] using! (hc b).fun_mul (ht.fun_pow n)

/-- Evaluation of a multivariate polynomial in analytic functions. -/
theorem choCylinder_mvPolynomial_analyticAt {ι : Type*} (c : R →+* K)
    (t : ι → E → K) (a : E) (ht : ∀ j, AnalyticAt K (t j) a)
    (p : MvPolynomial ι R) :
    AnalyticAt K (fun x => MvPolynomial.eval₂ c (fun j => t j x) p) a := by
  induction p using MvPolynomial.induction_on with
  | C b => simpa only [MvPolynomial.eval₂_C] using (analyticAt_const (v := c b) (x := a))
  | add p q hp hq => simpa only [MvPolynomial.eval₂_add] using hp.fun_add hq
  | mul_X p j hp => simpa only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X] using! hp.fun_mul (ht j)

end PolynomialEvaluation

end LocalDensityMass.Manuscript.Section08
