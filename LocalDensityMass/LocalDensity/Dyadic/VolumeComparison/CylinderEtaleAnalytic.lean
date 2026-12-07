import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.CylinderImplicitAnalytic

/-! Analytic evaluation of a standard étale algebra using the simple root selected by the continuous integral chart. -/

noncomputable section

namespace LocalDensityMass.Manuscript.Section08

open Polynomial Filter Function

variable {K E A S : Type*} [NontriviallyNormedField K] [CompleteSpace K]
  [NormedAddCommGroup E] [NormedSpace K E] [CompleteSpace E] [FiniteDimensional K E]
  [CommRing A] [Algebra A K] [CommRing S] [Algebra A S]
variable {ι : Type*} [Algebra (MvPolynomial ι A) S]
  [IsScalarTower A (MvPolynomial ι A) S]

local notation "R" => MvPolynomial ι A

private theorem choCylinder_etaleCoefficients
    (x : E → S →ₐ[A] K) (a : E)
    (hc : ∀ j : ι, AnalyticAt K (fun w => x w (algebraMap R S (MvPolynomial.X j))) a)
    (b : R) :
    AnalyticAt K (fun w => x w (algebraMap R S b)) a := by
  have h (w : E) : (x w).toRingHom.comp (algebraMap R S) =
      MvPolynomial.eval₂Hom (algebraMap A K) (fun j => x w (algebraMap R S (MvPolynomial.X j))) := by
    apply MvPolynomial.ringHom_ext
    · intro b
      rw [MvPolynomial.eval₂Hom_C, RingHom.comp_apply, ← MvPolynomial.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply A R S]
      exact (x w).commutes b
    · intro j
      rw [MvPolynomial.eval₂Hom_X']
      rfl
  convert choCylinder_mvPolynomial_analyticAt (algebraMap A K)
    (fun j w => x w (algebraMap R S (MvPolynomial.X j))) a hc b using 1
  funext w
  exact DFunLike.congr_fun (h w) b

/-- The generator of the standard étale presentation has the analytic simple
root selected by the receiving-algebra point. -/
theorem choCylinder_standardEtale_root_analyticAt
    (P : StandardEtalePresentation R S)
    (x : E → S →ₐ[A] K) (a : E)
    (hc : ∀ j : ι, AnalyticAt K (fun w => x w (algebraMap R S (MvPolynomial.X j))) a)
    (hcont : ContinuousAt (fun w => x w P.x) a) :
    AnalyticAt K (fun w => x w P.x) a := by
  let c (w : E) : R →+* K := (x w).toRingHom.comp (algebraMap R S)
  let r (w : E) := x w P.x
  let q (z : E × K) := P.f.eval₂ (c z.1) z.2
  have hEval (w : E) (p : Polynomial R) :
      p.eval₂ (c w) (r w) = x w (aeval P.x p) := by
    change p.eval₂ (c w) (r w) = (x w).toRingHom (aeval P.x p)
    rw [Polynomial.aeval_def, Polynomial.hom_eval₂]
    <;> rfl
  have hz (w : E) : q (w, r w) = 0 := by
    change P.f.eval₂ (c w) (r w) = 0
    rw [hEval w P.f, P.hasMap.1, map_zero]
  have hCoeffs (b : R) : AnalyticAt K (fun w => c w b) a :=
    choCylinder_etaleCoefficients x a hc b
  have ha : AnalyticAt K q (a, r a) :=
    choCylinder_polynomial_analyticAt (fun z : E × K => c z.1) Prod.snd (a, r a)
      (fun b => AnalyticAt.comp (f := (Prod.fst : E × K → E))
        (g := fun w : E => c w b) (hCoeffs b) analyticAt_fst) analyticAt_snd P.f
  have hderiv : fderiv K q (a, r a) (0, 1) =
      P.f.derivative.eval₂ (c a) (r a) := by
    let line : K → E × K := fun t => (a,t)
    let L : K →L[K] E × K := (0 : K →L[K] E).prod (ContinuousLinearMap.id K K)
    have hline : HasFDerivAt line L (r a) :=
      (hasFDerivAt_const a (r a)).prodMk (hasFDerivAt_id (r a))
    have h₁ := (ha.hasStrictFDerivAt.hasFDerivAt.comp (r a) hline).fderiv
    have h₂ : HasFDerivAt (q ∘ line)
        (ContinuousLinearMap.smulRight (1 : K →L[K] K)
          ((P.f.map (c a)).derivative.eval (r a))) (r a) := by
      have hfun : q ∘ line = (fun t : K => (P.f.map (c a)).eval t) := by
        funext t
        change P.f.eval₂ (c a) t = (P.f.map (c a)).eval t
        rw [Polynomial.eval₂_eq_eval_map]
      rw [hfun]
      exact (P.f.map (c a)).hasFDerivAt (r a)
    have h := congrArg (fun f : K →L[K] K => f 1) (h₁.symm.trans h₂.fderiv)
    simpa only [ContinuousLinearMap.comp_apply, L, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.zero_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.one_apply, one_smul,
      Polynomial.derivative_map, ← Polynomial.eval₂_eq_eval_map] using h
  have hunit := (P.hasMap.isUnit_derivative_f).map (x a)
  apply choCylinder_simpleRoot_analyticAt q r a ha hcont (Filter.Eventually.of_forall hz)
  rw [hderiv, hEval]
  exact hunit.ne_zero

/-- The second generator of the standard étale presentation is an inverse
of the denominator evaluated at the root. -/
private theorem choCylinder_standardEtale_second_generator
    (P : StandardEtalePresentation R S) :
    P.toPresentation.val (1 : Fin 2) * aeval P.x P.g = 1 := by
  have h := P.toPresentation.aeval_val_relation (1 : Fin 2)
  change MvPolynomial.aeval P.toPresentation.val
    (Polynomial.Bivariate.equivMvPolynomial R
      ((X : Polynomial (Polynomial R)) * C P.g - 1)) = 0 at h
  let recv : Polynomial (Polynomial R) →ₐ[R] S :=
    (MvPolynomial.aeval P.toPresentation.val).comp (Polynomial.Bivariate.equivMvPolynomial R).toAlgHom
  have hrel : recv ((X : Polynomial (Polynomial R)) * C P.g - 1) = 0 := h
  have hX : recv X = P.toPresentation.val 1 := by
    change MvPolynomial.aeval P.toPresentation.val (Polynomial.Bivariate.equivMvPolynomial R X) = _
    rw [Polynomial.Bivariate.equivMvPolynomial_X, MvPolynomial.aeval_X]
  have hC : recv (C P.g) = aeval P.x P.g :=
    P.aeval_val_equivMvPolynomial P.g
  have hmul : recv ((X : Polynomial (Polynomial R)) * C P.g) =
      P.toPresentation.val 1 * aeval P.x P.g :=
    (map_mul recv X (C P.g)).trans (congrArg₂ (· * ·) hX hC)
  apply sub_eq_zero.mp
  calc
    _ = recv ((X : Polynomial (Polynomial R)) * C P.g) - recv 1 :=
      congrArg₂ (· - ·) hmul.symm (map_one recv).symm
    _ = recv ((X : Polynomial (Polynomial R)) * C P.g - 1) :=
      (map_sub recv ((X : Polynomial (Polynomial R)) * C P.g) 1).symm
    _ = 0 := hrel

/-- All algebra elements, not just the root, have analytic evaluations
on the selected standard étale branch. -/
theorem choCylinder_standardEtale_eval_analyticAt
    (P : StandardEtalePresentation R S)
    (x : E → S →ₐ[A] K) (a : E)
    (hc : ∀ j : ι, AnalyticAt K (fun w => x w (algebraMap R S (MvPolynomial.X j))) a)
    (hcont : ContinuousAt (fun w => x w P.x) a)
    (b : S) :
    AnalyticAt K (fun w => x w b) a := by
  let c (w : E) : R →+* K := (x w).toRingHom.comp (algebraMap R S)
  let r (w : E) := x w P.x
  let s (w : E) := x w (P.toPresentation.val (1 : Fin 2))
  have hr : AnalyticAt K r a := choCylinder_standardEtale_root_analyticAt P x a hc hcont
  have hCoeffs (p : R) : AnalyticAt K (fun w => c w p) a :=
    choCylinder_etaleCoefficients x a hc p
  have hEval (w : E) (p : Polynomial R) : p.eval₂ (c w) (r w) = x w (aeval P.x p) := by
    change p.eval₂ (c w) (r w) = (x w).toRingHom (aeval P.x p)
    rw [Polynomial.aeval_def, Polynomial.hom_eval₂] <;> rfl
  have hG (w : E) : P.g.eval₂ (c w) (r w) * s w = 1 := by
    rw [hEval]
    change x w (aeval P.x P.g) * x w (P.toPresentation.val (1 : Fin 2)) = 1
    rw [← map_mul, mul_comm (aeval P.x P.g) (P.toPresentation.val (1 : Fin 2)),
      choCylinder_standardEtale_second_generator P, map_one]
  have hs : AnalyticAt K s a := by
    have he : s = fun w => (P.g.eval₂ (c w) (r w))⁻¹ :=
      funext fun w => eq_inv_of_mul_eq_one_left ((mul_comm _ _).trans (hG w))
    rw [he]
    exact (choCylinder_polynomial_analyticAt c r a hCoeffs hr P.g).inv
      (fun hz => by simpa [hz] using hG a)
  let recv : Polynomial (Polynomial R) →ₐ[R] S :=
    (MvPolynomial.aeval P.toPresentation.val).comp (Polynomial.Bivariate.equivMvPolynomial R).toAlgHom
  let h (w : E) : Polynomial (Polynomial R) →+* K := (x w).toRingHom.comp recv.toRingHom
  have hAnalytic (p : Polynomial R) : AnalyticAt K (fun w => h w (C p)) a := by
    have he : (fun w => h w (C p)) = fun w => p.eval₂ (c w) (r w) := by
      funext w
      change x w (MvPolynomial.aeval P.toPresentation.val
        (Polynomial.Bivariate.equivMvPolynomial R (C p))) = _
      rw [P.aeval_val_equivMvPolynomial, hEval]
    rw [he]
    exact choCylinder_polynomial_analyticAt c r a hCoeffs hr p
  have hx : AnalyticAt K (fun w => h w X) a := by
    have he : (fun w => h w X) = s := by
      funext w
      change x w (MvPolynomial.aeval P.toPresentation.val
        (Polynomial.Bivariate.equivMvPolynomial R X)) = x w (P.toPresentation.val 1)
      rw [Polynomial.Bivariate.equivMvPolynomial_X, MvPolynomial.aeval_X]
    rw [he]
    exact hs
  have hsurj : Function.Surjective recv :=
    P.toPresentation.toGenerators.aeval_val_surjective.comp
      (Polynomial.Bivariate.equivMvPolynomial R).surjective
  obtain ⟨q, hq⟩ := hsurj b
  have he : (fun w => x w b) = fun w => h w q := by
    funext w
    change x w b = x w (recv q)
    exact congrArg (x w) hq.symm
  rw [he]
  have hout (w : E) : h w = Polynomial.eval₂RingHom ((h w).comp C) (h w X) := by
    apply Polynomial.ringHom_ext
    · intro b
      change h w (C b) = (C b).eval₂ ((h w).comp C) (h w X)
      rw [Polynomial.eval₂_C] <;> rfl
    · change h w X = X.eval₂ ((h w).comp C) (h w X)
      rw [Polynomial.eval₂_X]
  have he' : (fun w => h w q) =
      fun w => q.eval₂ ((h w).comp C) (h w X) :=
    funext fun w => DFunLike.congr_fun (hout w) q
  rw [he']
  exact choCylinder_polynomial_analyticAt (fun w => (h w).comp C) (fun w => h w X)
    a hAnalytic hx q

end LocalDensityMass.Manuscript.Section08
