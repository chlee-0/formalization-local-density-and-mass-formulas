/-
# Theta series over $F$: The cusp data of $\theta_Q$ are genus invariants, prime by prime

Let $F$ be totally real and $Q, Q'$ forms over $\mathcal{O}_F$ in the same genus (`FormSameGenus`: equivalent over every
$\mathfrak o_\mathfrak p$ and every $\mathbb{R}$). This file shows that $\theta_Q$ and $\theta_{Q'}$ have **the same constant term at every
cusp** and hence the same character on $\Gamma_0(\mathfrak N)$, so that $\theta_Q - \theta_{Q'}$ is a cusp form.

**Local to global, prime by prime** (`FormSameGenus.isometricGL_quot`). For every nonzero ideal $I$ there is
$\bar g \in \mathrm{GL}_n(\mathcal{O}_F/I)$ with $\bar Q(\bar g x) = \bar Q'(x)$. *Proof:* for each prime $\mathfrak p^e \,\|\, I$ reduce the local
isometry $g_\mathfrak p \in \mathrm{GL}_n(\mathfrak o_\mathfrak p)$ along $\mathfrak o_\mathfrak p \to \mathfrak o_\mathfrak p/\varpi^e \cong \mathcal{O}_F/\mathfrak p^e$
(`LocalDensity.NF.quotEquiv`), and glue by the Chinese remainder theorem
$\mathcal{O}_F/I \cong \prod_{\mathfrak p^e\|I}\mathcal{O}_F/\mathfrak p^e$ (Mathlib's `IsDedekindDomain.quotientEquivPiFactors`, `IsometricGL.piRing`).

**Consequences.**
* `gaussSumF_eq_of_formSameGenus`: $G_Q(a, 0, c) = G_{Q'}(a, 0, c)$ (substitute $r \mapsto \bar g r$ in $(\mathcal{O}_F/c)^n$);
* `associated_det_hessian`: $\det H' = w\det H$ with $w \in \mathcal{O}_F^\times$ (modulo $\det H'$ and $\det H$);
* `prod_sqrt_det_gramF_eq`: $\prod_v\sqrt{\det\sigma_v(A_{Q'})} = \prod_v\sqrt{\det\sigma_v(A_Q)}$ for totally positive definite forms
  ($N(w) = 1$ as $w \gg 0$);
* `thetaCuspConst_eq`, `thetaMultF_eq`, `thetaMultG_eq`: the theta constants at every cusp agree;
* **`tendsto_thetaQ_slash_genus`**: $\lim\theta_Q\,|_k\,A = \lim\theta_{Q'}\,|_k\,A$ for every $A \in \mathrm{SL}_2(F)$, and
  `exists_tendsto_thetaQ_slash`: The limit exists at every cusp (`tendsto_thetaQ_slash`);
* **`thetaCharF_eq_of_formSameGenus`**: $\chi_Q = \chi_{Q'}$ for a common level $\mathfrak N$;
* `thetaQ_mem_modularFormChar'`: $\theta_Q \in M_k(\Gamma_0(\mathfrak N), \chi_Q)$ for **every** degree $d \ge 1$ (the cusp condition
  from the explicit limits, no Koecher);
* **`thetaQ_sub_mem_cuspFormChar`**: $\theta_Q - \theta_{Q'} \in S_k(\Gamma_0(\mathfrak N), \chi_Q)$.

Over $\mathbb{Q}$ this is `Siegel.ThetaCuspidal` (`SameGenus.isometricGL_zmod`, `SameGenus.gaussSum_eq`, `SameGenus.det_hessian_eq`).

See Iwaniec, *Topics in Classical Automorphic Forms*, §10.4 (Gauss sums and the genus) [unverified]; Cassels,
*Rational Quadratic Forms*, Ch. 9, Lemma 4.2, Cor. 1 and its Note, p. 140 (over $\mathbb{Z}$: in a genus there is an $f^*$
properly equivalent to $f$ with $f^* \equiv g \pmod M$, a stronger statement than equivalence modulo $M$); Shimura (1973), §2 [unverified].
-/
import QuadFormsKB.Lattices.Forms
import QuadFormsKB.LocalDensity.NFBridge
import QuadFormsKB.Siegel.Genus
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.NumberTheory.GaussSum
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Summable
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import QuadFormsKB.HilbertModular.Congruence
import QuadFormsKB.HilbertModular.ThetaGamma0

open Matrix NumberField Complex Filter Topology IsDedekindDomain
open scoped MatrixGroups nonZeroDivisors

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace QuadFormsKB.HilbertModular

open QuadFormsKB.Siegel (IsometricGL)

/-! ### Equivalences over a product of rings, for any base ring -/

section Pi

variable {n : ℕ} {R : Type*} [CommRing R]

/-- **Equivalences glue over a product of rings** (any base ring $R$; the $\mathbb{Z}$-version is `Siegel.IsometricGL.pi`): if
$Q \sim Q'$ over every $T_i$ (via $f_i : R \to T_i$) then $Q \sim Q'$ over $\prod_iT_i$. -/
theorem IsometricGL.piRing {ι : Type*} {T : ι → Type*} [∀ i, CommRing (T i)] (f : ∀ i, R →+* T i)
    {Q Q' : QuadForm R n} (h : ∀ i, IsometricGL (Q.map (f i)) (Q'.map (f i))) :
    IsometricGL (Q.map (RingHom.pi f)) (Q'.map (RingHom.pi f)) := by
  choose g hg using h
  set G : Matrix (Fin n) (Fin n) (∀ i, T i) := Matrix.of fun a b i => (g i).val a b with hG
  set Gi : Matrix (Fin n) (Fin n) (∀ i, T i) := Matrix.of fun a b i => (g i)⁻¹.val a b with hGi
  have hmap : ∀ (M : ∀ j, Matrix (Fin n) (Fin n) (T j)) (i : ι),
      (Matrix.of fun a b j => M j a b : Matrix (Fin n) (Fin n) (∀ i, T i)).map (Pi.evalRingHom T i) =
        M i := fun M i => by ext a b; rfl
  have hinj : ∀ M M' : Matrix (Fin n) (Fin n) (∀ i, T i),
      (∀ i, M.map (Pi.evalRingHom T i) = M'.map (Pi.evalRingHom T i)) → M = M' := by
    intro M M' hM
    ext a b i
    have := congrFun (congrFun (hM i) a) b
    simpa using this
  have h1 : G * Gi = 1 := hinj _ _ fun i => by
    rw [Matrix.map_mul, hG, hGi, hmap (fun j => (g j).val), hmap (fun j => (g j)⁻¹.val),
      ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.map_one _ (map_zero _) (map_one _)]
  have h2 : Gi * G = 1 := hinj _ _ fun i => by
    rw [Matrix.map_mul, hG, hGi, hmap (fun j => (g j).val), hmap (fun j => (g j)⁻¹.val),
      ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.map_one _ (map_zero _) (map_one _)]
  refine ⟨⟨G, Gi, h1, h2⟩, fun x => ?_⟩
  change (Q.map (RingHom.pi f)).eval (G *ᵥ x) = _
  funext i
  have e1 := Siegel.map_eval_eq (Pi.evalRingHom T i) (Q.map (RingHom.pi f)) (G *ᵥ x)
  have e2 := Siegel.map_eval_eq (Pi.evalRingHom T i) (Q'.map (RingHom.pi f)) x
  rw [Lattices.QuadForm.map_map] at e1 e2
  have hc : (Pi.evalRingHom T i).comp (RingHom.pi f) = f i := by ext; rfl
  rw [hc] at e1 e2
  have e3 : (fun a => Pi.evalRingHom T i ((G *ᵥ x) a)) =
      (g i).val *ᵥ (fun a => Pi.evalRingHom T i (x a)) := by
    funext a
    rw [RingHom.map_mulVec, hG, hmap (fun j => (g j).val)]; rfl
  refine e1.trans (Eq.trans ?_ e2.symm)
  rw [e3]
  exact hg i _

end Pi

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {n : ℕ}

/-! ### From the genus to equivalence modulo an ideal (prime by prime) -/

/-- **Local equivalence reduces modulo $\mathfrak p^e$**: an equivalence over $\mathfrak o_\mathfrak p$ gives one over
$\mathcal{O}_F/\mathfrak p^e$, through $\mathfrak o_\mathfrak p \to \mathfrak o_\mathfrak p/\varpi^e \cong \mathcal{O}_F/\mathfrak p^e$. -/
theorem isometricGL_quot_pow {Q Q' : QuadForm (𝓞 F) n} (v : HeightOneSpectrum (𝓞 F)) (e : ℕ)
    (h : IsometricGL (Q.map (algebraMap (𝓞 F) (v.adicCompletionIntegers F)))
      (Q'.map (algebraMap (𝓞 F) (v.adicCompletionIntegers F)))) :
    IsometricGL (Q.map (Ideal.Quotient.mk (v.asIdeal ^ e))) (Q'.map (Ideal.Quotient.mk (v.asIdeal ^ e))) := by
  set g : v.adicCompletionIntegers F →+* 𝓞 F ⧸ v.asIdeal ^ e :=
    (LocalDensity.NF.quotEquiv v e).symm.toRingHom.comp (Ideal.Quotient.mk _) with hg
  have hgs : Function.Surjective g :=
    (LocalDensity.NF.quotEquiv v e).symm.surjective.comp Ideal.Quotient.mk_surjective
  have hcomp : g.comp (algebraMap (𝓞 F) (v.adicCompletionIntegers F)) = Ideal.Quotient.mk _ := by
    ext a
    simp only [hg, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
    rw [RingEquiv.symm_apply_eq, LocalDensity.NF.quotEquiv_mk]
  have := h.map_of_surjective g hgs
  rwa [Lattices.QuadForm.map_map, Lattices.QuadForm.map_map, hcomp] at this

/-- **Forms in one genus are equivalent modulo every nonzero ideal** $I$ of $\mathcal{O}_F$: there is
$\bar g \in \mathrm{GL}_n(\mathcal{O}_F/I)$ with $\bar Q(\bar gx) = \bar Q'(x)$. *Proof:* prime by prime (`isometricGL_quot_pow`) and the
Chinese remainder theorem (`IsDedekindDomain.quotientEquivPiFactors`, `IsometricGL.piRing`). -/
@[kb "cassels1978" "Ch. 9, Lemma 4.2, Cor. 1 and Note, p. 140 (over ℤ)"]
theorem _root_.QuadFormsKB.Lattices.FormSameGenus.isometricGL_quot {Q Q' : QuadForm (𝓞 F) n} (h : Lattices.FormSameGenus Q Q')
    {I : Ideal (𝓞 F)} (hI : I ≠ ⊥) :
    IsometricGL (Q.map (Ideal.Quotient.mk I)) (Q'.map (Ideal.Quotient.mk I)) := by
  classical
  set fac := UniqueFactorizationMonoid.factors I
  have hprime : ∀ P ∈ fac, P.IsPrime ∧ P ≠ ⊥ := by
    intro P hP
    have hp := UniqueFactorizationMonoid.prime_of_factor P hP
    exact ⟨(Ideal.prime_iff_isPrime hp.ne_zero).mp hp, hp.ne_zero⟩
  set vP : fac.toFinset → HeightOneSpectrum (𝓞 F) := fun P =>
    ⟨P.1, (hprime P.1 (Multiset.mem_toFinset.mp P.2)).1, (hprime P.1 (Multiset.mem_toFinset.mp P.2)).2⟩
  have hloc : ∀ P : fac.toFinset, IsometricGL (Q.map (Ideal.Quotient.mk ((P : Ideal (𝓞 F)) ^ fac.count (P : Ideal (𝓞 F)))))
      (Q'.map (Ideal.Quotient.mk ((P : Ideal (𝓞 F)) ^ fac.count (P : Ideal (𝓞 F))))) := fun P =>
    isometricGL_quot_pow (vP P) (fac.count (P : Ideal (𝓞 F))) (h.1 (vP P))
  have hpi := IsometricGL.piRing (fun P : fac.toFinset =>
    Ideal.Quotient.mk ((P : Ideal (𝓞 F)) ^ fac.count (P : Ideal (𝓞 F)))) hloc
  set e := IsDedekindDomain.quotientEquivPiFactors hI
  have := hpi.map_of_surjective e.symm.toRingHom e.symm.surjective
  have hcomp : e.symm.toRingHom.comp (RingHom.pi fun P : fac.toFinset =>
      Ideal.Quotient.mk ((P : Ideal (𝓞 F)) ^ fac.count (P : Ideal (𝓞 F)))) = Ideal.Quotient.mk I := by
    ext a
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
    rw [RingEquiv.symm_apply_eq]
    funext P
    rw [IsDedekindDomain.quotientEquivPiFactors_mk]
    rfl
  rwa [Lattices.QuadForm.map_map, Lattices.QuadForm.map_map, hcomp] at this

/-! ### Gauss sums are genus invariants -/

/-! ### The determinant -/

/-- $\det H$ is a genus invariant up to a unit: modulo $c$, $\det H' = \det(\bar g)^2\det H$ with $\bar g$ invertible. -/
lemma det_hessian_dvd {Q Q' : QuadForm (𝓞 F) n} (h : Lattices.FormSameGenus Q Q')
    (hD' : Q'.hessian.det ≠ 0) : Q'.hessian.det ∣ Q.hessian.det := by
  set I := Ideal.span {Q'.hessian.det}
  obtain ⟨g, hg⟩ := (h.isometricGL_quot (I := I) (by simpa [I] using hD')).hessian_eq
  have hd := congrArg Matrix.det hg
  have e : ∀ M : Matrix (Fin n) (Fin n) (𝓞 F), (M.map (Ideal.Quotient.mk I)).det =
      Ideal.Quotient.mk I M.det := fun M => by rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
  rw [Siegel.hessian_map, Siegel.hessian_map, det_mul, det_mul, det_transpose, e, e] at hd
  have h0 : Ideal.Quotient.mk I Q'.hessian.det = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.subset_span rfl)
  rw [h0] at hd
  have hu : IsUnit g.val.det := (Matrix.isUnit_iff_isUnit_det _).mp g.isUnit
  have : Ideal.Quotient.mk I Q.hessian.det = 0 := by
    have h2 : g.val.det * (Ideal.Quotient.mk I Q.hessian.det * g.val.det) = 0 := by
      rw [← mul_assoc]; exact hd
    have h3 := hu.mul_right_eq_zero.mp h2
    exact (hu.mul_left_eq_zero).mp h3
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp this)

/-- **The determinant of the Hessian is a genus invariant up to a unit**: $\det H' = w\det H$, $w \in \mathcal{O}_F^\times$. -/
theorem associated_det_hessian {Q Q' : QuadForm (𝓞 F) n} (h : Lattices.FormSameGenus Q Q')
    (hD : Q.hessian.det ≠ 0) (hD' : Q'.hessian.det ≠ 0) : Associated Q.hessian.det Q'.hessian.det :=
  associated_of_dvd_dvd (det_hessian_dvd h.symm hD) (det_hessian_dvd h hD')

lemma det_hessian_ne_zero {Q : QuadForm (𝓞 F) n} (hQ : IsTotPosGram (gramF Q)) : Q.hessian.det ≠ 0 := by
  intro h
  apply hessF_det_ne_zero hQ
  rw [hessF, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h, map_zero]

lemma det_gramF_map (Q : QuadForm (𝓞 F) n) (v : InfinitePlace F) :
    ((gramF Q).map (realEmb F v)).det =
      realEmb F v ((1 / 2 : F) ^ n * algebraMap (𝓞 F) F Q.hessian.det) := by
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, gramF_eq, det_smul, Fintype.card_fin, hessF,
    ← RingHom.mapMatrix_apply, ← RingHom.map_det]

/-- **The archimedean factor of the theta constants is a genus invariant**: for totally positive definite $Q, Q'$ in one
genus, $\prod_v\sqrt{\det\sigma_v(A_{Q'})} = \prod_v\sqrt{\det\sigma_v(A_Q)}$. *Proof:* $\det H' = w\det H$ with $w$ a unit
(`associated_det_hessian`), $\sigma_v(w) > 0$ (both determinants are), so $N(w) = |N(w)| = 1$. -/
theorem prod_sqrt_det_gramF_eq {Q Q' : QuadForm (𝓞 F) n} (hQ : IsTotPosGram (gramF Q))
    (hQ' : IsTotPosGram (gramF Q')) (h : Lattices.FormSameGenus Q Q') :
    ∏ v, Real.sqrt ((gramF Q').map (realEmb F v)).det = ∏ v, Real.sqrt ((gramF Q).map (realEmb F v)).det := by
  obtain ⟨u, hu⟩ := associated_det_hessian h (det_hessian_ne_zero hQ) (det_hessian_ne_zero hQ')
  have hx : ∀ v, 0 < ((gramF Q).map (realEmb F v)).det := fun v => (hQ v).det_pos
  have hx' : ∀ v, 0 < ((gramF Q').map (realEmb F v)).det := fun v => (hQ' v).det_pos
  have hrel : ∀ v, ((gramF Q').map (realEmb F v)).det =
      ((gramF Q).map (realEmb F v)).det * realEmb F v (u : F) := by
    intro v
    rw [det_gramF_map, det_gramF_map, ← hu, map_mul, map_mul, map_mul, map_mul, mul_assoc]
  have hupos : ∀ v, 0 < realEmb F v (u : F) := fun v => by
    have := hx' v; rw [hrel v] at this; exact pos_of_mul_pos_right this (hx v).le
  have hN : ∏ v, Real.sqrt (realEmb F v (u : F)) = 1 := by
    have hsq : (∏ v, Real.sqrt (realEmb F v (u : F))) ^ 2 = 1 := by
      rw [← Finset.prod_pow]
      simp_rw [Real.sq_sqrt (hupos _).le]
      have h1 := abs_unitNorm u
      rw [unitNorm, abs_of_pos (Finset.prod_pos fun v _ => hupos v)] at h1
      exact h1
    have hnn : 0 ≤ ∏ v, Real.sqrt (realEmb F v (u : F)) := Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _
    nlinarith [sq_nonneg (∏ v, Real.sqrt (realEmb F v (u : F)) - 1)]
  simp_rw [hrel, Real.sqrt_mul (hx _).le]
  rw [Finset.prod_mul_distrib, hN, mul_one]

/-! ### The theta constants at every cusp are genus invariants -/

/-! ### Limits at every cusp -/

/-! ### The character and cuspidality -/

/-! ### The level is a genus invariant -/

end QuadFormsKB.HilbertModular
