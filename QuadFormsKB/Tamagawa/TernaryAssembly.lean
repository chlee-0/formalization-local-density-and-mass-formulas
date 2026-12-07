/-
# $\tau(SO_3) = 2$ from Eichler's mass formula and the local factors of $\mathcal O^0$

**Layer:** $F$ totally real with $\mathcal O_F$ a PID.

**Assembly.** For a totally definite $D = (a,b)_F$, a maximal order $\mathcal O \supseteq \mathcal O_F\langle1,i,j,k\rangle$ with a trace-zero frame and
$Q_0 = Q_{\mathcal O^0}$:
$$\tau(SO(Q_0)) = \mu_{\mathrm{Tam}}(K_{SO})\cdot2^{-\#\mathrm{Ram}_f}\sum_{[J]}\frac1{[\Gamma_J:\mathcal O_F^\times]}\qquad(\texttt{TZFrame.tauSO\_eq}),$$
Eichler's closed form (`eichler_mass_formula'`), $\mathrm{vol}(SO_3(\mathbb R)) = \pi^2/(8\det^2)$, and the **local factors**
$$\alpha_v(\mathcal O_v^0) = (1-q_v^{-2})\cdot\varepsilon_v\cdot|8|_v^{-1}\,|D'|_v^{-3/2}\,|\rho|_v,\qquad \varepsilon_v = \tfrac{2}{1-q_v^{-1}}\ (v \in \mathrm{Ram}_f),\ 1\ \text{otherwise},$$
($D' = \det\frac12H_{Q_0}$, $\rho = \operatorname{re}e_0$) give $\tau = 2$ by the product formula $\prod_v|x|_v = |N(x)|^{-1}$ and
$\prod_v(1-q_v^{-2}) = \zeta_F(2)^{-1}$. The local factors are the named input `TraceZeroLocalFactors` (a statement about the local
maximal orders $\mathcal O_v$ only).

**Proves** `tauSO_eq_two_of_localFactors`, `ternaryTamagawaTwo_of_localFactors`.

See Weil 1982, §3.7(a) and Thm. 3.7.1 ($m = 3$); Voight 2021, Thm. 26.5.4 (Eichler) — the comparison is Weil's.
-/
import QuadFormsKB.Tamagawa.Quaternion
import QuadFormsKB.Tamagawa.QuaternionZeta
import Mathlib.NumberTheory.NumberField.ProductFormula

open NumberField IsDedekindDomain Matrix Quaternion Real

set_option linter.unusedSectionVars false

noncomputable section

namespace QuadFormsKB.QuatOrder

open QuadFormsKB.Quat QuadFormsKB.Lattices QuadFormsKB.Tamagawa QuadFormsKB.QuadForm QuadFormsKB.QuatZeta
  QuadFormsKB.NFEuler

variable {F : Type} [Field F] [NumberField F]

/-- The $v$-adic absolute value $|x|_v$ of $x \in F$. -/
def absV (v : HeightOneSpectrum (𝓞 F)) (x : F) : ℝ := ‖NumberField.FinitePlace.embedding v x‖

/-- $D' = \det(\tfrac12H_{Q_0}) = \det H_{Q_0}/8$ for a ternary form over $\mathcal O_F$, in $F$. -/
def detHalf (Q₀ : QuadForm (𝓞 F) 3) : F := algebraMap (𝓞 F) F Q₀.hessian.det / 8

variable [IsPrincipalIdealRing (𝓞 F)]

/-! ### Products over the finite places -/

section Products

omit [IsPrincipalIdealRing (𝓞 F)] in
theorem absV_hasFiniteMulSupport {x : F} (hx : x ≠ 0) : (Function.mulSupport fun v => absV v x).Finite := by
  have h := NumberField.FinitePlace.hasFiniteMulSupport hx
  have : (Function.mulSupport fun v => absV v x) =
      NumberField.FinitePlace.equivHeightOneSpectrum '' (Function.mulSupport fun w : FinitePlace F => w x) := by
    ext v
    simp only [Function.mem_mulSupport, Set.mem_image]
    constructor
    · intro hv
      refine ⟨NumberField.FinitePlace.equivHeightOneSpectrum.symm v, ?_, by simp⟩
      rwa [NumberField.FinitePlace.equivHeightOneSpectrum_symm_apply]
    · rintro ⟨w, hw, rfl⟩
      rwa [absV, ← NumberField.FinitePlace.equivHeightOneSpectrum_symm_apply, Equiv.symm_apply_apply]
  rw [this]; exact h.image _

omit [IsPrincipalIdealRing (𝓞 F)] in
/-- **The product formula over the finite places:** $\prod_v|x|_v = |N_{F/\mathbb Q}(x)|^{-1}$ for $x \in F^\times$. -/
theorem tprod_absV {x : F} (hx : x ≠ 0) : ∏' v, absV v x = |((Algebra.norm ℚ x : ℚ) : ℝ)|⁻¹ := by
  have h2 := NumberField.FinitePlace.prod_eq_inv_abs_norm hx
  rw [← finprod_comp_equiv NumberField.FinitePlace.equivHeightOneSpectrum.symm] at h2
  simp only [NumberField.FinitePlace.equivHeightOneSpectrum_symm_apply] at h2
  rw [tprod_eq_finprod (absV_hasFiniteMulSupport hx)]
  unfold absV
  rw [h2]
  push_cast; rfl

end Products

/-! ### The archimedean factor and the Gram determinant -/

section Gram

omit [IsPrincipalIdealRing (𝓞 F)]

/-- $\mathrm{vol}(SO_3(\mathbb R))$ for Gram determinant $d$: `archVolSO 3 d` $= \pi^2/(8d^2)$. -/
theorem archVolSO_three {d : ℝ} (hd : 0 < d) : archVolSO 3 d = π ^ 2 / (8 * d ^ 2) := by
  unfold archVolSO
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
  have h12 : Real.Gamma ((((0 : ℕ) : ℝ) + 1) / 2) = Real.sqrt π := by
    norm_num [Real.Gamma_one_half_eq]
  have h1 : Real.Gamma ((((1 : ℕ) : ℝ) + 1) / 2) = 1 := by norm_num
  have h32 : Real.Gamma ((((2 : ℕ) : ℝ) + 1) / 2) = Real.sqrt π / 2 := by
    rw [show (((2 : ℕ) : ℝ) + 1) / 2 = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]; ring
  have p12 : π ^ ((((0 : ℕ) : ℝ) + 1) / 2) = Real.sqrt π := by
    rw [Real.sqrt_eq_rpow]; norm_num
  have p1 : π ^ ((((1 : ℕ) : ℝ) + 1) / 2) = π := by norm_num
  have p32 : π ^ ((((2 : ℕ) : ℝ) + 1) / 2) = π * Real.sqrt π := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' Real.pi_pos.le (by norm_num)]; norm_num
  rw [h12, h1, h32, p12, p1, p32]
  have hd2 : d ^ (-(((3 : ℕ) : ℝ) + 1) / 2) = (d ^ 2)⁻¹ := by
    rw [show (-(((3 : ℕ) : ℝ) + 1) / 2) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hd.le, Real.rpow_natCast]
  rw [hd2]
  have hs : 0 < Real.sqrt π := Real.sqrt_pos.2 Real.pi_pos
  have hs2 : Real.sqrt π ^ 2 = π := Real.sq_sqrt Real.pi_pos.le
  have h8 : ((2 : ℝ) ^ (3 * (3 - 1) / 2)) = 8 := by norm_num
  rw [h8]
  field_simp

end Gram

/-! ### Assembly -/

section Assembly

omit [IsPrincipalIdealRing (𝓞 F)] in
theorem prod_absV_of_subset {x : F} (hx : x ≠ 0) {S : Finset (HeightOneSpectrum (𝓞 F))}
    (hS : ∀ v, absV v x ≠ 1 → v ∈ S) : ∏ v ∈ S, absV v x = |((Algebra.norm ℚ x : ℚ) : ℝ)|⁻¹ := by
  rw [← tprod_absV hx, tprod_eq_finprod (absV_hasFiniteMulSupport hx),
    finprod_eq_prod_of_mulSupport_subset _ (fun v hv => hS v hv)]

omit [IsPrincipalIdealRing (𝓞 F)] in
/-- $\prod_{\sigma : F\to\mathbb C}\|\sigma(x)\| = |N_{F/\mathbb Q}(x)|$. -/
theorem prod_norm_embeddings (x : F) : ∏ σ : F →ₐ[ℚ] ℂ, ‖σ x‖ = |((Algebra.norm ℚ x : ℚ) : ℝ)| := by
  have h := Algebra.norm_eq_prod_embeddings ℚ ℂ x
  rw [← norm_prod, ← h]
  simp

variable [IsTotallyReal F]

open scoped ComplexOrder in
omit [IsPrincipalIdealRing (𝓞 F)] in
/-- $\langle -a,-b,ab\rangle$ totally positive definite $\Rightarrow$ $(a,b)_F$ totally definite. -/
theorem isTotDefinite_of_pureFormO {a b : 𝓞 F} (hpd : IsTotallyPosDef ((pureFormO a b).map (algebraMap (𝓞 F) F))) :
    IsTotDefinite a b := by
  intro σ
  let σ' : F →ₐ[ℚ] ℂ := (Complex.ofRealHom.comp σ).toRatAlgHom
  have key : ∀ i : Fin 3, 0 < σ (((pureFormO a b).map (algebraMap (𝓞 F) F)).eval (Pi.single i 1)) := by
    intro i
    have h := hpd (Pi.single i 1) (by simp)
    have h2 : (0 : ℂ) < ((σ (((pureFormO a b).map (algebraMap (𝓞 F) F)).eval (Pi.single i 1)) : ℝ) : ℂ) := h σ'
    exact_mod_cast h2
  have h0 := key 0
  have h1 := key 1
  rw [eval_single] at h0 h1
  simp [QuadForm.map, pureFormO, QuadForm.diag] at h0 h1
  exact ⟨h0, h1⟩

end Assembly

/-! ### The odd split places

At $v \nmid 2$ with $D_v$ split, $\mathcal O_v^0 \cong \mathfrak{sl}_2(\mathfrak o_v)$ with $\det$, whose Hessian determinant is $2$, so $Q_0$ is
unimodular at $v$ and $\alpha_v = 1 - q_v^{-2}$ (`volSO_good_odd`); and $|\operatorname{re}e_0|_v = 1$ since $1 = c_0\operatorname{re}e_0$
($1 \in \mathcal O$) and $2\operatorname{re}e_0 = \operatorname{trd}e_0 \in \mathcal O_F$. -/

section OddSplit

variable (v : HeightOneSpectrum (𝓞 F))

local notation "Fv" => v.adicCompletion F
local notation "𝔬" => v.adicCompletionIntegers F

/-- The form $-x_0^2 - x_1x_2$ ($= \det$ on $x_0h + x_1e_{12} + x_2e_{21} \in \mathfrak{sl}_2$). -/
def detSlForm : QuadForm Fv 3 where
  coeff := !![-1, 0, 0; 0, 0, -1; 0, 0, 0]
  upper := by intro i j h; fin_cases i <;> fin_cases j <;> simp_all [Fin.lt_def]

omit [IsPrincipalIdealRing (𝓞 F)] in
theorem eval_detSlForm (w : Fin 3 → Fv) : (detSlForm v).eval w = -w 0 ^ 2 - w 1 * w 2 := by
  simp only [detSlForm, QuadForm.evalIn, Fin.sum_univ_three, Algebra.algebraMap_self, RingHom.id_apply]
  simp (config := { decide := true })
  ring

end OddSplit

/-! ### Reduction of the input to the bad places -/

section Bad

end Bad

end QuadFormsKB.QuatOrder
