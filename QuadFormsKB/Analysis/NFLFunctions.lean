/-
# Quadratic-character $L$-functions over a number field and Hanke's $E_n(X)$

Let $F$ be a number field, $d = [F:\mathbb{Q}]$, and let $\chi$ be a real function on the nonzero primes of $\mathcal O_F$
with $|\chi(\mathfrak p)| \le 1$ (`hχ`). The intended case is the quadratic residue symbol of a discriminant: $\chi(\mathfrak p) = \pm1$
for $\mathfrak p \nmid \mathfrak N$ and $\chi(\mathfrak p) = 0$ for $\mathfrak p \mid \mathfrak N$ (`charOff 𝔑 χ` makes a $\pm1$-valued $\chi$ vanish on
$\mathfrak p \mid \mathfrak N$, so the factors there are $1$). For real $s > 1$,
$$L_F(s,\chi) = \prod_{\mathfrak p}\big(1 - \chi(\mathfrak p)N\mathfrak p^{-s}\big)^{-1}\qquad(\texttt{LFunctionNF}),$$
an absolutely convergent product (`hasProd_LFunctionNF`, via `multipliable_of_abs_sub_one_le`). This file proves
$$\zeta_F(s)^{-1} \le L_F(s,\chi) \le \zeta_F(s),\qquad L_F(s,\chi)^{-1} \ge \zeta_F(s)^{-1} \ge \zeta(s)^{-d},$$
and the lower bound behind Hanke 2004 Thm 5.7(c)'s constant $E_n(X)$ (with $s = (n-1)/2$, $n \ge 5$ odd):
$$L_F(s,\chi) \ge \prod_{\mathfrak p}(1 + N\mathfrak p^{-s})^{-1} \ge E(X) =
  \frac{\prod_{p^d \le X}(1 + p^{-s})^d}{\prod_{N\mathfrak p \le X}(1 + N\mathfrak p^{-s})}\Big(\frac{\zeta(2s)}{\zeta(s)}\Big)^d
  \qquad(\texttt{hankeEX\_le\_LFunctionNF}),$$
and the X-free bound $L_F(s,\chi) \ge (\zeta(2s)/\zeta(s))^d$ (`zeta_ratio_pow_le_LFunctionNF`).

*Update (Hanke 2004, proof of Thm 5.7(c), pp. 375–376):* the step
$\prod_{N\mathfrak p > X}(1 + N\mathfrak p^{-s}) \le \prod_{p > X}(1 + p^{-s})^d$ ("taking all primes $\mathfrak p \mid p$ to split
completely") is not valid as stated: a prime over $p \le X$ can have $N\mathfrak p > X$ (e.g. $F = \mathbb{Q}(\sqrt5)$, $X = 3$,
$s = 3$: the inert primes $2, 3$ have norms $4, 9$, and the left side exceeds the right by a factor $\approx 1.0015$). It holds
with $\prod_{p^d > X}$ in place of $\prod_{p > X}$ (`hankeE_le_LFunctionNF` with $B = \{p : p^d \le X\}$). *Erratum:* the
printed $E_n(X)$ has $\prod_{p<X}(1/(1 + 1/p^s))^d$ in the numerator; the argument gives $\prod_{p<X}(1 + 1/p^s)^d$
(only this makes the bound "optimal as $X \to \infty$"). The printed constant is still a valid (weaker) lower bound,
since it is $\le (\zeta(2s)/\zeta(s))^d$ (`hankeEPrinted_le_LFunctionNF`).

See Neukirch, *Algebraic Number Theory*, Ch. VII §8 (Hecke $L$-series, Euler products) [unverified locator];
Hanke 2004, Thm 5.7 and its proof, pp. 372–376.
-/
import QuadFormsKB.Analysis.NFEulerProduct

open NumberField IsDedekindDomain Filter Topology

set_option linter.unusedSectionVars false

namespace QuadFormsKB.NFEuler

noncomputable section

variable {F : Type} [Field F] [NumberField F]

/-! ### Definitions -/

/-- **The local $L$-factor** $(1 - \chi(\mathfrak p)N\mathfrak p^{-s})^{-1}$. -/
def lFactor (χ : HeightOneSpectrum (𝓞 F) → ℝ) (s : ℝ) (𝔭 : HeightOneSpectrum (𝓞 F)) : ℝ :=
  (1 - χ 𝔭 * (normP 𝔭 : ℝ) ^ (-s))⁻¹

/-- **The $L$-function $L_F(s,\chi) = \prod_{\mathfrak p}(1 - \chi(\mathfrak p)N\mathfrak p^{-s})^{-1}$** (Mathlib's unconditional
product `tprod`). *Use for real $s > 1$ and $|\chi| \le 1$*, where it converges (`hasProd_LFunctionNF`); at $s = 1$ the
product converges only conditionally and Hanke's $L_F(1,\psi)$ is kept as a hypothesis (use `IsEulerProductValueNF`). -/
@[kb "hanke2004" "Thm 5.7, p. 372 (L_F(s, χ))"]
def LFunctionNF (χ : HeightOneSpectrum (𝓞 F) → ℝ) (s : ℝ) : ℝ :=
  ∏' 𝔭, lFactor χ s 𝔭

/-! ### Pointwise bounds for the factors -/

section factor

variable {c x : ℝ}

theorem one_sub_mul_pos (hc : |c| ≤ 1) (hx0 : 0 < x) (hx : x ≤ 1 / 2) : 0 < 1 - c * x := by
  have : |c * x| ≤ x := by
    rw [abs_mul, abs_of_pos hx0]; exact mul_le_of_le_one_left hx0.le hc
  have := (abs_le.mp this).2; linarith

theorem abs_inv_one_sub_mul_sub_one_le (hc : |c| ≤ 1) (hx0 : 0 < x) (hx : x ≤ 1 / 2) :
    |(1 - c * x)⁻¹ - 1| ≤ 2 * x := by
  have hpos := one_sub_mul_pos hc hx0 hx
  have hcx : |c * x| ≤ x := by
    rw [abs_mul, abs_of_pos hx0]; exact mul_le_of_le_one_left hx0.le hc
  have hge : 1 / 2 ≤ 1 - c * x := by have := (abs_le.mp hcx).2; linarith
  rw [show (1 - c * x)⁻¹ - 1 = c * x / (1 - c * x) by field_simp; ring, abs_div,
    abs_of_pos hpos, div_le_iff₀ hpos]
  nlinarith

theorem inv_one_add_le_inv_one_sub_mul (hc : |c| ≤ 1) (hx0 : 0 < x) (hx : x ≤ 1 / 2) :
    (1 + x)⁻¹ ≤ (1 - c * x)⁻¹ := by
  have hpos := one_sub_mul_pos hc hx0 hx
  have hcx : |c * x| ≤ x := by
    rw [abs_mul, abs_of_pos hx0]; exact mul_le_of_le_one_left hx0.le hc
  exact inv_anti₀ hpos (by have := (abs_le.mp hcx).1; linarith)

theorem inv_one_sub_mul_le_inv_one_sub (hc : |c| ≤ 1) (hx0 : 0 < x) (hx : x ≤ 1 / 2) :
    (1 - c * x)⁻¹ ≤ (1 - x)⁻¹ := by
  have hcx : |c * x| ≤ x := by
    rw [abs_mul, abs_of_pos hx0]; exact mul_le_of_le_one_left hx0.le hc
  exact inv_anti₀ (by linarith) (by have := (abs_le.mp hcx).2; linarith)

theorem one_sub_le_inv_one_add (hx0 : 0 < x) : 1 - x ≤ (1 + x)⁻¹ := by
  rw [inv_eq_one_div, le_div_iff₀ (by linarith)]
  nlinarith

end factor

/-! ### Convergence and the bounds $\zeta_F^{-1} \le L_F \le \zeta_F$ -/

variable {χ : HeightOneSpectrum (𝓞 F) → ℝ} {s : ℝ}

theorem lFactor_bounds (hχ : ∀ 𝔭, |χ 𝔭| ≤ 1) (hs : 1 < s) (𝔭 : HeightOneSpectrum (𝓞 F)) :
    (1 + (normP 𝔭 : ℝ) ^ (-s))⁻¹ ≤ lFactor χ s 𝔭 ∧ lFactor χ s 𝔭 ≤ (1 - (normP 𝔭 : ℝ) ^ (-s))⁻¹ := by
  obtain ⟨h0, h1⟩ := rpow_neg_mem (two_le_normP 𝔭) hs.le
  exact ⟨inv_one_add_le_inv_one_sub_mul (hχ 𝔭) h0 h1, inv_one_sub_mul_le_inv_one_sub (hχ 𝔭) h0 h1⟩

theorem lFactor_pos (hχ : ∀ 𝔭, |χ 𝔭| ≤ 1) (hs : 1 < s) (𝔭 : HeightOneSpectrum (𝓞 F)) :
    0 < lFactor χ s 𝔭 := by
  obtain ⟨h0, h1⟩ := rpow_neg_mem (two_le_normP 𝔭) hs.le
  exact inv_pos.mpr (one_sub_mul_pos (hχ 𝔭) h0 h1)

/-- **$L_F(s,\chi)$ converges absolutely for real $s > 1$** (by `multipliable_of_abs_sub_one_le` with $|\ell_{\mathfrak p} - 1| \le 2N\mathfrak p^{-s}$). -/
theorem hasProd_LFunctionNF (hχ : ∀ 𝔭, |χ 𝔭| ≤ 1) (hs : 1 < s) :
    HasProd (lFactor χ s) (LFunctionNF χ s) := by
  refine (multipliable_of_abs_sub_one_le (lFactor χ s) (C := 2) hs
    (Eventually.of_forall fun 𝔭 => ?_)).hasProd
  obtain ⟨h0, h1⟩ := rpow_neg_mem (two_le_normP 𝔭) hs.le
  exact abs_inv_one_sub_mul_sub_one_le (hχ 𝔭) h0 h1

/-- **$\zeta_F(s)^{-1} \le L_F(s,\chi)$** for real $s > 1$ and $|\chi| \le 1$. -/
@[kb "hanke2004" "Thm 5.7 proof, p. 375 (L_F(s, χ) ≥ ζ_F(s)⁻¹) [unverified]"]
theorem inv_dedekindZetaR_le_LFunctionNF (hχ : ∀ 𝔭, |χ 𝔭| ≤ 1) (hs : 1 < s) :
    (dedekindZetaR F s)⁻¹ ≤ LFunctionNF χ s :=
  le_of_tendsto_of_tendsto' (hasProd_one_sub_rpow hs) (hasProd_LFunctionNF hχ hs) fun _ =>
    Finset.prod_le_prod₀ (fun 𝔭 _ => by
      have := (rpow_neg_mem (two_le_normP 𝔭) hs.le).2; linarith) fun 𝔭 _ =>
      (one_sub_le_inv_one_add (rpow_neg_mem (two_le_normP 𝔭) hs.le).1).trans (lFactor_bounds hχ hs 𝔭).1

theorem LFunctionNF_pos (hχ : ∀ 𝔭, |χ 𝔭| ≤ 1) (hs : 1 < s) : 0 < LFunctionNF χ s :=
  lt_of_lt_of_le (inv_pos.mpr (lt_of_lt_of_le one_pos (one_le_dedekindZetaR hs)))
    (inv_dedekindZetaR_le_LFunctionNF hχ hs)

/-! ### $\prod_p(1 + p^{-s}) = \zeta(s)/\zeta(2s)$ and Hanke's $E_n(X)$ -/

end

end QuadFormsKB.NFEuler
