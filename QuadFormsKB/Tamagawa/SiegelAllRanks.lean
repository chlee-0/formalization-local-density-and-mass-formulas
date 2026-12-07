/-
# $\tau(SO) = 2$ in every rank $N \ge 3$ and Siegel's formula in every rank $N \ge 4$, odd ranks included

Weil 1982, §4.5, Thm. 4.5.1, p. 109 ($\tau = 2$ by induction on the dimension, bases §3.7, Thm. 3.7.1, p. 65), and §4.5, p. 100
(Siegel's theorem as a formal consequence of $\tau = 2$). $F$ is totally real; $\mathcal O_F$ is a PID wherever the induction is used.

**Per number** (no class-number hypothesis). For $Q_0$ totally positive definite over $\mathcal O_F$ in $N = n + 1 \ge 4$ variables, $m \in \mathcal O_F$
totally positive and an adapted frame $Q_0\circ g = \langle m\rangle\perp Q_0'$ with the local orbital identity of the frame at every prime,
$$2\,\mu_{\mathrm{Tam}}(K_{SO}(Q_0))\sum_{\mathrm{cls}M\subseteq\mathrm{gen}\,\mathcal O_F^N}\frac{r_M(m)}{|O(M)|} = \tau(SO(Q_0'))\cdot S(L, m),\qquad
S(L, m) = |d_F|^{-\frac{N-1}2}\prod_\sigma\beta_\sigma(m)\prod_\mathfrak p\beta_\mathfrak p(L, m)$$
(`two_mul_tamagawaK_mul_repMass_frame`): Siegel's theorem with the stabilizer's Tamagawa number, for **every** lattice $\mathcal O_F^N$ (not
only split ones). This is the $\mathfrak b = 1$ term of the orbital Euler product; unlike the full series it needs no absolute
convergence over the ideals, so it holds from $N = 4$ on. With $\tau(SO(Q_0)) = \tau(SO(Q_0')) = 2$ it is `SiegelFormulaAt Q₀ m`
(`siegelFormulaAt_of_local`); when $Q_0$ does not represent $m$ over $F$ both sides vanish (Hasse–Minkowski gives a prime with
$\beta_\mathfrak p(L, m) = 0$).

**The induction** ($\mathcal O_F$ a PID, $[F:\mathbb Q] \ge 2$), on two named inputs:
* `TernaryTamagawaTwo F` (rank 3);
* `OddRankOrbitalLocalIdentities F`: the `OrbitalLocalIdentities Q₀` for the totally positive definite $Q_0$ of **odd** rank $\ge 5$.
Even ranks $2k \ge 4$ need no local input: Siegel's formula for numbers is a theorem there (Hilbert modular forms of
integral weight $k$) and the step `tamagawaNumberTwo_succ'` gives $\tau_{2k} = 2$ from $\tau_{2k-1} = 2$ for split
lattices; the change of lattice (`LatChange.tauSO_smul_compMat`) extends it to every genus. Odd ranks $2k+1 \ge 5$ use
the step `tamagawaNumberTwo_of_complement`. Headlines: `tamagawaNumberTwo_all_ranks`, `massFormula_all_ranks`,
`siegelFormulaAt_all_ranks`, `siegelFormula_genusAvg_all_ranks`; for odd rank, `siegelFormulaAt_odd` and
`siegelFormula_odd_aENF` (that formula, no half-integral weight).
-/
import QuadFormsKB.Tamagawa.MassFormula
import QuadFormsKB.HilbertModular.GenusTheta

open NumberField Matrix Filter Topology
open scoped Real

noncomputable section

namespace QuadFormsKB.Tamagawa

open Lattices LocalDensity QuadForm IsDedekindDomain QuadFormsKB.HilbertModular

/-! ### Local densities at integral elements -/

section Beta

variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))

end Beta

/-! ### Siegel's theorem for one number, with the stabilizer's $\tau$ -/

section PerNumber

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {n : ℕ}

end PerNumber

/-! ### Numbers not represented over $F$: both sides vanish -/

section NotRep

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {n : ℕ}

end NotRep

/-! ### Siegel's formula for every form, from $\tau = 2$ in ranks $N$ and $N - 1$ -/

section SiegelLocal

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {n : ℕ}

end SiegelLocal

/-! ### Weil's induction: $\tau(SO) = 2$ in every rank $N \ge 3$ -/

section Induction

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]

/-- **Input (rank 4): $\tau(SO_4) = 2$ for every totally positive definite quaternary form over $\mathcal O_F$** (Weil 1982, §3.7,
Thm. 3.7.1 ($m = 4$), p. 65).

Field:
- `tau_eq_two`: the statement above.

*Status.* For $[F:\mathbb Q] \ge 2$ and $\mathcal O_F$ a PID it is equivalent to `TernaryTamagawaTwo F`
(`LatChange.ternaryTamagawaTwo_iff_four_all`) and follows from it (`quaternaryTamagawaTwo_of_ternary`). It is a
separate name only so that the induction can be stated over $\mathbb Q$; there it is equivalent to
`TernaryTamagawaTwo ℚ` too (`RatBridge.ternaryTamagawaTwo_iff_quaternary_rat`, rank-4 Siegel through the bridge). Not
equivalent to any conclusion it is used for (ranks $\ge 5$). -/
@[kb "weil1982" "§3.7, Thm. 3.7.1 (m = 4), p. 65"]
structure QuaternaryTamagawaTwo (F : Type) [Field F] [NumberField F] : Prop where
  tau_eq_two : ∀ Q₀ : QuadForm (𝓞 F) 4, IsTotallyPosDef (formF Q₀) → TamagawaNumberTwo Q₀

variable [IsPrincipalIdealRing (𝓞 F)]

/-! ### Siegel's formula in every rank $N \ge 4$ -/

end Induction

/-! ### Consistency with the Hilbert modular forms formula, and $F = \mathbb Q$ -/

section Consistency

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] [IsPrincipalIdealRing (𝓞 F)]

end Consistency

/-- $\mathcal O_{\mathbb Q}$ is a PID ($\mathcal O_{\mathbb Q} \cong \mathbb Z$, Mathlib's `Rat.ringOfIntegersEquiv`). -/
instance isPrincipalIdealRing_ringOfIntegers_rat : IsPrincipalIdealRing (𝓞 ℚ) :=
  IsPrincipalIdealRing.of_surjective Rat.ringOfIntegersEquiv.symm.toRingHom Rat.ringOfIntegersEquiv.symm.surjective

end QuadFormsKB.Tamagawa
