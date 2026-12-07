/-
# The main term over a totally real field $F$: $a_E$, Theorem 5.4, (5.13), Theorem 5.7(a)

**Layer:** number field. $F$ is a number field (totally real where the archimedean side needs it), $Q$ =
`QuadForm (𝓞 F) n`, $\mathfrak p$ = `v : HeightOneSpectrum (𝓞 F)`, $N\mathfrak p$ = `Ideal.absNorm v.asIdeal`, and
$\beta_\mathfrak p$ = `LocalDensity.NF.localDensity v Q` (defined over $\mathcal O_F$, equal to the density at the
completion $\mathfrak o_\mathfrak p$). This is the number-field form of `Siegel/LocalProduct.lean` and
`Siegel/MainTerm.lean` (the paper's §5 is stated over $F$; the $\mathbb{Q}$ files are its $F = \mathbb{Q}$ case).

The archimedean density is a product over the real places $w$ of $F$ (`RealPlace F`), each a (5.5)-type factor
$\beta_w(m) = \frac{n\omega_n}{2}D_w^{-1/2}\sigma_w(m)^{(n-2)/2}$ with the local determinant $D_w = \det(\sigma_w(H)/2)$
(`betaInfAt`, `betaInfNF`; $N_{F_w/\mathbb{R}}$ is the identity at a real place). The local side of Siegel's formula is
$a_E(m) = \beta_\infty(m)\prod_\mathfrak p\beta_\mathfrak p(m)$ (`aEWithNF` with an explicit Euler-product value; `aENF` with
`tprod`, for $n \ge 4$). For $m = T'x^2$ ($x \in \mathcal O_F \setminus 0$, $\nu_\mathfrak p = \mathrm{ord}_\mathfrak p(x)$, `ordNF`):
* $\beta_\mathfrak p(T'x^2) = \beta_\mathfrak p(\varpi^{2\nu_\mathfrak p}T')$ at every $\mathfrak p$ (`localDensityNF_mul_sq`);
* $\beta_\infty(T'x^2) = \beta_\infty(T')\,N(x)^{n-2}$ for $F$ totally real and $T'$ totally nonnegative
  (`betaInfNF_mul_sq_norm`), with $N(x) = N((x)) = \prod_\mathfrak p N\mathfrak p^{\nu_\mathfrak p}$ (`absNorm_span_eq_prod`);
* hence the **ratio identity** $a_E(T'x^2) = a_E(T')\prod_{\mathfrak p \mid x}F_\mathfrak p$, $F_\mathfrak p =
  N\mathfrak p^{(n-2)\nu_\mathfrak p}\beta_\mathfrak p(\varpi^{2\nu_\mathfrak p}T')/\beta_\mathfrak p(T')$ (`aEWithNF_mul_sq`, `aENF_mul_sq`), and
  **Theorem 5.4** over $F$ (`thm_5_4_NF`, `thm_5_4_aENF`, uniform form `aEWithNF_mul_sq_eq_localConst`).

(5.13) (`eq_5_13_NF`, `eq_5_13_aENF`) and the first part of Theorem 5.7(a) (`thm_5_7_a_NF`).

**The good-prime hypothesis.** Absolute convergence for $n \ge 4$ and the values $C'_\mathfrak p = 1$ at good $\mathfrak p$ need
the local shape of $Q$ at $\mathfrak p \nmid 2\det H$: the counts of a unit diagonal form (`GoodPrimeShape`, the
number-field form of `exists_diag_unimodular_same_counts_det`). This is
taken here as an explicit hypothesis `hshape : ∀ v, IsGoodPrimeNF Q v → GoodPrimeShape Q v`
(see `goodPrimeShape_of_isGoodPrimeNF` in `NFGoodPrime.lean`).
Dyadic $\mathfrak p$ are bad (as $p = 2$ over $\mathbb{Q}$).

**Consistency over $\mathbb{Q}$.** `betaInfNF_rat`, `aEWithNF_rat` (with `LocalDensity.NF.localDensity_rat`): for an
integral form viewed over $\mathcal O_\mathbb{Q}$ the archimedean density and the local factors are the rational ones.

**$n = 3$.** Statements valid for $n = 3$ use `aEWithNF Q m P` with natural-order Euler-product values
(`NFEuler.IsEulerProductValueNF`, ordered by $N\mathfrak p$); `tprod` is used only for $n \ge 4$.
-/
import QuadFormsKB.Defs.QuadForm
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.Ideal.Norm.AbsNorm

open NumberField IsDedekindDomain Filter Topology WithZero

set_option linter.unusedSectionVars false

noncomputable section

namespace QuadFormsKB.Siegel

open Matrix Classical

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

local notation "N𝔭" v => (Ideal.absNorm (HeightOneSpectrum.asIdeal v) : ℝ)

/-! ### Real places and the archimedean density -/

/-- **The real places of $F$** (real infinite places, Mathlib's `InfinitePlace.IsReal`). -/
abbrev RealPlace (F : Type) [Field F] [NumberField F] := {w : InfinitePlace F // w.IsReal}

/-- **The real embedding $\sigma_w : F \to \mathbb{R}$** of a real place $w$. -/
def realEmb (w : RealPlace F) : F →+* ℝ := InfinitePlace.embedding_of_isReal w.2

/-- $|\sigma_w(x)| = w(x)$. -/
theorem abs_realEmb (w : RealPlace F) (x : F) : |realEmb w x| = w.1 x := by
  rw [← Real.norm_eq_abs]; exact InfinitePlace.norm_embedding_of_isReal w.2 x

/-- **The real form $\sigma_w(Q)$** at a real place $w$ (coefficients mapped by $\mathcal O_F \to F \to \mathbb{R}$). -/
def realForm (Q : QuadForm (𝓞 F) n) (w : RealPlace F) : QuadForm ℝ n :=
  Q.map ((realEmb w).comp (algebraMap (𝓞 F) F))

/-! ### $\mathrm{ord}_\mathfrak p$ and the local square class -/

/-- Only finitely many primes contain a nonzero $x$. -/
theorem finite_mem_asIdeal {x : 𝓞 F} (hx : x ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) | x ∈ v.asIdeal}.Finite :=
  (Ideal.finite_factors (I := Ideal.span {x}) (by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact hx)).subset
    fun v hv => Ideal.dvd_span_singleton.2 hv

/-! ### Local densities over $\mathcal O_F$: positivity and square classes -/

section Local

variable (v : HeightOneSpectrum (𝓞 F))

local notation "𝔬" => v.adicCompletionIntegers F

end Local

/-! ### The Euler product over the primes of $F$ -/

/-! ### The ratio identity and Theorem 5.4 over $F$ -/

/-! ### Lower bounds: (5.13) and Theorem 5.7(a) over $F$ -/

/-- **Totally positive definite** (Hanke 2004, §5): $\sigma_w(Q)$ is positive definite at every real place $w$. -/
@[kb "hanke2004" "§5, p. 368 (totally positive definite)"]
def IsTotallyPosDef (Q : QuadForm (𝓞 F) n) : Prop :=
  ∀ w : RealPlace F, ∀ y : Fin n → ℝ, y ≠ 0 → 0 < (realForm Q w).evalIn ℝ y

/-! ### Good primes and the good-prime hypothesis -/

section Good

variable (v : HeightOneSpectrum (𝓞 F))

end Good

/-! ### The $n \ge 4$ forms (`aENF`) -/

/-! ### Theorem 5.7(a), first part, over $F$ -/

/-! ### Consistency with the rational theory ($F = \mathbb{Q}$) -/

section Rat

/-- $\mathbb{Q}$ has exactly one real place. -/
instance : Unique (RealPlace ℚ) where
  default := ⟨Rat.infinitePlace, Rat.isReal_infinitePlace⟩
  uniq _ := Subtype.ext (Subsingleton.elim _ _)

theorem hessian_map_NF {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (Q : QuadForm R n) :
    (Q.map f).hessian = Q.hessian.map f := by
  simp only [QuadForm.hessian, QuadForm.map]
  rw [Matrix.map_add _ (map_add f), Matrix.transpose_map]

end Rat

end QuadFormsKB.Siegel

end
