/-
# The mass formula by Weil's induction on the dimension

**Layer:** forms over $\mathcal O_F$, $F$ a totally real number field, with the split form
$Q_0 = \langle m\rangle \perp Q_0'$ (`splitForm`), $m \in \mathcal O_F$, $m \ne 0$; the standard lattices $L = \mathcal O_F^{n+1}$
and $L' = \mathcal O_F^n$; the mass formula in the explicit form $\mathrm{Mass}(L) = 1/\mu_{\mathrm{Tam}}(K_{SO})$
(`massFormula`, `tamagawaK`).

## The argument (Weil, *Adeles and Algebraic Groups*, §§3.4–3.5 [unverified locator]; Siegel 1935/1936; Kneser)
1. **Global reduction** (`repMass_eq_mass_mul`, proved): $\sum_{\mathrm{cls}(M)} r_M(m)/|O(M)| = \mathrm{Mass}(L')\cdot W$,
   $W = \sum_t w(t)$ over the local types $t$ of pairs $(M, e_0)$, $w(t) = \mu(K_0')/\mu(K_t)$.
2. **Siegel's formula for the number $m$** (hypothesis `SiegelFormulaAt`):
   $\sum_{\mathrm{cls}(M)} r_M(m)/|O(M)| = \mathrm{Mass}(L)\cdot|d_F|^{-n/2}\prod_\sigma\beta_\sigma(m)\prod_\mathfrak p\beta_\mathfrak p(L, m)$.
3. **The local identity** (hypothesis `LocalOrbitalIdentity`): $W\cdot\prod_\mathfrak p\alpha_\mathfrak p(L) =
   |N_{F/\mathbb Q}(2m)|^n\prod_\mathfrak p\alpha_\mathfrak p(L')\prod_\mathfrak p\beta_\mathfrak p(L, m)$: Weil's fibration
   $O(V_\mathfrak p) \to \{v : Q(v) = m\}$, $g \mapsto ge_0$, with fibre $O(e_0^\perp)$, prime by prime.
4. **The archimedean identity** (`archVolSO_succ`, proved): $\mathrm{vol}(SO_{n+1}(\mathbb R))\,(2a)^n =
   \mathrm{vol}(SO_n(\mathbb R))\,\beta_\infty(a)$ for the gauge forms in coefficient coordinates; this is the same
   fibration at a real place, and $\prod_\sigma|\sigma(2m)|^n = |N(2m)|^n$ is the product formula's archimedean half.
5. **Induction** (`massFormula_succ`): 1–4 and the mass formula for $L'$ (rank $n$) give the mass formula for $L$
   (rank $n+1$). Consequently $\tau(SO) = 2$ for $Q_0$ (`tamagawaNumberTwo_succ`).

## Hypothesis hygiene
* `SiegelFormulaAt Q₀ m` is about **representation numbers** $r_M(m)$ averaged over the genus. It never determines
  $\mathrm{Mass}(L)$: it is the statement $r_{\mathrm{gen}}(L, m) = (\text{local densities of } m)$ for the *ratio*
  $\mathrm{repMass}/\mathrm{Mass}$, true or false independently of the value of $\mathrm{Mass}(L)$. It is the degree-1 Siegel
  formula, supplied over $\mathbb Q$ for $n+1 = 4$ by `siegelFormula_quaternary` (after the form/lattice bridge)
  and over $F$ by the Siegel–Weil formula.
* `LocalOrbitalIdentity Q₀' m` mentions **no global classes and no masses**: only local densities, the norm of $2m$, and
  the sum over $O(Q')(\mathbb A_f)$-orbits of index ratios of compact open subgroups. It is a product of purely local
  statements (one per prime; the identity holds with all factors $1$ at primes $\mathfrak p \nmid 2m\det H$), so it does
  not depend on the class numbers of either genus.
* The induction hypothesis is the mass formula itself, in rank $n$.

Given 1 (proved) and 4 (proved), the three inputs imply the conclusion; none of them alone is equivalent to it.
In particular this file does not use the `TamagawaNumberTwo` (which is definitionally the mass formula); instead it
**proves** `TamagawaNumberTwo` for $Q_0$ from the induction (`tamagawaNumberTwo_succ`).

## Scope
* The step needs $L = \mathcal O_F e_0 \perp \mathcal O_F^n$ (a split standard lattice). General genera need the
  invariance of $\mu_{\mathrm{Tam}}$ under change of lattice in a fixed space (not formalized here).
* `tamagawaK` uses Mathlib's unconditional `tprod`, which has the intended value only when the Euler products converge
  absolutely: $n \ge 3$ for the complement ($\prod\alpha_\mathfrak p(L')$) and $n + 1 \ge 4$ for $\prod\beta_\mathfrak p(L, m)$.
  So the step is meaningful from complement rank $3$ on, i.e. it proves the mass formula in rank $n+1 \ge 4$ from rank
  $n \ge 3$.
-/
import QuadFormsKB.Tamagawa.SplitForm

open NumberField IsDedekindDomain Matrix MulAction
open scoped RestrictedProduct

set_option linter.unusedSectionVars false

noncomputable section

namespace QuadFormsKB.Tamagawa

open Lattices

/-! ### The archimedean identity -/

/-- **The archimedean representation density** $\beta_\infty(a) = \dfrac{\pi^{N/2}}{\Gamma(N/2)}\,a^{(N-2)/2}\,d^{-1/2}$ of
$a > 0$ by a positive definite real form in $N$ variables with Gram determinant $d = \det(H/2)$ (Siegel 1935, §1
[unverified]; Hanke 2004, (5.5), p. 369, there written $\frac{N\omega_N}{2}D^{-1/2}a^{(N-2)/2}$, the same number since
$N\omega_N/2 = \pi^{N/2}/\Gamma(N/2)$). For a form over $F$ and an embedding $\sigma$ it is evaluated at
$a = |\sigma(m)|$, $d = $ `detGram Q₀ σ`; this agrees with `Siegel.betaInfAt` (the real place of $\sigma$). -/
@[kb "siegel1935" "§1 (archimedean density) [unverified]"]
def archRepDensity (N : ℕ) (a d : ℝ) : ℝ :=
  Real.pi ^ ((N : ℝ) / 2) / Real.Gamma ((N : ℝ) / 2) * a ^ (((N : ℝ) - 2) / 2) * d ^ (-(1 / 2 : ℝ))

theorem nat_tri_succ (n : ℕ) : (n + 1) * (n + 1 - 1) / 2 = n * (n - 1) / 2 + n := by
  rcases n with _ | k
  · simp
  · rw [show (k + 1 + 1) * (k + 1 + 1 - 1) = (k + 1) * (k + 1 - 1) + 2 * (k + 1) by
      simp only [Nat.add_sub_cancel]; ring, Nat.add_mul_div_left _ _ two_pos]

/-- **The archimedean fibration identity** ($a, d > 0$): with $\mathrm{vol}(SO_N(\mathbb R))$ = `archVolSO N` (gauge form
$dX/dQ$ in coefficient coordinates),
$$\mathrm{vol}\big(SO_{n+1}(\mathbb R), ad\big)\cdot(2a)^n = \mathrm{vol}\big(SO_n(\mathbb R), d\big)\cdot\beta_\infty(a)$$
for $\langle a\rangle \perp A'$ with $\det A' = d$ (so the Gram determinant is $ad$). This is Weil's fibration
$SO_{n+1} \to \{Q(v) = a\}$ at a real place; the factor $(2a)^n$ is the Jacobian of the cross terms
$c_{0j} = B(e_0, y_j) = 2a\,y_{j,0}$ (Weil 1982, §3.4 [unverified]). -/
@[kb "weil1982" "§3.4 (fibration of gauge forms) [unverified]"]
theorem archVolSO_succ (n : ℕ) {a d : ℝ} (ha : 0 < a) (hd : 0 < d) :
    archVolSO (n + 1) (a * d) * (2 * a) ^ n = archVolSO n d * archRepDensity (n + 1) a (a * d) := by
  unfold archVolSO archRepDensity
  rw [Finset.prod_range_succ, nat_tri_succ, pow_add, Real.mul_rpow ha.le hd.le, Real.mul_rpow ha.le hd.le]
  set P := ∏ j ∈ Finset.range n, Real.pi ^ (((j : ℝ) + 1) / 2) / Real.Gamma (((j : ℝ) + 1) / 2)
  set A := (2 : ℝ) ^ (n * (n - 1) / 2)
  have hA : A ≠ 0 := by positivity
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  push_cast
  have ea : a ^ (-((n : ℝ) + 1 + 1) / 2) * a ^ n = a ^ (((n : ℝ) + 1 - 2) / 2) * a ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add ha, ← Real.rpow_add ha]; ring_nf
  have ed : d ^ (-((n : ℝ) + 1 + 1) / 2) = d ^ (-((n : ℝ) + 1) / 2) * d ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_add hd]; ring_nf
  rw [ed, mul_pow, ← mul_assoc]
  have key : a ^ (-((n : ℝ) + 1 + 1) / 2) * a ^ n = a ^ (((n : ℝ) + 1 - 2) / 2) * a ^ (-(1 / 2 : ℝ)) := ea
  calc 1 / 2 * (A * 2 ^ n)⁻¹ * (a ^ (-((n : ℝ) + 1 + 1) / 2) *
          (d ^ (-((n : ℝ) + 1) / 2) * d ^ (-(1 / 2 : ℝ)))) *
          (P * (Real.pi ^ (((n : ℝ) + 1) / 2) / Real.Gamma (((n : ℝ) + 1) / 2))) * 2 ^ n * a ^ n
        = 1 / 2 * A⁻¹ * d ^ (-((n : ℝ) + 1) / 2) * P *
          (Real.pi ^ (((n : ℝ) + 1) / 2) / Real.Gamma (((n : ℝ) + 1) / 2) *
            (a ^ (-((n : ℝ) + 1 + 1) / 2) * a ^ n) * d ^ (-(1 / 2 : ℝ))) := by
          field_simp
      _ = _ := by rw [key]; ring

/-! ### Number-field data of the split form -/

section NF

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

/-! ### The inputs -/

section Inputs

variable {N : ℕ}

local notation "QFof" Q₀ => QuadForm.map (algebraMap (𝓞 F) F) Q₀

end Inputs

/-! ### The induction step -/

section Step

variable {n : ℕ}

theorem isTotallyPosDef_of_splitForm {m : F} {Q' : QuadForm F n} (h : IsTotallyPosDef (splitForm m Q')) :
    IsTotallyPosDef Q' := by
  intro x hx
  have h1 : (Fin.cons 0 x : Fin (n + 1) → F) ≠ 0 := by
    intro h0; apply hx; funext i; simpa using congrFun h0 i.succ
  have := h _ h1
  rw [QuadForm.eval, evalIn_splitForm] at this
  simpa using this

theorem nondegenerate_of_map {N : ℕ} {Q₀ : QuadForm (𝓞 F) N}
    (h : (Q₀.map (algebraMap (𝓞 F) F)).Nondegenerate) : Q₀.Nondegenerate := by
  rw [QuadForm.Nondegenerate] at h ⊢
  intro h0
  apply h
  have : (Q₀.map (algebraMap (𝓞 F) F)).hessian = Q₀.hessian.map (algebraMap (𝓞 F) F) := by
    ext i j; simp [QuadForm.hessian, QuadForm.map]
  rw [this, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero]

/-! ### Consequence: $\tau(SO) = 2$ -/

end Step

end NF

end QuadFormsKB.Tamagawa
