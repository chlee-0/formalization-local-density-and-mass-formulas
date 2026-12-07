import QuadFormsKB.Defs.QuadForm
import QuadFormsKB.HilbertModular.Congruence
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Theta series over a totally real field V: the $\Gamma_0(\mathfrak N)$ law with a Gauss-sum multiplier

Let $Q$ be a form over $\mathcal{O}_F$ in $n$ variables, $H$ its Hessian (`QuadForm.hessian`, $Q(x) = \frac12x^{\mathsf T}Hx$),
$A = \frac12H$ the Gram matrix (`gramF`), totally positive definite (`IsTotPosGram`), and
$Q^\#(y) = \frac14y^{\mathsf T}A^{-1}y = \frac12y^{\mathsf T}H^{-1}y$ the dual form on $(\mathfrak d^{-1})^n$.

* **Level** (`IsThetaLevelF Q 𝔑`): $\nu\,Q^\#(y) \in \mathfrak d^{-1}$ for all $\nu \in \mathfrak N$ and $y \in (\mathfrak d^{-1})^n$, i.e.
  $\mathfrak N\,Q^\#(L^\#) \subseteq \mathfrak d^{-1}$ for $L = \mathcal{O}_F^n$. For $F = \mathbb{Q}$ this is `QuadFormsKB.IsThetaLevel`
  ($N\,Q^*$ integral). Over $F$ it is the condition that makes the dual lattice, with the form $\mathfrak N Q^\#$, integral for
  the trace form; e.g. for $Q = x_0^2 + \dots + x_3^2$ the level is $4\mathfrak d$.
* **Gauss sums** (`gaussSumF Q a c μ`): for $a, c \in \mathcal{O}_F$ and $\mu \in (\mathfrak d^{-1})^n$,
  $$G(a, \mu, c) = \sum_{r\in(\mathcal{O}_F/c)^n}e\Big(\operatorname{Tr}\frac{aQ(r) + \mu\cdot r}{c}\Big).$$
* `exists_eq_hessF_of_gaussSumF_ne_zero`: for $c \in \mathfrak N$, $G(a, \mu, c) \ne 0 \Rightarrow \mu \in H\mathcal{O}_F^n$;
  `gaussSumF_hessF`: $G(a, Hu, c) = e(-\operatorname{Tr}\frac{dQ(u)}{c})\,G(a, 0, c)$ if $ad - bc = 1$ (completing the square).
* **`thetaQ_slash_gamma0`**: for $n = 2k$, $\gamma = \begin{pmatrix}a&b\\c&d\end{pmatrix} \in \Gamma_0(\mathfrak N)$, $c \ne 0$:
  $\theta_Q\,|_k\,\gamma = M_Q(a, c)\,\theta_Q$ with
  $$M_Q(a, c) = \frac{1}{\sqrt{N(\det A)}\,d_F^{k}}\prod_v\Big(\frac{-i}{2\varphi_v(c)}\Big)^k\,G(a, 0, c)\qquad(\texttt{thetaMultF}).$$
  `thetaQ_slash_gamma0_c0`: for $c = 0$, $\theta_Q\,|_k\,\gamma = N(d)^{-k}\theta_Q$ ($d$ a unit, $N(d) = \pm1$).

*Proof* (as over $\mathbb{Q}$, `QuadFormsKB.Siegel.thetaGram_gamma0`): $\gamma z = \frac ac - \frac{1}{c^2u}$ with $u = z + \frac dc$; expand at the
cusp (`tsum_latSet_cusp`, representatives `qlift` of $\mathcal{O}_F/c$); only $\mu = Hu'$ survive, and for those the Gauss sum
completes the square. See Iwaniec, *Topics in Classical Automorphic Forms*, §10.4 [unverified] (over $\mathbb{Q}$);
Shimura, *On modular forms of half integral weight*, Ann. of Math. 97 (1973), §2 [unverified] (theta over $F$).
-/

open Matrix NumberField NumberField.InfinitePlace Complex
open scoped nonZeroDivisors

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace QuadFormsKB.HilbertModular

noncomputable section

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {n : ℕ}

/-! ### Integrality helpers -/

/-! ### Vectors over $\mathcal{O}_F$ and the Hessian over $F$ -/

/-- The value $x^{\mathsf T}Ax \in F$. -/
abbrev qv (A : Matrix (Fin n) (Fin n) F) (x : Fin n → F) : F := x ⬝ᵥ A *ᵥ x

lemma realEmb_qv (v : InfinitePlace F) (A : Matrix (Fin n) (Fin n) F) (x : Fin n → F) :
    realEmb F v (qv A x) = (fun i => realEmb F v (x i)) ⬝ᵥ (A.map (realEmb F v)) *ᵥ
      (fun i => realEmb F v (x i)) := by
  rw [qv, RingHom.map_dotProduct]
  congr 1
  funext i
  exact RingHom.map_mulVec _ _ _ i

/-- **The theta term** $e\big(\sum_v\varphi_v(x^{\mathsf T}Ax)z_v\big)$ for $z \in \mathbb{C}^d$. -/
def thetaTerm (A : Matrix (Fin n) (Fin n) F) (x : Fin n → F) (z : InfinitePlace F → ℂ) : ℂ :=
  cexp (2 * Real.pi * Complex.I * ∑ v, (realEmb F v (qv A x) : ℂ) * z v)

/-- **Totally positive definite Gram matrix**: $\varphi_v(A)$ is a (symmetric) positive definite real matrix at every real
place $v$ (Mathlib's `Matrix.PosDef`, which includes symmetry). -/
def IsTotPosGram (A : Matrix (Fin n) (Fin n) F) : Prop := ∀ v, (A.map (realEmb F v)).PosDef

/-- **The Gram matrix over $F$** of a form $Q$ over $\mathcal{O}_F$: $A = \frac12H$, $H = C + C^{\mathsf T}$ the Hessian, so
$Q(x) = x^{\mathsf T}Ax$ (`algebraMap_eval_eq_qv`). -/
def gramF (Q : QuadForm (𝓞 F) n) : Matrix (Fin n) (Fin n) F :=
  (1 / 2 : F) • Q.hessian.map (algebraMap (𝓞 F) F)

/-- The Hessian over $F$: $H = 2A$. -/
def hessF (Q : QuadForm (𝓞 F) n) : Matrix (Fin n) (Fin n) F := Q.hessian.map (algebraMap (𝓞 F) F)

lemma gramF_eq (Q : QuadForm (𝓞 F) n) : gramF Q = (1 / 2 : F) • hessF Q := rfl

lemma hessF_transpose (Q : QuadForm (𝓞 F) n) : (hessF Q)ᵀ = hessF Q := by
  rw [hessF, ← transpose_map, QuadForm.hessian, transpose_add, transpose_transpose, add_comm]

lemma gramF_det_ne_zero {Q : QuadForm (𝓞 F) n} (hQ : IsTotPosGram (gramF Q)) : (gramF Q).det ≠ 0 := by
  obtain ⟨v⟩ := (inferInstance : Nonempty (InfinitePlace F))
  intro h
  have := (hQ v).det_pos
  rw [show ((gramF Q).map (realEmb F v)).det = realEmb F v (gramF Q).det from
    (RingHom.map_det _ _).symm, h, map_zero] at this
  exact lt_irrefl _ this

lemma hessF_det_ne_zero {Q : QuadForm (𝓞 F) n} (hQ : IsTotPosGram (gramF Q)) : (hessF Q).det ≠ 0 := by
  have h := gramF_det_ne_zero hQ
  rw [gramF_eq, det_smul] at h
  exact right_ne_zero_of_mul h

/-! ### The dual form -/

/-- The dual form $Q^\#(y) = \frac14y^{\mathsf T}A^{-1}y$. -/
abbrev qDual (Q : QuadForm (𝓞 F) n) (y : Fin n → F) : F := qv ((1 / 4 : F) • (gramF Q)⁻¹) y

/-! ### The level -/

/-- **The level of a form over $\mathcal{O}_F$** (theta-series level): an ideal $\mathfrak N$ with $\nu\,Q^\#(y) \in \mathfrak d^{-1}$ for all
$\nu \in \mathfrak N$ and $y \in (\mathfrak d^{-1})^n$, $Q^\#(y) = \frac14y^{\mathsf T}A^{-1}y$, $\mathfrak d^{-1}$ = `invDifferent F`. For $F = \mathbb{Q}$
this is `QuadFormsKB.IsThetaLevel` ($N\,Q^*$ integral on $\mathbb{Z}^n$).

Parameters: `Q` (a form over $\mathcal{O}_F$), `𝔑` (an ideal of $\mathcal{O}_F$). -/
@[kb "shimura1973" "§2, level of a theta series [unverified]"]
def IsThetaLevelF (Q : QuadForm (𝓞 F) n) (𝔑 : Ideal (𝓞 F)) : Prop :=
  ∀ ν ∈ 𝔑, ∀ y : Fin n → F, (∀ i, y i ∈ invDifferent F) →
    algebraMap (𝓞 F) F ν * qDual Q y ∈ invDifferent F

/-! ### Quadratic Gauss sums over $\mathcal{O}_F/c$ -/

/-! ### Vanishing under a level, and completing the square -/

/-! ### The lattice $\mathcal{O}_F^n$ and its representatives modulo $c$ -/

/-! ### The $\Gamma_0(\mathfrak N)$ law -/

/-! ### The case $c = 0$ -/

/-! ### The multiplier as a character of $\Gamma_0(\mathfrak N)$ -/

end

end QuadFormsKB.HilbertModular
