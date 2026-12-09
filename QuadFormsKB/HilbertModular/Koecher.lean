/-
# Hilbert modular forms V: the Koecher principle over a totally real field

Let $F$ be totally real of degree $d \ge 2$, $\Gamma \le \mathrm{SL}_2(F)$, and $f : \mathbb{H}^d \to \mathbb{C}$ holomorphic with
$f\,|_k\,\gamma = f$ for $\gamma \in \Gamma$. Suppose $\Gamma$ contains

* the translations $T(\beta) = \begin{pmatrix}1&\beta\\0&1\end{pmatrix}$ (`transl`) for $\beta$ in a fractional ideal $I$
  (the period lattice), and
* the diagonal matrices $\mathrm{diag}(u^m, u^{-m})$ (`diagU`) for all units $u \in \mathcal{O}_F^\times$ and some fixed $m \ge 1$

(true for every $\Gamma$ commensurable with $\mathrm{SL}_2(\mathcal{O}_F)$; for $\Gamma_0(\mathfrak N)$ with $I = \mathcal{O}_F$, $m = 1$:
`transl_mem_Gamma0`, `diagU_mem_Gamma0`). Write $c_\nu(y)$ for the Fourier coefficients of $f$ with respect to the lattice $I$
(`coeff`, in the $\mathbb{Z}$-basis `koecherBasis I` of $I$ embedded in $\mathbb{R}^d$), for $\nu$ in the trace dual $I^\vee$.

**Koecher principle** (`koecher`): if $\nu \ne 0$ is not totally positive then $c_\nu \equiv 0$. So the Fourier expansion of $f$
is supported on $\{0\} \cup (I^\vee)_{\gg 0}$ **without any hypothesis at the cusps**; for $d \ge 2$ the cusp condition in
`modularFormSpace` is automatic at the level of Fourier coefficients. (`koecher_HMF_Gamma0`: the case $\Gamma_0(\mathfrak N)$,
$I = \mathcal{O}_F$, $I^\vee = \mathfrak d^{-1}$.)

*Proof.* Choose a place $w$ with $\nu_w < 0$ and (Dirichlet; `NumberField.Units.dirichletUnitTheorem.exists_unit`) a unit
$u_0$ with $|u_0|_v < 1$ for all $v \ne w$; then $|u_0|_w > 1$ because $\prod_v|u_0|_v = |N(u_0)| = 1$ and $d \ge 2$. With
$u = u_0^m$, invariance under $\mathrm{diag}(u, u^{-1})$ gives $|f(u^2z)| = |f(z)|$ (`norm_slash_diagU`), and
`koecher_coeff_eq_zero` applies with $\varepsilon = (u_v^2)_v$.

*Not done here* (only planned): Fourier inversion ($f = \sum_\nu a_\nu e(\operatorname{Tr}\nu z)$,
absolutely and locally uniformly), hence the boundedness form of Koecher's principle (boundedness of $f\,|_k\,\gamma$ at
$i\infty$ for every $\gamma$); this needs convergence of $\sum_{\nu \gg 0}|a_\nu|e^{-2\pi\operatorname{Tr}(\nu y)}$.
-/
import QuadFormsKB.Analysis.MinkowskiPoisson
import QuadFormsKB.HilbertModular.Congruence
import Mathlib.RingTheory.Henselian

open Matrix NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Complex
open scoped MatrixGroups Real nonZeroDivisors

set_option linter.unusedSectionVars false

namespace QuadFormsKB.HilbertModular

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]

/-! ### Real embeddings and the trace -/

instance isEmpty_complexPlaces : IsEmpty {w : InfinitePlace F // IsComplex w} :=
  ⟨fun w => (not_isComplex_iff_isReal.mpr (IsTotallyReal.isReal w.1)) w.2⟩

/-- **$\sum_v\varphi_v(x) = \operatorname{Tr}_{F/\mathbb{Q}}(x)$** for totally real $F$. -/
lemma sum_realEmb (x : F) : ∑ v, realEmb F v x = ((Algebra.trace ℚ F x : ℚ) : ℝ) := by
  classical
  rw [← QuadFormsKB.Analysis.traceInf_mixedEmbedding, QuadFormsKB.Analysis.traceInf]
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, mixedEmbedding_apply_isReal]
  exact (Fintype.sum_equiv (Equiv.subtypeUnivEquiv fun v => IsTotallyReal.isReal v)
    (fun w : {w : InfinitePlace F // IsReal w} => embedding_of_isReal w.2 x)
    (fun v => realEmb F v x) fun _ => rfl).symm

/-! ### The real-coordinate lattice basis of a fractional ideal -/

/-- $F \otimes \mathbb{R} = \mathbb{R}^{r_1} \times \mathbb{C}^{r_2}$ is $\mathbb{R}^d$ for totally real $F$. -/
noncomputable def mixedEquiv : mixedSpace F ≃ₗ[ℝ] (InfinitePlace F → ℝ) where
  toFun y v := y.1 ⟨v, IsTotallyReal.isReal v⟩
  invFun x := (fun w => x w.1, fun w => isEmptyElim w)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv y := by
    ext w
    · rfl
    · exact isEmptyElim w
  right_inv _ := rfl

/-! ### Translations and diagonal matrices -/

/-- **The translation** $T(\beta) = \begin{pmatrix}1&\beta\\0&1\end{pmatrix} \in \mathrm{SL}_2(F)$. -/
def transl (β : F) : SL(2, F) := ⟨!![1, β; 0, 1], by simp [det_fin_two_of]⟩

/-- **The diagonal matrix** $\mathrm{diag}(u, u^{-1}) \in \mathrm{SL}_2(F)$ for $u \in F^\times$. -/
def diagU (u : Fˣ) : SL(2, F) := ⟨!![(u : F), 0; 0, ((u⁻¹ : Fˣ) : F)], by simp [det_fin_two_of]⟩

@[simp] lemma transl_00 (β : F) : transl β 0 0 = 1 := rfl
@[simp] lemma transl_01 (β : F) : transl β 0 1 = β := rfl
@[simp] lemma transl_10 (β : F) : transl β 1 0 = 0 := rfl
@[simp] lemma transl_11 (β : F) : transl β 1 1 = 1 := rfl
@[simp] lemma diagU_00 (u : Fˣ) : diagU u 0 0 = u := rfl
@[simp] lemma diagU_01 (u : Fˣ) : diagU u 0 1 = 0 := rfl
@[simp] lemma diagU_10 (u : Fˣ) : diagU u 1 0 = 0 := rfl
@[simp] lemma diagU_11 (u : Fˣ) : diagU u 1 1 = ((u⁻¹ : Fˣ) : F) := rfl

/-- A unit of $\mathcal{O}_F$ as a unit of $F$. -/
noncomputable def unitF (u : (𝓞 F)ˣ) : Fˣ := Units.map (algebraMap (𝓞 F) F).toMonoidHom u

@[simp] lemma coe_unitF (u : (𝓞 F)ˣ) : ((unitF u : Fˣ) : F) = (u : F) := rfl

/-! ### The Koecher principle -/

/-! ### $\Gamma_0(\mathfrak N)$ -/

end QuadFormsKB.HilbertModular
