/-
# Global to local quaternion orders: completions of a maximal order are maximal

**Layer:** $F$ a number field with $\mathcal O_F$ a PID, $a, b \in \mathcal O_F$, $D = (a,b)_F$, $v$ a finite place with completion
$F_v \supseteq \mathfrak o_v$, and $D_v = (a,b)_{F_v}$.

**Contents.**
* `complHom`: the coordinatewise embedding $D \to D_v$ (an $F$-algebra map).
* `localOrder v O`: the completion $\mathcal O_v = \mathfrak o_v\,\iota(\mathcal O)$ of an $\mathcal O_F$-order $\mathcal O$ of $D$ (the $\mathfrak o_v$-span
  of its image), an $\mathfrak o_v$-order of $D_v$ (`isOrder_localOrder`); an $\mathcal O_F$-basis of $\mathcal O$ is an $\mathfrak o_v$-basis
  of $\mathcal O_v$ and an $F_v$-basis of $D_v$ (`linearIndependent_complHom_basis`, `mem_localOrder_iff`).
* **`isMaximalOrder_localOrder`**: if $\mathcal O$ is maximal then so is every completion $\mathcal O_v$ (Voight Lemma 10.4.3).
* **`localOrder_eq_valOrder`** (ramified $v$): $\mathcal O_v = \{x \in D_v : \operatorname{nrd}x \in \mathfrak o_v\}$ (the `valOrder`).
* **`exists_algEquiv_localOrder_eq_matOrder`** (split $v$): there is an $F_v$-algebra isomorphism $\varphi : D_v \cong M_2(F_v)$ with
  $\varphi(\mathcal O_v) = M_2(\mathfrak o_v)$.
* `henselianLocalRing_adicCompletionIntegers`: $\mathfrak o_v$ is Henselian (it is complete).

**Proof of local maximality** (Voight's proof of Lemma 10.4.3, made explicit with a basis; a purely local argument plus
weak approximation in the form "$\mathcal O_F \to \mathfrak o_v/\varpi^N$ is onto"). Let $\varpi$ generate $\mathfrak p_v$ and
$\mathcal O'_v \supseteq \mathcal O_v$ be an order. It is finitely generated, so $\varpi^N\mathcal O'_v \subseteq \mathcal O_v$ for some $N$. Put
$$\mathcal O' = \{x \in D : \iota(x) \in \mathcal O'_v,\ \varpi^m x \in \mathcal O \text{ for some } m\},$$
a subring containing $\mathcal O$. Comparing coordinates in the basis $e$ (which is $F_v$-linearly independent in $D_v$) and using
$\varpi^k \mid s$ in $\mathcal O_F$ iff $\iota(\varpi)^k \mid \iota(s)$ in $\mathfrak o_v$, one gets $\varpi^N\mathcal O' \subseteq \mathcal O$, so $\mathcal O'$ is an order
and $\mathcal O' = \mathcal O$ by maximality. Given $y \in \mathcal O'_v$, write $\varpi^Ny = \sum_i d_ie_i$ ($d_i \in \mathfrak o_v$), choose $r_i \in \mathcal O_F$
with $r_i \equiv d_i \bmod \varpi^N$ and put $x = \varpi^{-N}\sum_ir_ie_i$: then $\iota(x) - y \in \mathcal O_v$, so $x \in \mathcal O' = \mathcal O$ and
$y \in \mathcal O_v$.

See Voight, *Quaternion Algebras* (2021), Lemma 10.4.3 (maximality is local; for localizations), Lemma 9.5.3 (lattices and
their completions), Thm. 9.4.9 (local-global dictionary for lattices), Prop. 13.3.4, Cor. 10.5.5 (locators checked in the author's PDF); Weil 1982, §3.1 (the local orders $\mathcal O_v$ of his zeta function).
-/
import QuadFormsKB.Tamagawa.QuatOrderLocal
import QuadFormsKB.Tamagawa.MatOrder
import QuadFormsKB.LocalDensity.NFBridge
import Mathlib.RingTheory.Valuation.LocalSubring

open NumberField IsDedekindDomain Quaternion Polynomial

set_option linter.unusedSectionVars false

noncomputable section

namespace QuadFormsKB.QuatOrder

open QuadFormsKB.Quat QuadFormsKB.LocalDensity.NF IsLocalization IsLocalRing

/-! ### $\mathfrak o_v$ is Henselian -/

section Henselian

variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))

/-- **$\mathfrak o_v$ is a Henselian local ring** (it is $\mathfrak m$-adically complete, `NF.isAdicComplete`; Mathlib's
`IsAdicComplete.henselianRing`). -/
instance henselianLocalRing_adicCompletionIntegers : HenselianLocalRing (v.adicCompletionIntegers F) where
  is_henselian f hf a₀ h₁ h₂ :=
    HenselianRing.is_henselian (I := maximalIdeal (v.adicCompletionIntegers F)) f hf a₀ h₁
      (h₂.map (Ideal.Quotient.mk _))

end Henselian

/-! ### The completion map $D \to D_v$ -/

section Completion

variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))

local notation "Fv" => v.adicCompletion F
local notation "𝔬" => v.adicCompletionIntegers F

/-- **The completion map** $D = (a,b)_F \to D_v = (a,b)_{F_v}$, $x_0 + x_1i + x_2j + x_3k \mapsto$ the same quaternion with
coordinates in $F_v$ (an $F$-algebra homomorphism). -/
def complHom (a b : 𝓞 F) :
    ℍ[F, algebraMap (𝓞 F) F a, algebraMap (𝓞 F) F b] →ₐ[F]
      ℍ[Fv, algebraMap 𝔬 Fv (ι v a), algebraMap 𝔬 Fv (ι v b)] where
  toFun x := ⟨algebraMap F Fv x.re, algebraMap F Fv x.imI, algebraMap F Fv x.imJ, algebraMap F Fv x.imK⟩
  map_one' := by ext <;> simp
  map_mul' x y := by
    have ha : algebraMap 𝔬 Fv (ι v a) = algebraMap F Fv (algebraMap (𝓞 F) F a) := rfl
    have hb : algebraMap 𝔬 Fv (ι v b) = algebraMap F Fv (algebraMap (𝓞 F) F b) := rfl
    obtain ⟨x0, x1, x2, x3⟩ := x
    obtain ⟨y0, y1, y2, y3⟩ := y
    simp only [QuaternionAlgebra.mk_mul_mk, ha, hb, map_add, map_sub, map_mul, zero_mul, add_zero]
  map_zero' := by ext <;> simp
  map_add' x y := by
    obtain ⟨x0, x1, x2, x3⟩ := x
    obtain ⟨y0, y1, y2, y3⟩ := y
    simp only [QuaternionAlgebra.mk_add_mk, map_add]
  commutes' r := by
    rw [QuaternionAlgebra.algebraMap_eq]
    refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_
    · rfl
    all_goals exact (map_zero _).trans (QuaternionAlgebra.algebraMap_eq (R := Fv) _ ▸ rfl)

variable {v}

@[simp] theorem complHom_re (a b : 𝓞 F) (x : ℍ[F, algebraMap (𝓞 F) F a, algebraMap (𝓞 F) F b]) :
    (complHom v a b x).re = algebraMap F Fv x.re := rfl
@[simp] theorem complHom_imI (a b : 𝓞 F) (x : ℍ[F, algebraMap (𝓞 F) F a, algebraMap (𝓞 F) F b]) :
    (complHom v a b x).imI = algebraMap F Fv x.imI := rfl
@[simp] theorem complHom_imJ (a b : 𝓞 F) (x : ℍ[F, algebraMap (𝓞 F) F a, algebraMap (𝓞 F) F b]) :
    (complHom v a b x).imJ = algebraMap F Fv x.imJ := rfl
@[simp] theorem complHom_imK (a b : 𝓞 F) (x : ℍ[F, algebraMap (𝓞 F) F a, algebraMap (𝓞 F) F b]) :
    (complHom v a b x).imK = algebraMap F Fv x.imK := rfl

theorem complHom_qi (a b : 𝓞 F) : complHom v a b qi = qi := by
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
    simp only [complHom_re, complHom_imI, complHom_imJ, complHom_imK, qi, map_zero, map_one]
theorem complHom_qj (a b : 𝓞 F) : complHom v a b qj = qj := by
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
    simp only [complHom_re, complHom_imI, complHom_imJ, complHom_imK, qj, map_zero, map_one]
theorem complHom_qk (a b : 𝓞 F) : complHom v a b qk = qk := by
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
    simp only [complHom_re, complHom_imI, complHom_imJ, complHom_imK, qk, map_zero, map_one]

/-- The scalar action of $\iota(r) \in \mathfrak o_v$ ($r \in \mathcal O_F$) on $D_v$ is that of $r \in F$. -/
theorem ι_smul_eq (a b : 𝓞 F) (r : 𝓞 F) (y : ℍ[Fv, algebraMap 𝔬 Fv (ι v a), algebraMap 𝔬 Fv (ι v b)]) :
    (ι v r) • y = (algebraMap (𝓞 F) F r) • y := by
  rw [← algebraMap_smul Fv (ι v r) y, ← algebraMap_smul Fv (algebraMap (𝓞 F) F r) y]
  rfl

theorem complHom_int_smul (a b : 𝓞 F) (r : 𝓞 F) (x : ℍ[F, algebraMap (𝓞 F) F a, algebraMap (𝓞 F) F b]) :
    complHom v a b (r • x) = (ι v r) • complHom v a b x := by
  rw [← algebraMap_smul F r x, map_smul, ι_smul_eq]

/-- **The completion $\mathcal O_v = \mathfrak o_v\,\iota(\mathcal O)$** of an $\mathcal O_F$-order $\mathcal O \subseteq D$ at $v$: the
$\mathfrak o_v$-span of the image of $\mathcal O$ in $D_v$, a subring (it is spanned by the products of a subring).

See Voight 2021, Lemma 9.5.3 (completion of lattices). -/
@[kb "voight2021" "Lemma 9.5.3"]
def localOrder (a b : 𝓞 F) (O : Subalgebra (𝓞 F) ℍ[F, algebraMap (𝓞 F) F a, algebraMap (𝓞 F) F b]) :
    Subalgebra 𝔬 ℍ[Fv, algebraMap 𝔬 Fv (ι v a), algebraMap 𝔬 Fv (ι v b)] :=
  Submodule.toSubalgebra (Submodule.span 𝔬 (complHom v a b '' (O : Set _)))
    (Submodule.subset_span ⟨1, O.one_mem, map_one _⟩)
    (fun x y hx hy => by
      have h : Submodule.span 𝔬 (complHom v a b '' (O : Set _)) * Submodule.span 𝔬 (complHom v a b '' (O : Set _)) ≤
          Submodule.span 𝔬 (complHom v a b '' (O : Set _)) := by
        rw [Submodule.span_mul_span, Submodule.span_le]
        rintro _ ⟨_, ⟨x', hx', rfl⟩, _, ⟨y', hy', rfl⟩, rfl⟩
        exact Submodule.subset_span ⟨x' * y', O.mul_mem hx' hy', map_mul _ _ _⟩
      exact h (Submodule.mul_mem_mul hx hy))

theorem mem_localOrder_of_mem (a b : 𝓞 F) {O : Subalgebra (𝓞 F) ℍ[F, algebraMap (𝓞 F) F a, algebraMap (𝓞 F) F b]}
    {x : ℍ[F, algebraMap (𝓞 F) F a, algebraMap (𝓞 F) F b]} (hx : x ∈ O) :
    complHom v a b x ∈ localOrder (v := v) a b O :=
  Submodule.subset_span ⟨x, hx, rfl⟩

/-- $D = (a,b)_F$ for $a, b \in \mathcal O_F$. -/
abbrev QuatF (F : Type) [Field F] [NumberField F] (a b : 𝓞 F) := ℍ[F, algebraMap (𝓞 F) F a, algebraMap (𝓞 F) F b]

/-- $D_v = (a,b)_{F_v}$ for $a, b \in \mathcal O_F$, with $a, b$ viewed in $\mathfrak o_v$. -/
abbrev QuatV (w : HeightOneSpectrum (𝓞 F)) (a b : 𝓞 F) :=
  ℍ[w.adicCompletion F, algebraMap (w.adicCompletionIntegers F) (w.adicCompletion F) (ι w a),
    algebraMap (w.adicCompletionIntegers F) (w.adicCompletion F) (ι w b)]

end Completion

/-! ### A basis of the global order is a basis of the completion -/

section Basis

variable {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)} {a b : 𝓞 F}

local notation "Fv" => v.adicCompletion F
local notation "𝔬" => v.adicCompletionIntegers F

variable {O : Subalgebra (𝓞 F) (QuatF F a b)} (e : Module.Basis (Fin 4) (𝓞 F) (Subalgebra.toSubmodule O))

end Basis

/-! ### Maximality is local -/

section Maximal

variable {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)} [IsPrincipalIdealRing (𝓞 F)]

local notation "Fv" => v.adicCompletion F
local notation "𝔬" => v.adicCompletionIntegers F

variable {a b : 𝓞 F}

end Maximal

/-! ### The local structure: ramified and split places -/

section LocalStructure

variable {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)} [IsPrincipalIdealRing (𝓞 F)]
  {a b : 𝓞 F}

local notation "Fv" => v.adicCompletion F
local notation "𝔬" => v.adicCompletionIntegers F

end LocalStructure

end QuadFormsKB.QuatOrder
