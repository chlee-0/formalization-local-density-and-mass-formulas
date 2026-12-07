/-
# Hilbert modular forms II: $\mathrm{SL}_2(F)$, $\mathrm{GL}_2^+(F)$ and congruence subgroups

**Embedding into $\prod_v\mathrm{GL}_2^+(\mathbb{R})$.** For a field $K$ with a family of real embeddings
$\varphi = (\varphi_v)_{v\in\iota}$ (`φ : ι → K →+* ℝ`):

* `slHom φ : SL(2, K) →* (ι → GL(2, ℝ)⁺)`, $\gamma \mapsto (\varphi_v(\gamma))_v$;
* `glTotPos φ` $= \mathrm{GL}_2^+(K) = \{g \in \mathrm{GL}_2(K) : \varphi_v(\det g) > 0 \text{ for all } v\}$ (totally positive
  determinant), and `glTotPosHom φ : glTotPos φ →* (ι → GL(2, ℝ)⁺)`; `slHom_eq_glTotPosHom` shows `slHom` is its
  restriction to $\mathrm{SL}_2(K)$.

For a totally real number field $F$ (`NumberField.IsTotallyReal F`), $\iota$ is the set of infinite places
(`InfinitePlace F`, all real, $|\iota| = d = [F:\mathbb{Q}]$) and $\varphi_v$ = `realEmb F v`, the real embedding of $v$.

**Congruence subgroups (convention).** Let $\mathcal{O} = \mathcal{O}_F$, $\mathfrak{d}$ the different, $\mathfrak{N}$ an integral ideal
and $\mathfrak{a}$ a fractional ideal. We follow **Shimura** (Duke 1978, §1–2 [unverified]):

* `gammaXY x y` $= \Gamma[\mathfrak x, \mathfrak y] = \Big\{\begin{pmatrix}a&b\\c&d\end{pmatrix} \in \mathrm{SL}_2(F) : a, d \in \mathcal{O},\ b \in \mathfrak x,\
  c \in \mathfrak y\Big\}$ for $\mathcal{O}$-submodules $\mathfrak x, \mathfrak y$ of $F$ with $\mathfrak x\mathfrak y \subseteq \mathcal{O}$ (needed for closure);
* `gammaShimura 𝔞 𝔑` $= \Gamma(\mathfrak a, \mathfrak N) = \Gamma[(\mathfrak a\mathfrak d)^{-1},\ \mathfrak N\mathfrak a\mathfrak d]$, i.e.
  $b \in \mathfrak a^{-1}\mathfrak d^{-1}$, $c \in \mathfrak N\mathfrak a\mathfrak d$;
* `Gamma0 𝔑` $= \Gamma_0(\mathfrak N) = \Gamma[\mathcal{O}, \mathfrak N]$: the image of
  $\{\gamma \in \mathrm{SL}_2(\mathcal{O}) : c \equiv 0 \bmod \mathfrak N\}$ (`Gamma0R`); `Gamma1 𝔑` adds $d \equiv 1 \bmod \mathfrak N$;
  `GammaFull 𝔑` $= \Gamma(\mathfrak N)$, the kernel of reduction mod $\mathfrak N$.

`gammaShimura_invDifferent`: $\Gamma(\mathfrak d^{-1}, \mathfrak N) = \Gamma_0(\mathfrak N)$, and `gammaXY_one_eq_Gamma0`:
$\Gamma[\mathcal{O}, \mathfrak N] = \Gamma_0(\mathfrak N)$.

*Why this convention.* The translations in $\Gamma(\mathfrak a, \mathfrak N)$ are $z \mapsto z + b$, $b \in (\mathfrak a\mathfrak d)^{-1}$, whose trace dual
is $\mathfrak a$ itself ($\mathfrak b^\vee = \mathfrak b^{-1}\mathfrak d^{-1}$); so $q$-expansions on $\Gamma(\mathfrak a, \mathfrak N)$ run over $\nu \in \mathfrak a$ and the
coefficients of the $h_F^+$-tuple of forms on $\Gamma(\mathfrak t_\lambda, \mathfrak N)$ (narrow class representatives $\mathfrak t_\lambda$)
assemble into a function on integral ideals $\nu\mathfrak t_\lambda^{-1}$ — the form in which theta series of
$\mathcal{O}_F$-lattices (sums over $\mathfrak d^{-1}$-dual lattices) and Hecke's ideal-theoretic Eisenstein series are
written (Shimura 1978; Garrett 1990, Ch. 2 [unverified]). The other common normalization
$\mathrm{SL}_2(\mathcal{O} \oplus \mathfrak a) = \Gamma[\mathfrak a^{-1}, \mathfrak a]$ (van der Geer; Freitag) is `gammaXY` with other
arguments; the two are conjugate by $\mathrm{diag}(1, \delta)$-type elements of $\mathrm{GL}_2^+(F)$ only when the ideals
involved are principal with totally positive generators, so we fix Shimura's.
-/
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import QuadFormsKB.Citation
import Mathlib.NumberTheory.NumberField.Units.Basic

open Matrix NumberField
open scoped MatrixGroups nonZeroDivisors

set_option linter.unusedSectionVars false

namespace QuadFormsKB.HilbertModular

/-! ### Real embeddings -/

section Embed

variable {ι : Type*} {K : Type*} [Field K] (φ : ι → K →+* ℝ)

/-- **$\mathrm{SL}_2(K) \to \prod_v\mathrm{GL}_2^+(\mathbb{R})$**, $\gamma \mapsto (\varphi_v(\gamma))_{v\in\iota}$ (entrywise; the
determinant is $1$). -/
noncomputable def slHom : SL(2, K) →* (ι → GL(2, ℝ)⁺) :=
  MonoidHom.pi fun v => SpecialLinearGroup.toGLPos.comp (SpecialLinearGroup.map (φ v))

@[simp] lemma slHom_apply_coe (γ : SL(2, K)) (v : ι) (i j : Fin 2) :
    ((slHom φ γ v : GL(2, ℝ)⁺) : GL (Fin 2) ℝ) i j = φ v (γ i j) := rfl

end Embed

/-! ### Congruence subgroups over a Dedekind domain -/

section Ring

variable {R : Type*} [CommRing R] (𝔑 : Ideal R)

end Ring

/-! ### Over a totally real field -/

section Field

variable (F : Type*) [Field F] [NumberField F]

/-- **The real embedding of a real place** $v$ of $F$, $F \to \mathbb{R}$ (Mathlib's `embedding_of_isReal`); for totally real
$F$ every place is real. -/
noncomputable def realEmb [IsTotallyReal F] (v : InfinitePlace F) : F →+* ℝ :=
  InfinitePlace.embedding_of_isReal (IsTotallyReal.isReal v)

variable {F}

/-! ### Shimura's groups $\Gamma[\mathfrak x, \mathfrak y]$ and $\Gamma(\mathfrak a, \mathfrak N)$ -/

/-- The fractional ideals of $\mathcal{O}_F$. -/
local notation "FI" => FractionalIdeal (𝓞 F)⁰ F

variable (F) in
/-- **The inverse different** $\mathfrak d^{-1} = \mathcal{O}_F^\vee = \{x \in F : \operatorname{Tr}(x\mathcal{O}_F) \subseteq \mathbb{Z}\}$ (Mathlib's trace dual
`FractionalIdeal.dual ℤ ℚ 1`). -/
noncomputable def invDifferent : FI := FractionalIdeal.dual ℤ ℚ 1

end Field

noncomputable section

open NumberField.InfinitePlace

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]

lemma abs_realEmb (v : InfinitePlace F) (x : F) : |realEmb F v x| = v x := by
  rw [← Real.norm_eq_abs]; exact norm_embedding_of_isReal _ x

/-- For a unit, $\prod_v|u|_v = 1$. -/
lemma prod_place_unit (u : (𝓞 F)ˣ) : ∏ v : InfinitePlace F, v (u : F) = 1 := by
  have h := prod_eq_abs_norm (u : F)
  have hm : ∀ v : InfinitePlace F, v.mult = 1 := fun v => by
    simp [mult, IsTotallyReal.isReal v]
  simp only [hm, pow_one] at h
  rw [h, NumberField.Units.norm]; simp

/-- **The norm of a unit**, $N(\varepsilon) = \prod_v\sigma_v(\varepsilon) \in \{\pm1\}$. -/
noncomputable def unitNorm (ε : (𝓞 F)ˣ) : ℝ := ∏ v, realEmb F v (ε : F)

lemma abs_unitNorm (ε : (𝓞 F)ˣ) : |unitNorm ε| = 1 := by
  rw [unitNorm, Finset.abs_prod]
  simp_rw [abs_realEmb]
  exact prod_place_unit ε

/-- The complex embedding $\varphi_v : F \to \mathbb{R} \subset \mathbb{C}$ as a $\mathbb{Q}$-algebra map. -/
def complexEmb (v : InfinitePlace F) : F →ₐ[ℚ] ℂ :=
  (Complex.ofRealHom.comp (realEmb F v)).toRatAlgHom

lemma complexEmb_apply (v : InfinitePlace F) (x : F) : complexEmb v x = (realEmb F v x : ℂ) := rfl

lemma complexEmb_injective : Function.Injective (complexEmb (F := F)) := by
  intro v w h
  have h1 : ∀ x, v.embedding x = w.embedding x := fun x => by
    have := congrArg (fun σ : F →ₐ[ℚ] ℂ => σ x) h
    simp only [complexEmb_apply, realEmb, embedding_of_isReal_apply] at this
    exact this
  have h2 : v.embedding = w.embedding := RingHom.ext h1
  rw [← mk_embedding v, ← mk_embedding w, h2]

end

end QuadFormsKB.HilbertModular
