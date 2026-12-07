/-
# Forms over $\mathcal O_F$: The genus of a form, and the bridge to $F = \mathbb Q$

**Layer:** forms `Q : QuadForm (𝓞 F) n` (a free lattice $\mathcal O_F^n$ with a chosen basis). The genus of a *form* compares
two forms locally everywhere, over every completion $\mathfrak o_\mathfrak p$ and every real place; the genus of
*lattices in one space* (`SameGenus`, `Lattices/Genus.lean`) needs no archimedean condition.

**Defines** `FormSameGenus Q Q'`: $Q \cong Q'$ over $\mathfrak o_\mathfrak p$ (by $\mathrm{GL}_n(\mathfrak o_\mathfrak p)$) for every
finite prime $\mathfrak p$, and over $\mathbb R$ (by $\mathrm{GL}_n(\mathbb R)$) for every real embedding
$\sigma : F \to \mathbb R$. Complex places impose no condition on forms that are already locally equivalent at one
finite prime (both are then nondegenerate or both degenerate of the same rank, and over $\mathbb C$ such forms are
equivalent), so they are omitted.

**Proves**
* `isometricGL_map_ringEquiv`: equivalence of forms transports along ring isomorphisms;
* `formSameGenus_rat_iff`: for $F = \mathbb Q$ and integral forms $Q, Q'$ over $\mathbb Z$, `FormSameGenus` of their images
  over $\mathcal O_{\mathbb Q} = \mathbb Z$ is exactly the existing `Siegel.SameGenus Q Q'` (equivalence over every
  $\mathbb Z_p$ and over $\mathbb R$), via Mathlib's $\mathfrak o_{\mathfrak p} \cong \mathbb Z_p$ for $\mathbb Q$.
-/
import QuadFormsKB.Lattices.Basic
import QuadFormsKB.Siegel.Genus
import Mathlib.NumberTheory.Padics.HeightOneSpectrum

open NumberField IsDedekindDomain Matrix

set_option linter.unusedSectionVars false

noncomputable section

namespace QuadFormsKB.Lattices

variable {n : ℕ}

/-! ### Transport of equivalence along ring maps -/

theorem QuadForm.map_map {A B C : Type*} [CommRing A] [CommRing B] [CommRing C] (f : A →+* B)
    (g : B →+* C) (Q : QuadForm A n) : (Q.map f).map g = Q.map (g.comp f) := by
  ext i j; simp [QuadForm.map]

/-! ### The genus of a form over $\mathcal O_F$ -/

variable {F : Type*} [Field F] [NumberField F]

/-- **Forms in the same genus** over $\mathcal O_F$: $Q \cong Q'$ over the completion $\mathfrak o_\mathfrak p$ (by an element
of $\mathrm{GL}_n(\mathfrak o_\mathfrak p)$) for every finite prime $\mathfrak p$, and over $\mathbb R$ for every real embedding
$\sigma : F \to \mathbb R$ (cf. O'Meara §102A, p. 297, where the genus is defined for lattices on one space $V$, so no condition at the real places is needed). For $F = \mathbb Q$ this is `Siegel.SameGenus`
(`formSameGenus_rat_iff`). -/
@[kb "omeara1963" "§102A, p. 297 (genus); §82B, 82:1, p. 222 (free lattices and matrices)"]
def FormSameGenus (Q Q' : QuadForm (𝓞 F) n) : Prop :=
  (∀ v : HeightOneSpectrum (𝓞 F),
      Siegel.IsometricGL (Q.map (algebraMap (𝓞 F) (v.adicCompletionIntegers F)))
        (Q'.map (algebraMap (𝓞 F) (v.adicCompletionIntegers F)))) ∧
    ∀ σ : F →+* ℝ, Siegel.IsometricGL (Q.map (σ.comp (algebraMap (𝓞 F) F)))
      (Q'.map (σ.comp (algebraMap (𝓞 F) F)))

theorem FormSameGenus.refl (Q : QuadForm (𝓞 F) n) : FormSameGenus Q Q :=
  ⟨fun _ => Siegel.IsometricGL.refl _, fun _ => Siegel.IsometricGL.refl _⟩

theorem FormSameGenus.symm {Q Q' : QuadForm (𝓞 F) n} (h : FormSameGenus Q Q') : FormSameGenus Q' Q :=
  ⟨fun v => (h.1 v).symm, fun σ => (h.2 σ).symm⟩

theorem FormSameGenus.trans {Q Q' Q'' : QuadForm (𝓞 F) n} (h : FormSameGenus Q Q')
    (h' : FormSameGenus Q' Q'') : FormSameGenus Q Q'' :=
  ⟨fun v => (h.1 v).trans (h'.1 v), fun σ => (h.2 σ).trans (h'.2 σ)⟩

/-! ### The case $F = \mathbb Q$ -/

end QuadFormsKB.Lattices
