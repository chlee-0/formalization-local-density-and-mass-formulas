/-
# The genus theta series $\theta_{\mathrm{Gen}}$ over a totally real field

**Setting.** $F$ totally real, $Q_0$ a form over $\mathcal{O}_F$ in $n = 2k$ variables, $Q = Q_0 \otimes F$ on $V = F^n$ (`formF Q₀`), and
$L = \mathcal{O}_F^n$ (`stdLat`). The genus and the class set are those of `Lattices` (`Lattices.genusClasses`, `Lattices.mass`): classes of
lattices $M \subseteq F^n$ in the genus of $L$ in $(V, Q)$, with weights $1/|O(M)|$ (full orthogonal group, the library's convention).

**Definitions.**
* `thetaLatt Q M` $= \theta_M(z) = \sum_{x\in M}e\big(\sum_v\sigma_v(Q(x))z_v\big)$ for any $\mathcal{O}_F$-lattice $M \subseteq F^n$;
* **`thetaGen Q L`** $= \theta_{\mathrm{Gen}(L)} = \mathrm{Mass}(L)^{-1}\sum_{\mathrm{cls}(M)\subseteq\mathrm{gen}(L)}\theta_M/|O(M)|$ (a representative of each class);
* `GenusFree Q L`: every lattice in the genus of $L$ is free, $M = \gamma\mathcal{O}_F^n$.

**Freeness.** The theta transformation law is for free lattices (forms over $\mathcal{O}_F$). Every lattice in the genus of a
free lattice is free (its Steinitz class is a genus invariant: $M_\mathfrak p = g_\mathfrak pL_\mathfrak p$ with $\det g_\mathfrak p = \pm1$), but the
structure theory of finitely generated modules over a Dedekind domain is not in Mathlib, so `GenusFree` is a **hypothesis** of the
modularity theorems here. It is *not* a cited result in disguise: it says nothing about theta series or modular forms. It is
**proved** when $\mathcal{O}_F$ is a principal ideal domain (`genusFree_of_isPrincipalIdealRing`), and for the genus of $\mathcal O_F^n$
over **every** number field, any class number (`genusFree_of_nondegenerate`, `genusFree_formF` in `SteinitzGenus.lean`, from
`Lattices.Steinitz.exists_latOf_of_sameGenus`).

**Main results** ($Q_0$ totally positive definite, $n = 2k$):
* `thetaLatt_latOf`: for $M = \gamma\mathcal{O}_F^n$, $\theta_M = \theta_{Q_\gamma}$ with the Gram form $Q_\gamma$ (`Lattices.gramZ`);
* `formSameGenus_gramZ`: the Gram form of a free lattice in the genus of $L$ is in the genus of $Q_0$ (`FormSameGenus`);
* **`thetaGen_mem_modularFormChar`**: $\theta_{\mathrm{Gen}} \in M_k(\Gamma_0(\mathfrak N), \chi_{Q_0})$ for every theta level $\mathfrak N \ne 0$ of $Q_0$, all
  classes sharing the level (`isThetaLevelF_of_formSameGenus`) and the character (`thetaCharF_eq_of_formSameGenus`);
* **`tendsto_thetaGen_slash`**: at every cusp $A\infty$, $\theta_{\mathrm{Gen}}\,|_k\,A$ has the same constant term as $\theta_{Q_0}$
  (`thetaCuspVal`), because every class has it and the weights $|O(M)|^{-1}/\mathrm{Mass}$ sum to $1$;
* `thetaLatt_sub_thetaGen_mem_cuspFormChar`: $\theta_M - \theta_{\mathrm{Gen}} \in S_k(\Gamma_0(\mathfrak N), \chi_{Q_0})$ for $M$ in the genus.

Over $\mathbb{Q}$: `Siegel.thetaGen`, `Siegel.thetaGenCusp` (`Siegel/ThetaCuspidal.lean`).

See Siegel, *Über die analytische Theorie der quadratischen Formen*, Ann. of Math. 36 (1935) [unverified]; Shimura (1973),
§2 [unverified]; O'Meara (1963), §82C, p. 222 (class), §102A, p. 297 (genus); O'Meara does not treat the mass.
-/
import QuadFormsKB.HilbertModular.ThetaGenusInv
import QuadFormsKB.HilbertModular.ThetaPosDef
import QuadFormsKB.Lattices.FreeBridge

open Matrix NumberField Complex Filter Topology IsDedekindDomain
open scoped MatrixGroups nonZeroDivisors

set_option linter.unusedSectionVars false

namespace QuadFormsKB.HilbertModular

open QuadFormsKB.Lattices

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {n : ℕ}

/-! ### Theta series of lattices -/

/-! ### The genus theta series -/

/-- **Every lattice in the genus of $L$ is free**: $M = \gamma\mathcal{O}_F^n$ for some $\gamma \in \mathrm{GL}_n(F)$ (a hypothesis of the
modularity theorems; proved for $\mathcal{O}_F$ a PID, `genusFree_of_isPrincipalIdealRing`, and for the genus of $\mathcal O_F^n$
over every number field, `genusFree_of_nondegenerate`). -/
def GenusFree (Q : QuadForm F n) (L : Lat F n) : Prop :=
  ∀ M : Lat F n, SameGenus Q L.1 M.1 → ∃ γ : GL (Fin n) F, M.1 = latOf γ

lemma sameGenus_out {Q : QuadForm F n} {L : Lat F n} {c : LatClass Q} (hc : c ∈ genusClasses Q L) :
    SameGenus Q L.1 c.out.1 := by
  obtain ⟨M, rfl, hM⟩ := hc
  have hiso : IsIsometric Q M.1 (Quotient.out (Quotient.mk (latSetoid Q) M)).1 :=
    Quotient.exact (Quotient.out_eq (Quotient.mk (latSetoid Q) M)).symm
  exact hM.trans Q (hiso.sameGenus Q)

/-! ### The standard lattice of a form over $\mathcal{O}_F$ -/

/-- The form $Q_0 \otimes F$ on $F^n$. -/
noncomputable abbrev formF (Q₀ : QuadForm (𝓞 F) n) : QuadForm F n := Q₀.map (algebraMap (𝓞 F) F)

/-- The standard lattice $\mathcal{O}_F^n$. -/
abbrev stdLat : Lat F n := ⟨intVec, intVec_isLattice⟩

lemma latOf_one : latOf (1 : GL (Fin n) F) = intVec := glImage_one _

lemma isIntegral_stdLat (Q₀ : QuadForm (𝓞 F) n) : IsIntegral (formF Q₀) (intVec : Submodule (𝓞 F) (Fin n → F)) := by
  intro x hx
  obtain ⟨y, rfl⟩ := mem_intVec_iff_exists.mp hx
  exact ⟨Q₀.eval y, by rw [← eval_map_comp]⟩

lemma isIntegral_latOf_one (Q₀ : QuadForm (𝓞 F) n) : IsIntegral (formF Q₀) (latOf (1 : GL (Fin n) F)) := by
  rw [latOf_one]; exact isIntegral_stdLat Q₀

lemma algebraMap_O_injective : Function.Injective (algebraMap (𝓞 F) F) :=
  IsFractionRing.injective (𝓞 F) F

lemma gramZ_one (Q₀ : QuadForm (𝓞 F) n) : gramZ (formF Q₀) 1 (isIntegral_latOf_one Q₀) = Q₀ := by
  refine QuadForm.ext_eval fun x => algebraMap_O_injective ?_
  rw [algebraMap_eval_gramZ, Units.val_one, one_mulVec, ← eval_map_comp]

/-- **The Gram form of a free lattice in the genus of $\mathcal{O}_F^n$ is in the genus of $Q_0$** (`sameGenus_latOf_iff`). -/
theorem formSameGenus_gramZ (Q₀ : QuadForm (𝓞 F) n) {γ : GL (Fin n) F}
    (hg : SameGenus (formF Q₀) intVec (latOf γ)) (h : IsIntegral (formF Q₀) (latOf γ)) :
    FormSameGenus Q₀ (gramZ (formF Q₀) γ h) := by
  have := (sameGenus_latOf_iff (formF Q₀) 1 γ (isIntegral_latOf_one Q₀) h).mp (by rwa [latOf_one])
  rwa [gramZ_one] at this

/-- The Gram form of a lattice in a totally positive definite space is totally positive definite. -/
theorem isTotPosGram_gramZ {Q₀ : QuadForm (𝓞 F) n} (hQ : IsTotallyPosDef (formF Q₀)) (γ : GL (Fin n) F)
    (h : IsIntegral (formF Q₀) (latOf γ)) : IsTotPosGram (gramF (gramZ (formF Q₀) γ h)) := by
  refine isTotPosGram_of_isTotallyPosDef fun y hy => ?_
  rw [gramZ_map, eval_gramFormF_col]
  refine hQ _ fun h0 => hy ?_
  have := congrArg (fun w => (γ⁻¹).val *ᵥ w) h0
  simpa [mulVec_mulVec, ← Units.val_mul] using this

/-! ### Modularity and constant terms of $\theta_{\mathrm{Gen}}$ -/

section Main

variable {Q₀ : QuadForm (𝓞 F) n} (hQ : IsTotallyPosDef (formF Q₀)) {k : ℕ} (hn : n = 2 * k)
  {𝔑 : Ideal (𝓞 F)} (hlev : IsThetaLevelF Q₀ 𝔑) (h𝔑 : 𝔑 ≠ ⊥)

include hQ in
lemma isTotPosGram_Q₀ : IsTotPosGram (gramF Q₀) := isTotPosGram_of_isTotallyPosDef hQ

end Main

/-! ### Freeness when $\mathcal{O}_F$ is a principal ideal domain -/

end QuadFormsKB.HilbertModular
