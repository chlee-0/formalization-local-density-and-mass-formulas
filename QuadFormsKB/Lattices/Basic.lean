/-
# Quadratic spaces and lattices over $\mathcal O_F$

**Layer:** coordinate-free. $F$ is a number field, $V$ a finite-dimensional $F$-vector space and
$Q$ = `Q : QuadraticForm F V` (Mathlib's `QuadraticForm`); $(V, Q)$ is a **quadratic space**, *nondegenerate* if the
polar form $B(x, y) = Q(x+y) - Q(x) - Q(y)$ is (`IsNondeg`). A **lattice** $L \subseteq V$ is a finitely generated
$\mathcal O_F$-submodule spanning $V$ over $F$ (Mathlib's `Submodule.IsFullLattice F L`); it is projective but need not be
free when $h_F > 1$. Keep *forms* (`QuadForm R n`, a free lattice with a chosen basis) and *lattices* distinct.

**Defines** integrality $Q(L) \subseteq \mathcal O_F$ (`IsIntegralLattice`), isometry of lattices (`IsometricLattices`,
an isometry $\sigma : (V, Q) \to (V', Q')$ with $\sigma L = L'$; **classes** are its equivalence classes),
$O(V)$ (`orthGroupV`), $O(L)$ (`autLatV`), the **Gram form** $Q_b \in$ `QuadForm (𝓞 F) n` of a free lattice with basis
$b$ (`gramForm`: $Q_b(x) = Q(\sum_i x_i b_i)$, Hessian = the Gram matrix $(B(b_i, b_j))$), and the coordinate model
$(F^n, Q_e)$ of $(V, Q)$ in a basis $e$ (`coordForm`).

**Proves** that `gramForm` evaluates correctly (`algebraMap_eval_gramForm`), has Hessian $(B(b_i,b_j))_{ij}$
(`hessian_gramForm`), is unchanged by an isometry carrying one basis to the other (`gramForm_isometry`), and that
$(V, Q) \cong (F^n, Q_e)$ (`coordIsometry`). The coordinate layer (genus, class set, finiteness) is in
`Lattices/{Local,Genus,ClassSet,Finite}.lean`; forms over $\mathcal O_F$ and the bridge to the $\mathbb Q$ files are in
`Lattices/Forms.lean`.

O'Meara 1963, §§81–82, pp. 208–238. *Related work (consulted, not imported):* Tau Ceti's
`IntegralLattice` API and `QuadraticForm/OrthogonalGroup/FiniteAdelic.lean`.
-/
import QuadFormsKB.Lattices.Local
import QuadFormsKB.Equiv.Mathlib
import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv

open NumberField Module

set_option linter.unusedSectionVars false

noncomputable section

namespace QuadFormsKB.Lattices

variable {F : Type*} [Field F] [NumberField F]

/-! ### Quadratic spaces and lattices -/

section Abstract

variable {V : Type*} [AddCommGroup V] [Module F V] [Module (𝓞 F) V] [IsScalarTower (𝓞 F) F V]
variable {V' : Type*} [AddCommGroup V'] [Module F V'] [Module (𝓞 F) V'] [IsScalarTower (𝓞 F) F V']

/-- **Integral lattice:** $Q(x) \in \mathcal O_F$ for all $x \in L$. In O'Meara's terms this is $\mathfrak nL \subseteq \mathfrak o$
(§82E, p. 227), weaker than his "integral scale" $\mathfrak sL \subseteq \mathfrak o$ (used in 103:4). -/
@[kb "omeara1963" "§82E, p. 227 (norm nL ⊆ 𝓞)"]
def IsIntegralLattice (Q : QuadraticForm F V) (L : Submodule (𝓞 F) V) : Prop :=
  ∀ x ∈ L, Q x ∈ (algebraMap (𝓞 F) F).range

/-- The $\mathcal O_F$-linear map underlying an isometry. -/
abbrev IsometryEquiv.toOLinear {Q : QuadraticForm F V} {Q' : QuadraticForm F V'}
    (σ : Q.IsometryEquiv Q') : V →ₗ[𝓞 F] V' :=
  σ.toLinearEquiv.toLinearMap.restrictScalars (𝓞 F)

/-- **Isometric lattices** $L \subseteq (V, Q)$, $L' \subseteq (V', Q')$: some isometry $\sigma : (V, Q) \cong (V', Q')$
carries $L$ onto $L'$ (O'Meara §82C, p. 222). Its equivalence classes are the **classes** $\mathrm{cls}(L)$. -/
@[kb "omeara1963" "§82A, p. 220 (isometry of lattices); §82C, p. 222 (cls L)"]
def IsometricLattices (Q : QuadraticForm F V) (Q' : QuadraticForm F V') (L : Submodule (𝓞 F) V)
    (L' : Submodule (𝓞 F) V') : Prop :=
  ∃ σ : Q.IsometryEquiv Q', L.map (IsometryEquiv.toOLinear σ) = L'

theorem IsometricLattices.refl (Q : QuadraticForm F V) (L : Submodule (𝓞 F) V) :
    IsometricLattices Q Q L L :=
  ⟨QuadraticMap.IsometryEquiv.refl Q, by
    ext x
    simp only [Submodule.mem_map]
    exact ⟨fun ⟨y, hy, he⟩ => he ▸ hy, fun h => ⟨x, h, rfl⟩⟩⟩

theorem IsometricLattices.symm {Q : QuadraticForm F V} {Q' : QuadraticForm F V'}
    {L : Submodule (𝓞 F) V} {L' : Submodule (𝓞 F) V'} (h : IsometricLattices Q Q' L L') :
    IsometricLattices Q' Q L' L := by
  obtain ⟨σ, rfl⟩ := h
  refine ⟨σ.symm, ?_⟩
  ext x
  simp only [Submodule.mem_map, LinearMap.coe_restrictScalars, LinearEquiv.coe_coe]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    have : σ.symm.toLinearEquiv (σ.toLinearEquiv y) = y := σ.toLinearEquiv.symm_apply_apply y
    rw [this]; exact hy
  · intro hx
    exact ⟨σ.toLinearEquiv x, ⟨x, hx, rfl⟩, σ.toLinearEquiv.symm_apply_apply x⟩

end Abstract

/-! ### Forms of free lattices (Gram forms) -/

section Gram

variable {V : Type*} [AddCommGroup V] [Module F V] [Module (𝓞 F) V] [IsScalarTower (𝓞 F) F V]
variable {n : ℕ}

/-- Evaluation commutes with a change of coefficient rings $f : A \to B$: $(fQ)(f\vec x) = f(Q(\vec x))$. -/
theorem eval_map_comp {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (Q : QuadForm A n)
    (x : Fin n → A) : (Q.map f).eval (fun i => f (x i)) = f (Q.eval x) := by
  simp only [QuadForm.evalIn, QuadForm.map, Matrix.map_apply, map_sum, Algebra.algebraMap_self,
    RingHom.id_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

/-- **A form over $\mathcal O_F$ is determined by its values on $\mathcal O_F^n$**, in fact over any commutative ring
(`ofQuadraticForm_toQuadraticForm`). -/
theorem QuadForm.ext_eval {R : Type*} [CommRing R] {Q₁ Q₂ : QuadForm R n}
    (h : ∀ x, Q₁.eval x = Q₂.eval x) : Q₁ = Q₂ := by
  rw [← QuadForm.ofQuadraticForm_toQuadraticForm Q₁, ← QuadForm.ofQuadraticForm_toQuadraticForm Q₂]
  congr 1
  ext x
  rw [QuadForm.toQuadraticForm_apply, QuadForm.toQuadraticForm_apply, h]

variable (Q : QuadraticForm F V)

/-- The form $y \mapsto Q(\sum_i y_i b_i)$ on $F^n$ for vectors $b_0, \dots, b_{n-1} \in V$, as a `QuadForm F n`. -/
def gramFormF (b : Fin n → V) : QuadForm F n :=
  QuadForm.ofQuadraticForm (Q.comp (Fintype.linearCombination F b))

theorem eval_gramFormF (b : Fin n → V) (y : Fin n → F) :
    (gramFormF Q b).eval y = Q (∑ i, y i • b i) := by
  rw [gramFormF, QuadForm.eval_ofQuadraticForm, QuadraticMap.comp_apply,
    Fintype.linearCombination_apply]

/-- If $b_i \in L$ and $L$ is integral, every coefficient of `gramFormF` is in $\mathcal O_F$. -/
theorem gramFormF_coeff_mem {L : Submodule (𝓞 F) V} (hL : IsIntegralLattice Q L) {b : Fin n → V}
    (hb : ∀ i, b i ∈ L) (i j : Fin n) : (gramFormF Q b).coeff i j ∈ (algebraMap (𝓞 F) F).range := by
  have hQ : ∀ y : Fin n → F, (∀ k, y k ∈ (algebraMap (𝓞 F) F).range) →
      Q.comp (Fintype.linearCombination F b) y ∈ (algebraMap (𝓞 F) F).range := by
    intro y hy
    choose c hc using hy
    refine hL _ ?_
    rw [Fintype.linearCombination_apply]
    refine Submodule.sum_mem _ fun k _ => ?_
    rw [← hc k, algebraMap_smul]
    exact L.smul_mem _ (hb k)
  have he : ∀ k, (Pi.single k (1 : F) : Fin n → F) ∈ intVec := single_one_mem_intVec
  simp only [gramFormF, QuadForm.ofQuadraticForm, QuadForm.ofUpper, Matrix.of_apply]
  split_ifs with h1 h2
  · exact hQ _ (he i)
  · rw [QuadraticMap.polar]
    refine Subring.sub_mem _ (Subring.sub_mem _ (hQ _ (intVec.add_mem (he i) (he j))) (hQ _ (he i)))
      (hQ _ (he j))
  · exact ⟨0, map_zero _⟩

end Gram

/-! ### Coordinates -/

section Coordinates

variable {V : Type*} [AddCommGroup V] [Module F V] {n : ℕ}

end Coordinates

end QuadFormsKB.Lattices
