/-
# Weil's additive zeta function of a lattice as an Epstein zeta function

**Layer:** $F$ totally real with $\mathcal O_F$ a PID, $L = \bigoplus_iJ_ie_i \subset F^n$ (`latVec`) with totally positive Gram matrix $A$,
$Q(\xi) = \xi^{\mathsf T}A\xi$; $U = \mathcal O_F^\times$ acting on $L\setminus0$ by scalars.

$$Z^+_L(s) = |d_F|^{-1/2}\,\pi^{-d(\frac n2+s)}\,\Gamma\big(\tfrac n2+s\big)^d\;E_L\big(\tfrac n2+s\big),\qquad
  E_L(t) = \sum_{\xi\in U\backslash(L\setminus0)}|N_{F/\mathbb Q}(Q(\xi))|^{-t}\qquad(\texttt{additiveZeta\_eq\_epstein}),$$
for $n + 2s > 1$, an equality in $[0,\infty]$. *Proof.* The unfolding `additiveZeta_eq_tsum_sqClasses` writes $Z^+_L(s)$ as a sum over the
square classes $\rho$ and the fractional ideals $\mathfrak b$ of $N\mathfrak b^{-n-2s}\#\{\eta \in \mathfrak b^{-1}L : Q(\eta) = \rho\}$, with the
evaluation of the archimedean factor (`archMellin_eq`). With $h_F = 1$, $\mathfrak b = (\lambda)$, and the pairs $(\lambda,\eta)$ cover each
$U$-orbit in the shell $Q(\xi)\in\rho F^{\times2}$ exactly twice (`tsum_shell_eq`, and one representative per orbit, `tsum_fiber_rep`).

See Weil 1982, §4.5, p. 109 (unfolding over $T(\rho)$) and §3.1, pp. 39–40; Voight 2021, §26.5, (26.5.9) (the Epstein zeta functions of
the ideal classes). Locators checked in the authors' texts.
-/
import QuadFormsKB.Tamagawa.SphericalUnfold
import QuadFormsKB.Tamagawa.SphericalFibration

open NumberField NumberField.InfinitePlace MeasureTheory Matrix
open scoped ENNReal Real nonZeroDivisors

set_option linter.unusedSectionVars false

noncomputable section

namespace QuadFormsKB.QuatOrder

open QuadFormsKB.HilbertModular QuadFormsKB.IdeleClass QuadFormsKB.AdditiveZeta QuadFormsKB.SphericalZeta
  QuadFormsKB.SphericalUnfold

/-! ### Free actions: sums over orbit representatives -/

section Reps

variable {G X : Type*} [Group G] [MulAction G X]

/-- `x` is the chosen representative (`Quotient.out`) of its orbit. -/
def IsRep (x : X) : Prop := (Quotient.mk (MulAction.orbitRel G X) x).out = x

theorem isRep_out (q : MulAction.orbitRel.Quotient G X) : IsRep (G := G) q.out := by
  unfold IsRep; rw [Quotient.out_eq]

open Classical in
/-- **A sum over the representatives is a sum over the orbits.** -/
theorem tsum_isRep (h : X → ℝ≥0∞) :
    ∑' x : X, (if IsRep (G := G) x then h x else 0) = ∑' q : MulAction.orbitRel.Quotient G X, h q.out := by
  have h1 : ∑' x : X, (if IsRep (G := G) x then h x else 0) =
      ∑' x : ({x | IsRep (G := G) x} : Set X), h x := by
    rw [tsum_subtype]
    refine tsum_congr fun x => ?_
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  rw [h1]
  let e : ({x | IsRep (G := G) x} : Set X) ≃ MulAction.orbitRel.Quotient G X :=
    { toFun := fun x => Quotient.mk _ x.1
      invFun := fun q => ⟨q.out, isRep_out q⟩
      left_inv := fun x => Subtype.ext x.2
      right_inv := fun q => Quotient.out_eq q }
  rw [← e.symm.tsum_eq]
  rfl

/-- **Exactly one element of a free orbit is the representative.** -/
theorem existsUnique_smul_isRep (hfree : ∀ (g : G) (x : X), g • x = x → g = 1) (y : X) :
    ∃! g : G, IsRep (G := G) (g • y) := by
  obtain ⟨g, hg⟩ := Quotient.exact (Quotient.out_eq (Quotient.mk (MulAction.orbitRel G X) y))
  -- hg : g • y = ⟦y⟧.out
  have hrep : ∀ g' : G, IsRep (G := G) (g' • y) ↔ g' • y = (Quotient.mk (MulAction.orbitRel G X) y).out := by
    intro g'
    have : (Quotient.mk (MulAction.orbitRel G X) (g' • y)) = Quotient.mk _ y := Quotient.sound ⟨g', rfl⟩
    unfold IsRep; rw [this]; exact eq_comm
  refine ⟨g, (hrep g).2 hg, fun g' hg' => ?_⟩
  have h1 : g' • y = g • y := ((hrep g').1 hg').trans hg.symm
  have h2 : (g⁻¹ * g') • y = y := by rw [mul_smul, h1, inv_smul_smul]
  have := hfree _ _ h2
  calc g' = g * (g⁻¹ * g') := by group
    _ = g := by rw [this, mul_one]

end Reps

/-! ### Lattice points modulo units -/

section LatUnits

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {n : ℕ}

variable (F) in
/-- **The units $\mathcal O_F^\times \subseteq F^\times$.** -/
def unitsF : Subgroup Fˣ := (Units.map (algebraMap (𝓞 F) F).toMonoidHom).range

/-- **The nonzero points of $L = \bigoplus_iJ_ie_i$.** -/
abbrev LatPt (J : Fin n → (FractionalIdeal (𝓞 F)⁰ F)ˣ) := {ξ : Fin n → F // ξ ≠ 0 ∧ LatMem J ξ}

theorem latMem_smul_unit (J : Fin n → (FractionalIdeal (𝓞 F)⁰ F)ˣ) {u : Fˣ} (hu : u ∈ unitsF F) {ξ : Fin n → F}
    (hξ : LatMem J ξ) : LatMem J ((u : F) • ξ) := by
  obtain ⟨w, rfl⟩ := hu
  intro i
  have : (w : 𝓞 F) • ξ i ∈ (J i : FractionalIdeal (𝓞 F)⁰ F) := Submodule.smul_mem _ _ (hξ i)
  rw [Algebra.smul_def] at this
  exact this

instance (J : Fin n → (FractionalIdeal (𝓞 F)⁰ F)ˣ) : MulAction (unitsF F) (LatPt J) where
  smul u ξ := ⟨((u : Fˣ) : F) • ξ.1, smul_ne_zero (Units.ne_zero _) ξ.2.1, latMem_smul_unit J u.2 ξ.2.2⟩
  one_smul ξ := Subtype.ext (one_smul _ _)
  mul_smul u w ξ := Subtype.ext (by
    show (((u * w : unitsF F) : Fˣ) : F) • ξ.1 = ((u : Fˣ) : F) • (((w : Fˣ) : F) • ξ.1)
    rw [Subgroup.coe_mul, Units.val_mul, mul_smul])

theorem smul_latPt_val {J : Fin n → (FractionalIdeal (𝓞 F)⁰ F)ˣ} (u : unitsF F) (ξ : LatPt J) :
    (u • ξ).1 = ((u : Fˣ) : F) • ξ.1 := rfl

theorem latPt_free (J : Fin n → (FractionalIdeal (𝓞 F)⁰ F)ˣ) (u : unitsF F) (ξ : LatPt J) (h : u • ξ = ξ) :
    u = 1 := by
  obtain ⟨i, hi⟩ : ∃ i, ξ.1 i ≠ 0 := by
    by_contra hc; push Not at hc; exact ξ.2.1 (funext hc)
  have h1 := congrFun (congrArg Subtype.val h) i
  rw [smul_latPt_val, Pi.smul_apply, smul_eq_mul] at h1
  have : ((u : Fˣ) : F) = 1 := by
    have := mul_right_cancel₀ hi (h1.trans (one_mul _).symm)
    exact this
  exact Subtype.ext (Units.ext this)

/-- **The Epstein zeta function of the lattice** $E_L(t) = \sum_{\xi\in\mathcal O_F^\times\backslash(L\setminus0)}|N(Q(\xi))|^{-t}$, in $[0,\infty]$. -/
def epsteinLat (A : Matrix (Fin n) (Fin n) F) (J : Fin n → (FractionalIdeal (𝓞 F)⁰ F)ˣ) (t : ℝ) : ℝ≥0∞ :=
  ∑' q : MulAction.orbitRel.Quotient (unitsF F) (LatPt J),
    ENNReal.ofReal (|(Algebra.norm ℚ (qv A q.out.1) : ℝ)| ^ (-t))

variable [IsPrincipalIdealRing (𝓞 F)]

open Classical in
/-- The weight on vectors used with `tsum_shell_eq`: $w(\xi) = (|NQ(\xi)|/|N\rho|)^{-a/2}$ on the chosen orbit representatives in $L\setminus0$. -/
def repWeight (A : Matrix (Fin n) (Fin n) F) (J : Fin n → (FractionalIdeal (𝓞 F)⁰ F)ˣ) (ρ : F) (a : ℝ)
    (ξ : Fin n → F) : ℝ≥0∞ :=
  if h : ξ ≠ 0 ∧ LatMem J ξ then
    (if IsRep (G := unitsF F) (⟨ξ, h⟩ : LatPt J) then
      ENNReal.ofReal ((|(Algebra.norm ℚ (qv A ξ) : ℝ)| / |(Algebra.norm ℚ ρ : ℝ)|) ^ (-(a / 2))) else 0) else 0

omit [IsPrincipalIdealRing (𝓞 F)] in
/-- $\prod_v\sigma_v(\rho) = |N_{F/\mathbb Q}(\rho)|$ for $\rho$ totally positive. -/
theorem prod_realEmb_eq {ρ : F} (hρ : ∀ v : InfinitePlace F, 0 < realEmb F v ρ) :
    ∏ v : InfinitePlace F, realEmb F v ρ = |(Algebra.norm ℚ ρ : ℝ)| := by
  have h := InfinitePlace.prod_eq_abs_norm ρ
  rw [← Rat.cast_abs, ← h]
  refine Finset.prod_congr rfl fun v _ => ?_
  have hm : v.mult = 1 := by unfold InfinitePlace.mult; rw [if_pos (IsTotallyReal.isReal v)]
  rw [hm, pow_one, ← InfinitePlace.norm_embedding_of_isReal (IsTotallyReal.isReal v), Real.norm_eq_abs]
  exact (abs_of_pos (hρ v)).symm

/-- The archimedean constant $K(s) = |d_F|^{-1/2}(\pi^{-(n+2s)/2}\Gamma(\frac{n+2s}2))^{d}$. -/
def epsteinConst (F : Type) [Field F] [NumberField F] (n : ℕ) (s : ℝ) : ℝ :=
  ideleConst F * (π ^ (-((n : ℝ) + 2 * s) / 2) * Real.Gamma (((n : ℝ) + 2 * s) / 2)) ^ Fintype.card (InfinitePlace F)

omit [IsPrincipalIdealRing (𝓞 F)] in
theorem epsteinConst_pos (hn : 1 ≤ n) {s : ℝ} (hs : 0 ≤ s) : 0 < epsteinConst F n s := by
  have hC : 0 < ideleConst F := by
    rw [SphericalFibration.ideleConst_eq]
    exact Real.rpow_pos_of_pos (abs_pos.2 (by exact_mod_cast NumberField.discr_ne_zero F)) _
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact mul_pos hC (pow_pos (mul_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.Gamma_pos_of_pos (by linarith))) _)

omit [IsTotallyReal F] [IsPrincipalIdealRing (𝓞 F)] in
theorem continuousAt_epsteinConst (hn : 1 ≤ n) : ContinuousAt (epsteinConst F n) 0 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  unfold epsteinConst
  refine continuousAt_const.mul (ContinuousAt.pow (ContinuousAt.mul ?_ ?_) _)
  · exact (Real.continuousAt_const_rpow Real.pi_pos.ne').comp (by fun_prop)
  · refine ((Real.differentiableAt_Gamma fun m => ?_).continuousAt).comp (f := fun s : ℝ => ((n : ℝ) + 2 * s) / 2)
      (by fun_prop)
    have : (0 : ℝ) < ((n : ℝ) + 2 * 0) / 2 := by linarith
    intro h; rw [h] at this; have := Nat.cast_nonneg (α := ℝ) m; linarith

end LatUnits

end QuadFormsKB.QuatOrder
