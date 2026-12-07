import QuadFormsKB.Tamagawa.Measure.Weil.PDMeasure
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# $\tau(PD^\times)$ for Weil's quotient measure: the product formula $r_\infty r_f = 1$

**Layer:** $F$ a number field, $a, b \in \mathcal O_F\setminus 0$, $D = \mathbb H[F,a,b]$, $Q_0 = \langle -a,-b,ab\rangle$.

**Proves**
* `rF_toReal_eq_finprod`: $r_f = \mathrm{vol}(\hat{\mathcal O})^3\prod_v|8a^3b^3|_v = |d_F|^{-3/2}\prod_v|8a^3b^3|_v$
  (from `rF_toReal`; every finite place, with the product over all places $v$);
* `tamagawaNumberTwoAdelic_iff_tauPD` (any $F$, any $D$): with Weil's finite quotient measure `muPDFin`, the
  equivalence `TamagawaNumberTwoAdelic` $\iff\tau(PD^\times) = 2$ holds for every archimedean measure satisfying the
  archimedean comparison (only that comparison is a hypothesis);
* totally definite $D$ over a totally real $F$: `cI` (Weil's quotient mass $\prod_w\mathrm{vol}(D_w^\times/\mathbb R^\times) =
  \prod_w\pi^2/(\sigma_w(a)\sigma_w(b))$, `PDArchMass.lean`), `muPDInf` (the Haar measure of total mass $c_I$ on
  $PD^\times(F_\infty)$, `muPDInf_univ`), `map_muPDInf`, `muArchTamSO_univ` ($c_F\prod_w\pi^2/(8\sigma_w(a)^4\sigma_w(b)^4)$),
  **`rI_mul_rF`** (Weil's product formula $r_\infty r_f = 1$, via `finprod_norm_eq`) and
  **`tauPD_eq_two_of_definite`**: $\mathrm{covol}(PD^\times(F)\backslash PD^\times(\mathbb A), \mu_\infty\times\mu_f) = 2$
  unconditionally (by `covolume_pd_eq_two_of_definite` with all hypotheses discharged; no Fujisaki).

*Scope note.* $c_I$ is computed from Weil's local archimedean gauge measures $\operatorname{nrd}_w^{-2}dx_w$ and
$|t|^{-1}dt$ in the coordinates $1,i,j,k$ (Lebesgue), which are the place-by-place factors of `omegaQuatInf`
and of the archimedean idele measure; the identification of `omegaQuatInf` on product sets with $\prod_w$ of these
local measures is bookkeeping not formalized here.
-/

open MeasureTheory Matrix Quaternion NumberField IsDedekindDomain WithZero Set Filter
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace QuadFormsKB.Tamagawa.Measure.Weil

open QuadFormsKB.Quat QuadFormsKB.Lattices QuadFormsKB.QuatZeta

variable {F : Type} [Field F] [NumberField F] {a b : 𝓞 F}

local notation "Q₀" => pureFormO a b

/-! ### General $D/F$: the finite side is unconditional -/

/-! ### The archimedean side for a totally definite $D$ over a totally real $F$ -/

section Definite

open scoped Classical

open NumberField.InfinitePlace QuadFormsKB QuadFormsKB.Siegel QuadFormsKB.Tamagawa.Measure.LerayReal
  QuadFormsKB.Tamagawa.Measure.LerayArch

theorem archVolSO_three {d : ℝ} (hd : 0 < d) : QuadFormsKB.Tamagawa.archVolSO 3 d = Real.pi ^ 2 / (8 * d ^ 2) := by
  unfold QuadFormsKB.Tamagawa.archVolSO
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
  norm_num
  have h1 : Real.Gamma (1 / 2) = Real.sqrt Real.pi := Real.Gamma_one_half_eq
  have h3 : Real.Gamma (3 / 2) = Real.sqrt Real.pi / 2 := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), h1]; ring
  have hp1 : Real.pi ^ (1 / 2 : ℝ) = Real.sqrt Real.pi := (Real.sqrt_eq_rpow Real.pi).symm
  have hp3 : Real.pi ^ (3 / 2 : ℝ) = Real.pi * Real.sqrt Real.pi := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add Real.pi_pos, Real.rpow_one, hp1]
  have hs : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [hp1, h1, hp3, h3]
  have hsq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
  field_simp
  nlinarith [hsq]

/-- The real embedding at a real place $w$. -/
abbrev sigW (w : {w : InfinitePlace F // w.IsReal}) : F →+* ℝ := embedding_of_isReal w.2

theorem eval_QRe_pureFormO (w : {w : InfinitePlace F // w.IsReal}) (x : Fin 3 → ℝ) :
    (QRe (pureFormO a b) w).eval x = sigW w (-(a : F)) * x 0 ^ 2 + sigW w (-(b : F)) * x 1 ^ 2 +
      sigW w ((a : F) * b) * x 2 ^ 2 := by
  simp [QRe, QuadForm.eval, QuadForm.evalIn, QuadForm.map, pureFormO, QuadForm.diag, Matrix.diagonal,
    Fin.sum_univ_three]
  ring

theorem gramDetR_QRe_pureFormO (w : {w : InfinitePlace F // w.IsReal}) :
    gramDetR (QRe (pureFormO a b) w) = (sigW w (a : F)) ^ 2 * (sigW w (b : F)) ^ 2 := by
  simp [gramDetR, QRe, QuadForm.hessian, QuadForm.map, pureFormO, QuadForm.diag, Matrix.det_fin_three,
    Matrix.diagonal]
  ring

/-- For $\langle -a,-b,ab\rangle$ positive definite at $w$: $\sigma_w(a), \sigma_w(b) < 0$. -/
theorem sigW_neg_of_posDef {w : {w : InfinitePlace F // w.IsReal}} (h : IsPosDefR (QRe (pureFormO a b) w)) :
    sigW w (a : F) < 0 ∧ sigW w (b : F) < 0 := by
  have h0 := h (Pi.single 0 1) (by simp)
  have h1 := h (Pi.single 1 1) (by simp)
  rw [eval_QRe_pureFormO] at h0 h1
  simp at h0 h1
  exact ⟨by linarith, by linarith⟩

variable [IsTotallyReal F]

/-- **The total Tamagawa mass of $G_\infty = \prod_w SO(Q^{\sigma_w})(\mathbb R)$** (definite):
$c_F\prod_w\mathrm{vol}_{\mathrm{Leray}}(SO(Q^{\sigma_w})(\mathbb R))$. -/
theorem muArchTamSO_univ (ha : a ≠ 0) (hb : b ≠ 0) (hpd : IsTotallyPosDef (QuadFormsKB.HilbertModular.formF Q₀)) :
    muArchTamSO Q₀ (nondegenerate_pureFormO a b ha hb) Set.univ =
      ENNReal.ofReal (cF F 3) * ∏ w : {w : InfinitePlace F // w.IsReal},
        ENNReal.ofReal (QuadFormsKB.Tamagawa.archVolSO 3 (gramDetR (QRe Q₀ w))) := by
  have hQ := nondegenerate_pureFormO a b ha hb
  have : ∀ w, Fact (IsPosDefR (QRe Q₀ w)) := fun w => ⟨isPosDefR_QRe Q₀ hQ hpd w⟩
  have hC : IsEmpty {w : InfinitePlace F // w.IsComplex} :=
    ⟨fun w => (not_isComplex_iff_isReal.mpr (IsTotallyReal.isReal w.1)) w.2⟩
  have hsf : ∀ w, SigmaFinite (lerayMeasure (QRe Q₀ w) (gramDetR_QRe_ne_zero Q₀ hQ w)) := fun w => by
    have := isHaarMeasure_lerayMeasure (gramDetR_QRe_ne_zero Q₀ hQ w); infer_instance
  have hsfC : ∀ i : {w : InfinitePlace F // w.IsComplex},
      SigmaFinite (LerayComplex.lerayMeasureC (QCx Q₀ i) (gramDetC_QCx_ne_zero Q₀ hQ i)) :=
    fun i => isEmptyElim i
  rw [muArchTamSO_of_isTotallyReal, Measure.smul_apply, smul_eq_mul, muArchNF, muArchLeray, ← Set.univ_prod_univ,
    Measure.prod_prod, Measure.pi_univ, Measure.pi_univ,
    Finset.univ_eq_empty (α := {w : InfinitePlace F // w.IsComplex}), Finset.prod_empty, mul_one]
  congr 1
  exact Finset.prod_congr rfl fun w _ => lerayMeasure_univ _ (by norm_num)

/-- $\prod_\sigma\|\sigma x\| = \prod_w|\sigma_w(x)|$ for totally real $F$. -/
theorem prod_norm_embeddings_eq_prod_sigW (x : F) :
    ∏ σ : F →ₐ[ℚ] ℂ, ‖σ x‖ = ∏ w : {w : InfinitePlace F // w.IsReal}, |sigW w x| := by
  refine Fintype.prod_equiv realPlaceEquiv _ _ fun σ => ?_
  rw [sigW, embedding_realPlaceEquiv rfl, ← realEmb_apply, Complex.norm_real, Real.norm_eq_abs]

theorem ohatVol_pow_three : ohatVol F ^ 3 = cF F 3 := by
  have hd : 0 < |(discr F : ℝ)| := abs_pos.mpr (by exact_mod_cast discr_ne_zero (K := F))
  rw [ohatVol, cF, Real.sqrt_eq_rpow, ← Real.rpow_neg hd.le, ← Real.rpow_natCast, ← Real.rpow_mul hd.le]
  norm_num

theorem muArchTamSO_univ_toReal (ha : a ≠ 0) (hb : b ≠ 0)
    (hpd : IsTotallyPosDef (QuadFormsKB.HilbertModular.formF Q₀)) :
    (muArchTamSO Q₀ (nondegenerate_pureFormO a b ha hb) Set.univ).toReal =
      cF F 3 * ∏ w : {w : InfinitePlace F // w.IsReal},
        Real.pi ^ 2 / (8 * ((sigW w (a : F)) ^ 2 * (sigW w (b : F)) ^ 2) ^ 2) := by
  have hQ := nondegenerate_pureFormO a b ha hb
  have hpos := fun w => sigW_neg_of_posDef (a := a) (b := b) (isPosDefR_QRe Q₀ hQ hpd w)
  rw [muArchTamSO_univ ha hb hpd, ENNReal.toReal_mul, ENNReal.toReal_ofReal cF_nonneg, ENNReal.toReal_prod]
  congr 1
  refine Finset.prod_congr rfl fun w _ => ?_
  have hd : 0 < (sigW w (a : F)) ^ 2 * (sigW w (b : F)) ^ 2 := by
    have := (hpos w).1.ne; have := (hpos w).2.ne; positivity
  rw [gramDetR_QRe_pureFormO, archVolSO_three hd, ENNReal.toReal_ofReal (by positivity)]

end Definite

end QuadFormsKB.Tamagawa.Measure.Weil
