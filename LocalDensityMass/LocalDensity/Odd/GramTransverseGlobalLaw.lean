import LocalDensityMass.LocalDensity.Odd.GramTransverseChartPiece
import LocalDensityMass.LocalDensity.Basic.MeasureLocalExt

/-! The global Gram-error law on the integral Gram tube (the cover by charts, steps 4 and 5).

Let `m` be the pushforward of normalized matrix Haar `ν`, restricted to the integral Gram
tube `T`, under the upper Gram error. For a measurable set `C` of errors, the fibre
measure of `T ∩ gramError⁻¹ C` under the isometry factor is `c(C) • μH`, so `m C = c(C) μH(O)`.
On a chart piece the step-3 mass formula gives `c(C) μH(U_r) = q^N μL(closedBall 0 r) μV C`.
Hence `m = Λ(r) • μV` on `C_r = π^j · closedBall (E z) r`, with
`Λ(r) = q^N μL(closedBall 0 r) μH(O) / μH(U_r)`. The ratio depends only on `r`; nested radii
and a common small radius at two points make it one constant `Λ₀`. The Gram error of every
tube matrix lies in `π^j · A^Upper`, which is closed. Local agreement at every point then
gives `m = Λ₀ • μV.restrict (π^j · A^Upper)`. -/

noncomputable section

open Set Metric MeasureTheory Topology Filter
open scoped ENNReal Classical Pointwise Matrix.Norms.Elementwise

namespace LocalDensity.Odd.GramTransverseCoordinates

open LocalDensity.Common

/-- A ratio identity in `ℝ≥0∞`: from `y = x a` and `x b = k v` with `0 < b < ∞`,
`y = (k a / b) v`. -/
theorem ennreal_eq_ratio_mul {a b x y k v : ℝ≥0∞} (hb0 : b ≠ 0) (hbtop : b ≠ ∞)
    (h1 : y = x * a) (h2 : x * b = k * v) : y = k * a / b * v := by
  have hx : x = k * v / b := by rw [← h2, ENNReal.mul_div_cancel_right hb0 hbtop]
  rw [h1, hx]
  simp only [div_eq_mul_inv]
  ring

/-- **Constancy of a local ratio.** If, at every point `z` and every radius `0 < r ≤ ρ z`,
`m = Λ r • μV` on the measurable sets inside `C z r`, the sets increase with `r`, and their
`μV`-mass is positive and finite, then `Λ r = Λ (ρ z₀)` for every such `z`, `r` and every
`z₀`. -/
theorem local_ratio_const {Z V : Type*} [MeasurableSpace V] (m μV : Measure V)
    (Λ : ℝ → ℝ≥0∞) (ρ : Z → ℝ) (hρ : ∀ z, 0 < ρ z) (C : Z → ℝ → Set V)
    (h : ∀ z r, 0 < r → r ≤ ρ z → ∀ s, MeasurableSet s → s ⊆ C z r → m s = Λ r * μV s)
    (hmono : ∀ z r r', r ≤ r' → C z r ⊆ C z r')
    (hmeas : ∀ z r, MeasurableSet (C z r))
    (hpos : ∀ z r, 0 < r → μV (C z r) ≠ 0) (hfin : ∀ z r, μV (C z r) ≠ ∞)
    (z₀ z : Z) {r : ℝ} (hr : 0 < r) (hrρ : r ≤ ρ z) : Λ r = Λ (ρ z₀) := by
  have step : ∀ w r r', 0 < r → r ≤ r' → r' ≤ ρ w → Λ r = Λ r' := by
    intro w r r' hr hrr hr'
    have h1 := h w r hr (hrr.trans hr') (C w r) (hmeas w r) subset_rfl
    have h2 := h w r' (hr.trans_le hrr) hr' (C w r) (hmeas w r) (hmono w r r' hrr)
    exact (ENNReal.mul_left_inj (hpos w r hr) (hfin w r)).1 (h1.symm.trans h2)
  have hmin : 0 < min r (ρ z₀) := lt_min hr (hρ z₀)
  rw [← step z _ r hmin (min_le_left _ _) hrρ,
    step z₀ _ (ρ z₀) hmin (min_le_right _ _) le_rfl]

variable {K : Type*} [NontriviallyNormedField K] {n : ℕ}

local notation "M" => Matrix (Fin n) (Fin n) K
local notation "L" => Lower n → K
local notation "V" => Upper n → K

section Global

variable [CompleteSpace K] [ProperSpace K]

/-- **The global Gram-error law (steps 4 and 5).** The pushforward of normalized matrix Haar,
restricted to the integral Gram tube of `diag(π^{s t} u_t)`, under the literal upper Gram
error is a constant multiple of `μV` restricted to `π^j · A^Upper`. -/
theorem integralGramTube_gramErrorLaw
    [mM : MeasurableSpace M] [bM : @BorelSpace M _ mM]
    [mL : MeasurableSpace L] [bL : @BorelSpace L _ mL]
    [mV : MeasurableSpace V] [bV : @BorelSpace V _ mV]
    (A : Subring K) [IsDiscreteValuationRing A] [Finite (IsLocalRing.ResidueField A)]
    [CompactSpace A]
    (hA : IsOpen (A : Set K)) (hball : ∀ x : K, x ∈ A ↔ ‖x‖ ≤ 1)
    (μL : Measure L) (μV : Measure V) (ν : Measure M)
    [μL.IsAddHaarMeasure] [μV.IsAddHaarMeasure] [ν.IsAddHaarMeasure]
    (hL : μL (dvrCoordinateLattice (ι := Lower n) A : Set L) = 1)
    (hV : μV (dvrCoordinateLattice (ι := Upper n) A : Set V) = 1)
    (hν : ν (gramTubeTargetLattice n A : Set M) = 1)
    (I : Ideal A) [IsAdicComplete I A] (π : A) (hπirred : Irreducible π) (hπI : π ∈ I)
    (hπ : π ≠ 0) (hπm : π ∈ IsLocalRing.maximalIdeal A)
    (hna : IsNonarchimedean (norm : K → ℝ)) (hπnorm : ‖(π : K)‖ < 1)
    (hTwo : IsUnit (2 : A)) (hTwoNorm : ‖(2 : K)‖ = 1)
    (s : Fin n → ℕ) (hsorted : Monotone s) (u : Fin n → Aˣ)
    (hu : ∀ a, ‖((u a : A) : K)‖ = 1) (j : ℕ) (hs : ∀ a, s a < j)
    [MeasurableSpace (matrixIsometryGroup (Matrix.diagonal (fun t => π ^ s t * (u t : A))))]
    [BorelSpace (matrixIsometryGroup (Matrix.diagonal (fun t => π ^ s t * (u t : A))))]
    (μH : Measure (matrixIsometryGroup (Matrix.diagonal (fun t => π ^ s t * (u t : A)))))
    [μH.IsHaarMeasure] :
    ∃ Λ : ℝ≥0∞,
      Measure.map (upperGramError (A.subtype.mapMatrix
          (Matrix.diagonal (fun t => π ^ s t * (u t : A)))))
        (ν.restrict (integralTubeSet A (Matrix.diagonal (fun t => π ^ s t * (u t : A))) π j)) =
      Λ • μV.restrict (Set.range fun t : Upper n → A => fun q => (π : K) ^ j * (t q : K)) := by
  haveI : @OpensMeasurableSpace M _ mM := @BorelSpace.opensMeasurable M _ mM bM
  obtain ⟨φ, -, hz⟩ := integralGramTube_chartPiece_measure_uniform (mM := mM) (bM := bM)
    (mL := mL) (bL := bL) (mV := mV) (bV := bV) A hA hball μL μV ν hL hV hν I π hπirred hπI
    hπ hπm hna hπnorm hTwo hTwoNorm s hsorted u hu j hs
  choose ρ hρ hloc using hz
  let Gd : Matrix (Fin n) (Fin n) A := Matrix.diagonal (fun t => π ^ s t * (u t : A))
  let Ψ := isometryFactor A I π hπI hπ hπm s u j hTwo hs
  let e : M → V := upperGramError (A.subtype.mapMatrix Gd)
  let T : Set M := integralTubeSet A Gd π j
  let E := integralCoordinatesEquiv I π s u j hπI hTwo hs
  let dil : V → V := fun x q => (π : K) ^ j * x q
  let Cz : (Upper n → A) → ℝ → Set V :=
    fun z r => dil '' closedBall (fun q => ((E z q : A) : K)) r
  let U : ℝ → Set (matrixIsometryGroup Gd) := fun r => {g | ∃ x ∈ closedBall (0 : L) r,
    A.subtype.mapMatrix ((g : (Matrix (Fin n) (Fin n) A)ˣ) : Matrix (Fin n) (Fin n) A) = φ x}
  let kk : ℝ → ℝ≥0∞ := fun r =>
    ((LocalDensityMass.Hanke.DVR.q A ^ (∑ t : Upper n, s t.val.1) : ℕ) : ℝ≥0∞) *
      μL (closedBall 0 r)
  let Λ : ℝ → ℝ≥0∞ := fun r => kk r * μH univ / μH (U r)
  let Lj : Set V := Set.range fun t : Upper n → A => fun q => (π : K) ^ j * (t q : K)
  have hπK : (π : K) ^ j ≠ 0 := pow_ne_zero j (fun h => hπ (Subtype.ext h))
  have hopen := isOpen_setOf_pow_dvd A hA hπ j
  have hΨm : Measurable Ψ := measurable_isometryFactor A I π hπI hπ hπm s u j hTwo hs hopen
  have hem : Measurable e := (continuous_upperGramError _).measurable
  have hdilc : Continuous dil := continuous_pi fun q => continuous_const.mul (continuous_apply q)
  have hCmeas : ∀ z r, MeasurableSet (Cz z r) := fun z r =>
    ((isCompact_closedBall _ r).image hdilc).isClosed.measurableSet
  have hCfin : ∀ z r, μV (Cz z r) ≠ ∞ := fun z r =>
    ((isCompact_closedBall _ r).image hdilc).measure_lt_top.ne
  have hball_open : ∀ z r, IsOpen (dil '' ball (fun q => ((E z q : A) : K)) r) := by
    intro z r
    have h : dil '' ball (fun q => ((E z q : A) : K)) r =
        ((π : K) ^ j) • ball (fun q => ((E z q : A) : K)) r := rfl
    rw [h]
    exact isOpen_ball.smul₀ hπK
  have hCpos : ∀ z r, 0 < r → μV (Cz z r) ≠ 0 := by
    intro z r hr h0
    have hne : (dil '' ball (fun q => ((E z q : A) : K)) r).Nonempty :=
      ⟨_, _, mem_ball_self hr, rfl⟩
    exact (hball_open z r).measure_ne_zero μV hne
      (measure_mono_null (image_mono ball_subset_closedBall) h0)
  have hCmono : ∀ z r r', r ≤ r' → Cz z r ⊆ Cz z r' := fun z r r' h =>
    image_mono (closedBall_subset_closedBall h)
  have hm : ∀ C, MeasurableSet C →
      Measure.map e (ν.restrict T) C = ν (tubeErrorSet A Gd π j C) := by
    intro C hC
    rw [Measure.map_apply hem hC, Measure.restrict_apply (hem hC)]
    exact congrArg ν (Set.inter_comm _ _)
  have hq : LocalDensityMass.Hanke.DVR.q A ≠ 0 := by
    unfold LocalDensityMass.Hanke.DVR.q
    exact Nat.card_pos.ne'
  have hUtop : ∀ r, μH (U r) ≠ ∞ := fun r =>
    ((measure_mono (subset_univ _)).trans_lt isCompact_univ.measure_lt_top).ne
  have hratio : ∀ z r, 0 < r → r ≤ ρ z → ∀ C, MeasurableSet C → C ⊆ Cz z r →
      Measure.map e (ν.restrict T) C = Λ r * μV C := by
    intro z r hr hrρ
    obtain ⟨hUm, hUloc⟩ := hloc z r hr hrρ
    have hfib : ∀ C, MeasurableSet C → ∃ c : NNReal,
        ν (tubeErrorSet A Gd π j C) = c * μH univ ∧
        ν (Ψ ⁻¹' U r ∩ tubeErrorSet A Gd π j C) = c * μH (U r) := by
      intro C hC
      obtain ⟨c, hc⟩ :=
        (tubeErrorSet_fibre_eq_smul_haar A I π hπI hπ hπm s u j hTwo hs hA hball μH ν hν C hC).2
      refine ⟨c, ?_, ?_⟩
      · have h := congrArg (fun μ : Measure (matrixIsometryGroup Gd) => μ univ) hc
        rw [Measure.map_apply hΨm MeasurableSet.univ,
          Measure.restrict_apply (hΨm MeasurableSet.univ), Set.preimage_univ, Set.univ_inter,
          Measure.coe_nnreal_smul_apply] at h
        exact h
      · have h := congrArg (fun μ : Measure (matrixIsometryGroup Gd) => μ (U r)) hc
        rw [Measure.map_apply hΨm hUm, Measure.restrict_apply (hΨm hUm),
          Measure.coe_nnreal_smul_apply] at h
        exact h
    have hkk : kk r ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.2 (pow_ne_zero _ hq))
        (Metric.measure_closedBall_pos μL (0 : L) hr).ne'
    have hUne : μH (U r) ≠ 0 := by
      intro h0
      obtain ⟨c0, -, hc0⟩ := hfib (Cz z r) (hCmeas z r)
      have hloc0 := hUloc (Cz z r) (hCmeas z r) subset_rfl
      have hzero : ν (Ψ ⁻¹' U r ∩ tubeErrorSet A Gd π j (Cz z r)) = 0 := by
        rw [hc0, h0, mul_zero]
      rw [Set.inter_comm] at hzero
      exact mul_ne_zero hkk (hCpos z r hr) (hloc0.symm.trans hzero)
    intro C hC hCr
    obtain ⟨c, h1, h2⟩ := hfib C hC
    rw [Set.inter_comm] at h2
    exact ennreal_eq_ratio_mul hUne (hUtop r) ((hm C hC).trans h1)
      (h2.symm.trans (hUloc C hC hCr))
  let z₀ : Upper n → A := 0
  have hconst : ∀ z r, 0 < r → r ≤ ρ z → Λ r = Λ (ρ z₀) := fun z r hr hrρ =>
    local_ratio_const (Measure.map e (ν.restrict T)) μV Λ ρ hρ Cz hratio hCmono hCmeas hCpos
      hCfin z₀ z hr hrρ
  have herr : ∀ X ∈ T, e X ∈ Lj := by
    intro X hX
    obtain ⟨y, hy⟩ := exists_eq_isometryFactor_mul_transversal A I π hπI hπ hπm s u j hTwo hs hX
    have he' := (isometryFactor_product_readout A I π hπI hπ hπm s u j hTwo hs
      (isometryFactor A I π hπI hπ hπm s u j hTwo hs X) y).2.2
    rw [← hy] at he'
    exact ⟨y, he'.symm⟩
  have hLc : IsClosed Lj := (isCompact_range (continuous_pi fun q =>
    continuous_const.mul (continuous_subtype_val.comp (continuous_apply q)))).isClosed
  refine ⟨Λ (ρ z₀), ?_⟩
  apply eq_of_forall_nhds
  intro v
  by_cases hv : v ∈ Lj
  · obtain ⟨t, rfl⟩ := hv
    let z : Upper n → A := E.symm t
    let r : ℝ := min (ρ z) 1
    have hr : 0 < r := lt_min (hρ z) one_pos
    have hEz : E z = t := E.apply_symm_apply t
    refine ⟨Cz z r, ?_, ?_⟩
    · refine Filter.mem_of_superset ((hball_open z r).mem_nhds ⟨_, mem_ball_self hr, ?_⟩)
        (image_mono ball_subset_closedBall)
      show (fun q => (π : K) ^ j * ((E z q : A) : K)) = fun q => (π : K) ^ j * ((t q : A) : K)
      rw [hEz]
    · have hsub : Cz z r ⊆ Lj := by
        rintro _ ⟨x, hx, rfl⟩
        obtain ⟨t', ht'⟩ := exists_integral_of_mem_closedBall A hball (E z) (min_le_right _ _) hx
        subst ht'
        exact ⟨t', rfl⟩
      rw [Measure.restrict_smul, Measure.restrict_restrict (hCmeas z r), Set.inter_eq_left.2 hsub]
      ext S hS
      rw [Measure.restrict_apply hS, Measure.smul_apply, Measure.restrict_apply hS, smul_eq_mul,
        hratio z r hr (min_le_left _ _) (S ∩ Cz z r) (hS.inter (hCmeas z r)) inter_subset_right,
        hconst z r hr (min_le_left _ _)]
  · refine ⟨Ljᶜ, hLc.isOpen_compl.mem_nhds hv, ?_⟩
    have hzero : Measure.map e (ν.restrict T) Ljᶜ = 0 := by
      rw [hm _ hLc.isOpen_compl.measurableSet]
      refine measure_mono_null (fun X hX => ?_) measure_empty
      exact absurd (herr X hX.1) hX.2
    rw [Measure.restrict_eq_zero.2 hzero, Measure.restrict_smul,
      Measure.restrict_restrict hLc.isOpen_compl.measurableSet, Set.compl_inter_self,
      Measure.restrict_empty, smul_zero]

end Global

end LocalDensity.Odd.GramTransverseCoordinates
