import LocalDensityMass.LocalDensity.Odd.GramTransverseGlobalLaw

/-! The value of the constant in the global Gram-error law.

The global law gives `m = Λ • μV.restrict (π^j · A^Upper)`. Every Gram error of a tube
matrix lies in `π^j · A^Upper`, so evaluating both sides there gives
`ν(T) = Λ · μV(π^j · A^Upper)`. The uniformizer-power pushforward gives
`q^(j·#Upper) · μV(π^j · A^Upper) = 1` for the normalized coordinate Haar measure.
Hence `Λ = ν(T) · q^(j·#Upper)`. The Haar measure on the isometry group is constructed in
the proof, so the statement has no group-measure input. The Jordan-basis form uses the
Gram of `L.h` in the scale-sorted Jordan basis. -/

noncomputable section

open Set Metric MeasureTheory Topology Filter
open scoped ENNReal Classical Pointwise Matrix.Norms.Elementwise

namespace LocalDensity.Odd.GramTransverseCoordinates

open LocalDensity.Common

variable {K : Type*} [NontriviallyNormedField K] {n : ℕ}

local notation "M" => Matrix (Fin n) (Fin n) K
local notation "L" => Lower n → K
local notation "V" => Upper n → K

section Value

variable [CompleteSpace K] [ProperSpace K]

/-- **The global Gram-error law with its constant.** For the diagonal Gram
`diag(π^{s t} u_t)` the pushforward of normalized matrix Haar, restricted to the integral
Gram tube `T`, under the literal upper Gram error is `ν(T) · q^(j·#Upper)` times normalized
coordinate Haar restricted to `π^j · A^Upper`. -/
theorem integralGramTube_gramErrorLaw_value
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
    (hu : ∀ a, ‖((u a : A) : K)‖ = 1) (j : ℕ) (hs : ∀ a, s a < j) :
    Measure.map (upperGramError (A.subtype.mapMatrix
        (Matrix.diagonal (fun t => π ^ s t * (u t : A)))))
      (ν.restrict (integralTubeSet A (Matrix.diagonal (fun t => π ^ s t * (u t : A))) π j)) =
    (ν (integralTubeSet A (Matrix.diagonal (fun t => π ^ s t * (u t : A))) π j) *
        ((LocalDensityMass.Hanke.DVR.q A ^ (j * Fintype.card (Upper n)) : ℕ) : ℝ≥0∞)) •
      μV.restrict (Set.range fun t : Upper n → A => fun q => (π : K) ^ j * (t q : K)) := by
  haveI : @OpensMeasurableSpace M _ mM := @BorelSpace.opensMeasurable M _ mM bM
  letI : MeasurableSpace (matrixIsometryGroup (Matrix.diagonal (fun t => π ^ s t * (u t : A)))) :=
    borel _
  haveI : BorelSpace (matrixIsometryGroup (Matrix.diagonal (fun t => π ^ s t * (u t : A)))) :=
    ⟨rfl⟩
  obtain ⟨Λ, hΛ⟩ := integralGramTube_gramErrorLaw (mM := mM) (bM := bM) (mL := mL) (bL := bL)
    (mV := mV) (bV := bV) A hA hball μL μV ν hL hV hν I π hπirred hπI hπ hπm hna hπnorm hTwo
    hTwoNorm s hsorted u hu j hs Measure.haar
  let Gd : Matrix (Fin n) (Fin n) A := Matrix.diagonal (fun t => π ^ s t * (u t : A))
  let e : M → V := upperGramError (A.subtype.mapMatrix Gd)
  let T : Set M := integralTubeSet A Gd π j
  let Lj : Set V := Set.range fun t : Upper n → A => fun q => (π : K) ^ j * (t q : K)
  let c : ℝ≥0∞ := ((LocalDensityMass.Hanke.DVR.q A ^ (j * Fintype.card (Upper n)) : ℕ) : ℝ≥0∞)
  have hem : Measurable e := (continuous_upperGramError _).measurable
  have hdil : Continuous fun x : V => fun q => (π : K) ^ j * x q :=
    continuous_pi fun q => continuous_const.mul (continuous_apply q)
  have hLc : IsClosed Lj := (isCompact_range (continuous_pi fun q =>
    continuous_const.mul (continuous_subtype_val.comp (continuous_apply q)))).isClosed
  have hPrange : (dvrCoordinateLattice (ι := Upper n) A : Set V) =
      Set.range fun t : Upper n → A => fun q => (t q : K) := by
    ext x
    constructor
    · rintro ⟨y, -, rfl⟩
      exact ⟨y, rfl⟩
    · rintro ⟨y, rfl⟩
      change _ ∈ (dvrCoordinateLattice (ι := Upper n) A)
      exact ⟨y, trivial, rfl⟩
  have hPm : MeasurableSet (dvrCoordinateLattice (ι := Upper n) A : Set V) := by
    rw [hPrange]
    exact (isCompact_range (continuous_pi fun q =>
      continuous_subtype_val.comp (continuous_apply q))).isClosed.measurableSet
  have himage : (fun x : V => fun q => (π : K) ^ j * x q) ''
      (dvrCoordinateLattice (ι := Upper n) A : Set V) = Lj := by
    rw [hPrange]
    ext x
    constructor
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      exact ⟨t, rfl⟩
    · rintro ⟨t, rfl⟩
      exact ⟨_, ⟨t, rfl⟩, rfl⟩
  -- the uniformizer-power pushforward on the coordinate lattice
  have h1 : c * μV Lj = 1 := by
    have hmap := map_restrict_addHaar_uniformizerPow A hA π hπirred j μV hV
      (dvrCoordinateLattice (ι := Upper n) A : Set V) hPm
    dsimp only at hmap
    have h := congrArg (fun μ : Measure V => μ univ) hmap
    rw [Measure.map_apply hdil.measurable MeasurableSet.univ, Set.preimage_univ,
      Measure.restrict_apply_univ, hV, Measure.smul_apply, Measure.restrict_apply_univ,
      smul_eq_mul, himage] at h
    exact h.symm
  -- every Gram error of the tube lies in π^j·A^Upper
  have herr : T ⊆ e ⁻¹' Lj := by
    intro X hX
    obtain ⟨y, hy⟩ :=
      exists_eq_isometryFactor_mul_transversal A I π hπI hπ hπm s u j hTwo hs hX
    have he' := (isometryFactor_product_readout A I π hπI hπ hπm s u j hTwo hs
      (isometryFactor A I π hπI hπ hπm s u j hTwo hs X) y).2.2
    rw [← hy] at he'
    exact ⟨y, he'.symm⟩
  have h2 : ν T = Λ * μV Lj := by
    have h := congrArg (fun μ : Measure V => μ Lj) hΛ
    rw [Measure.map_apply hem hLc.measurableSet, Measure.restrict_apply (hem hLc.measurableSet),
      Measure.smul_apply, Measure.restrict_apply hLc.measurableSet, Set.inter_self,
      smul_eq_mul, Set.inter_eq_right.2 herr] at h
    exact h
  have hΛv : Λ = ν T * c := by
    calc Λ = Λ * (c * μV Lj) := by rw [h1, mul_one]
      _ = Λ * μV Lj * c := by ring
      _ = ν T * c := by rw [← h2]
  rw [hΛ, hΛv]

end Value

end LocalDensity.Odd.GramTransverseCoordinates

namespace LocalDensity.Odd.JordanBasis

open LocalDensityMass GramTransverseCoordinates

variable {K : Type*} [NontriviallyNormedField K] [CompleteSpace K] [ProperSpace K] {n : ℕ}

local notation "M" => Matrix (Fin n) (Fin n) K
local notation "W" => Lower n → K
local notation "V" => Upper n → K

theorem norm_unit_eq_one_of_ball (A : Subring K) (hball : ∀ x : K, x ∈ A ↔ ‖x‖ ≤ 1)
    (u : Aˣ) : ‖((u : A) : K)‖ = 1 := by
  have h1 : ‖((u : A) : K)‖ ≤ 1 := (hball _).1 (u : A).2
  have h2 : ‖(((u⁻¹ : Aˣ) : A) : K)‖ ≤ 1 := (hball _).1 ((u⁻¹ : Aˣ) : A).2
  have hmul : ((u : A) : K) * (((u⁻¹ : Aˣ) : A) : K) = 1 := by
    have h := congrArg (fun x : A => (x : K)) u.mul_inv
    simpa only [Subring.coe_mul, Subring.coe_one] using h
  have hn : ‖((u : A) : K)‖ * ‖(((u⁻¹ : Aˣ) : A) : K)‖ = 1 := by
    rw [← norm_mul, hmul, norm_one]
  refine le_antisymm h1 ?_
  calc (1 : ℝ) = ‖((u : A) : K)‖ * ‖(((u⁻¹ : Aˣ) : A) : K)‖ := hn.symm
    _ ≤ ‖((u : A) : K)‖ * 1 := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    _ = ‖((u : A) : K)‖ := mul_one _

/-- **The global Gram-error law on the lattice.** For the Gram of `L.h` in
the scale-sorted Jordan basis, the pushforward of normalized matrix Haar restricted to the
integral Gram tube under the upper Gram error is `ν(T) · q^(j·#Upper)` times
normalized coordinate Haar on `π^j · A^Upper`. -/
theorem sortedGramTube_gramErrorLaw_value
    [mM : MeasurableSpace M] [bM : @BorelSpace M _ mM]
    [mW : MeasurableSpace W] [bW : @BorelSpace W _ mW]
    [mV : MeasurableSpace V] [bV : @BorelSpace V _ mV]
    (A : Subring K) [IsDiscreteValuationRing A] [Finite (IsLocalRing.ResidueField A)]
    [CompactSpace A] [IsFractionRing A K] {L : BasedLattice A K n} {π : A}
    (J : JordanBasis L π)
    (hA : IsOpen (A : Set K)) (hball : ∀ x : K, x ∈ A ↔ ‖x‖ ≤ 1)
    (μL : Measure W) (μV : Measure V) (ν : Measure M)
    [μL.IsAddHaarMeasure] [μV.IsAddHaarMeasure] [ν.IsAddHaarMeasure]
    (hL : μL (dvrCoordinateLattice (ι := Lower n) A : Set W) = 1)
    (hV : μV (dvrCoordinateLattice (ι := Upper n) A : Set V) = 1)
    (hν : ν (gramTubeTargetLattice n A : Set M) = 1)
    (I : Ideal A) [IsAdicComplete I A] (hπirred : Irreducible π) (hπ : π ∈ I)
    (hna : IsNonarchimedean (norm : K → ℝ)) (hπnorm : ‖(π : K)‖ < 1)
    (hTwo : IsUnit (2 : A)) (hTwoNorm : ‖(2 : K)‖ = 1)
    (j : ℕ) (hj : ∀ i, J.scale i < j) :
    let G := LinearMap.BilinForm.toMatrix (J.basis.reindex (Tuple.sort J.scale).symm) L.h
    Measure.map (upperGramError (A.subtype.mapMatrix G)) (ν.restrict (integralTubeSet A G π j)) =
      (ν (integralTubeSet A G π j) *
          ((LocalDensityMass.Hanke.DVR.q A ^ (j * Fintype.card (Upper n)) : ℕ) : ℝ≥0∞)) •
        μV.restrict (Set.range fun t : Upper n → A => fun q => (π : K) ^ j * (t q : K)) := by
  intro G
  have hG : G = Matrix.diagonal (fun i => π ^ J.scale (Tuple.sort J.scale i) *
      (J.unit (Tuple.sort J.scale i) : A)) := J.gram_in_sorted_scale_basis
  rw [hG]
  exact integralGramTube_gramErrorLaw_value (mM := mM) (bM := bM) (mL := mW) (bL := bW)
    (mV := mV) (bV := bV) A hA hball μL μV ν hL hV hν I π hπirred hπ hπirred.ne_zero
    ((IsLocalRing.mem_maximalIdeal π).2 hπirred.not_isUnit) hna hπnorm hTwo hTwoNorm
    (fun a => J.scale (Tuple.sort J.scale a)) (Tuple.monotone_sort J.scale)
    (fun a => J.unit (Tuple.sort J.scale a)) (fun a => norm_unit_eq_one_of_ball A hball _)
    j (fun a => hj (Tuple.sort J.scale a))

end LocalDensity.Odd.JordanBasis
