import LocalDensityMass.LocalDensity.Basic.DVRCoordinateHaar
import LocalDensityMass.LocalDensity.Odd.GramTransverseProductErrorHaar

/-! The Gram-error marginal on the product chart with normalized
Haar on each coordinate factor. -/

noncomputable section

open Metric Set MeasureTheory
open scoped Matrix.Norms.Elementwise BigOperators ENNReal

namespace LocalDensity.Odd.GramTransverseCoordinates

variable {K : Type*} [NontriviallyNormedField K] [CompleteSpace K] [ProperSpace K] {n : ℕ}

local notation "M" => Matrix (Fin n) (Fin n) K
local notation "L" => Lower n → K
local notation "V" => Upper n → K

private theorem lattice_eq_prod (A : Subring K) :
    (gramTubeSourceLattice n A : Set (L × V)) =
      (dvrCoordinateLattice (ι := Lower n) A : Set L) ×ˢ
        (dvrCoordinateLattice (ι := Upper n) A : Set V) := by
  ext x
  simp only [Set.mem_prod, SetLike.mem_coe]
  constructor
  · rintro ⟨⟨l, v⟩, _, rfl⟩
    exact ⟨⟨l, trivial, rfl⟩, ⟨v, trivial, rfl⟩⟩
  · rintro ⟨⟨l, _, hl⟩, ⟨v, _, hv⟩⟩
    exact ⟨(l, v), trivial, Prod.ext hl hv⟩

variable [mL : MeasurableSpace (Lower n → K)] [bL : @BorelSpace (Lower n → K) _ mL]
  [mV : MeasurableSpace (Upper n → K)] [bV : @BorelSpace (Upper n → K) _ mV]

private theorem map_errorCoords_restrict_prod
    (A : Subring K) [IsDiscreteValuationRing A] [Finite (IsLocalRing.ResidueField A)]
    (hA : IsOpen (A : Set K)) (π : A) (hπ : Irreducible π) (j : ℕ)
    (μL : Measure L) (μV : Measure V) [μL.IsAddHaarMeasure] [μV.IsAddHaarMeasure]
    (hV : μV (dvrCoordinateLattice (ι := Upper n) A : Set V) = 1)
    (y : V) (r : ℝ) :
    let f : V → V := fun x t => (π : K) ^ j * x t
    Measure.map (f ∘ Prod.snd) ((μL.prod μV).restrict (closedBall (0, y) r)) =
      (μL (closedBall 0 r) *
        ((LocalDensityMass.Hanke.DVR.q A ^ (j * Fintype.card (Upper n)) : ℕ) : ℝ≥0∞)) •
        μV.restrict (f '' closedBall y r) := by
  dsimp only
  let f : V → V := fun x t => (π : K) ^ j * x t
  have hf : Measurable f :=
    (continuous_pi fun t => continuous_const.mul (continuous_apply t)).measurable
  change Measure.map (f ∘ Prod.snd) ((μL.prod μV).restrict (closedBall (0, y) r)) = _
  rw [← closedBall_prod_same, ← Measure.prod_restrict, ← Measure.map_map hf measurable_snd,
    Measure.map_snd_prod, Measure.restrict_apply_univ, Measure.map_smul _ hf.aemeasurable]
  rw [map_restrict_addHaar_uniformizerPow A hA π hπ j μV hV _ measurableSet_closedBall,
    smul_smul]

set_option maxHeartbeats 800000 in
/-- In the sorted Gram chart, the ambient Gram error has
density q to the sum of the lower of the two scales in each upper pair,
times the Haar mass of the lower-coordinate ball. -/
theorem integralGramTube_productAtIsometry_gramErrorDVRHaar
    [mM : MeasurableSpace M] [bM : @BorelSpace M _ mM]
    (A : Subring K) [IsDiscreteValuationRing A] [Finite (IsLocalRing.ResidueField A)]
    (hA : IsOpen (A : Set K)) (hball : ∀ x : K, x ∈ A ↔ ‖x‖ ≤ 1)
    (μL : Measure L) (μV : Measure V) (ν : Measure M)
    [μL.IsAddHaarMeasure] [μV.IsAddHaarMeasure] [ν.IsAddHaarMeasure]
    (hL : μL (dvrCoordinateLattice (ι := Lower n) A : Set L) = 1)
    (hV : μV (dvrCoordinateLattice (ι := Upper n) A : Set V) = 1)
    (hν : ν (gramTubeTargetLattice n A : Set M) = 1)
    (I : Ideal A) [IsAdicComplete I A] (π : A) (hπirred : Irreducible π) (hπ : π ∈ I)
    (hna : IsNonarchimedean (norm : K → ℝ)) (hπnorm : ‖(π : K)‖ < 1)
    (hTwo : IsUnit (2 : A)) (hTwoNorm : ‖(2 : K)‖ = 1)
    (s : Fin n → ℕ) (hsorted : Monotone s) (u : Fin n → Aˣ)
    (hu : ∀ a, ‖((u a : A) : K)‖ = 1) (j : ℕ) (hs : ∀ a, s a < j) (z : Upper n → A)
    (g : M) (hgA : ∀ a b, g a b ∈ A)
    (hg : g.transpose * Matrix.diagonal (fun a => (π : K) ^ s a * ((u a : A) : K)) * g =
      Matrix.diagonal (fun a => (π : K) ^ s a * ((u a : A) : K))) :
    let incl : (Upper n → A) → V := fun x t => (x t : K)
    let E := integralCoordinatesEquiv I π s u j hπ hTwo hs
    let G : M := Matrix.diagonal (fun a => (π : K) ^ s a * ((u a : A) : K))
    let a : L × V := (0, incl (E z))
    let gramError : M → V := fun X t => (X.transpose * G * X - G) t.val.1 t.val.2
    let dilation : V → V := fun x t => (π : K) ^ j * x t
    let q := LocalDensityMass.Hanke.DVR.q A
    ∃ (φ : L → M) (ψ : V → V) (D : (L × V) ≃L[K] M) (ρ : ℝ),
      let f := fun p : L × V => φ p.1 * (1 + scaledUpper (π : K) s j (ψ p.2))
      φ 0 = g ∧ ψ a.2 = incl z ∧ HasStrictFDerivAt f D.toContinuousLinearMap a ∧
      0 < ρ ∧ ∀ r : ℝ, 0 ≤ r → r ≤ ρ →
        (∀ p ∈ closedBall a r, gramError (f p) = dilation p.2) ∧
        Measure.map gramError (ν.restrict (D '' closedBall (D.symm (f a)) r)) =
          (((q ^ (∑ t : Upper n, s t.val.1) : ℕ) : ℝ≥0∞) * μL (closedBall 0 r)) •
            μV.restrict (dilation '' closedBall a.2 r) := by
  dsimp only
  have hprod : (μL.prod μV) (gramTubeSourceLattice n A : Set (L × V)) = 1 := by
    rw [lattice_eq_prod, Measure.prod_prod, hL, hV, mul_one]
  obtain ⟨φ, ψ, D, ρ, hφ, hψ, hderiv, hρ, hmap⟩ :=
    integralGramTube_productAtIsometry_gramErrorHaar (mM := mM) (bM := bM)
      A hA hball (μL.prod μV) ν hprod hν I π hπirred hπ hna hπnorm hTwo hTwoNorm
      s hsorted u hu j hs z g hgA hg
  let y : V := fun t => ((integralCoordinatesEquiv I π s u j hπ hTwo hs z t : A) : K)
  let dilation : V → V := fun x t => (π : K) ^ j * x t
  let q := LocalDensityMass.Hanke.DVR.q A
  let k := ∑ t : Upper n, (j - s t.val.1)
  let S := ∑ t : Upper n, s t.val.1
  have hsum : k + S = j * Fintype.card (Upper n) := by
    calc
      k + S = ∑ _t : Upper n, j := by
        dsimp only [k, S]
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun t _ => Nat.sub_add_cancel (hs t.val.1).le)
      _ = _ := by simp [Nat.mul_comm]
  let c : ℝ≥0∞ := (q ^ k : ℕ)
  have hc : c ≠ 0 := Nat.cast_ne_zero.mpr
    (pow_ne_zero _ (Nat.card_pos (α := IsLocalRing.ResidueField A)).ne')
  have htop : c ≠ ∞ := ENNReal.natCast_ne_top _
  have hcancel : c⁻¹ * c = 1 := by
    rw [mul_comm, ENNReal.mul_inv_cancel hc htop]
  have hpow : ((q ^ (j * Fintype.card (Upper n)) : ℕ) : ℝ≥0∞) =
      c * ((q ^ S : ℕ) : ℝ≥0∞) := by
    rw [← hsum, pow_add, Nat.cast_mul]
  refine ⟨φ, ψ, D, ρ, hφ, hψ, hderiv, hρ, fun r hr hrρ => ?_⟩
  obtain ⟨hpoint, heq⟩ := hmap r hr hrρ
  refine ⟨hpoint, heq.trans ?_⟩
  have hd := map_errorCoords_restrict_prod A hA π hπirred j μL μV hV y r
  change c⁻¹ • Measure.map (dilation ∘ Prod.snd)
      ((μL.prod μV).restrict (closedBall (0, y) r)) = _
  rw [hd, hpow, smul_smul, show c⁻¹ * (μL (closedBall 0 r) *
      (c * ((q ^ S : ℕ) : ℝ≥0∞))) =
      ((q ^ S : ℕ) : ℝ≥0∞) * μL (closedBall 0 r) by
        calc
          _ = (c⁻¹ * c) * (((q ^ S : ℕ) : ℝ≥0∞) * μL (closedBall 0 r)) := by ac_rfl
          _ = _ := by rw [hcancel, one_mul]]

end LocalDensity.Odd.GramTransverseCoordinates
