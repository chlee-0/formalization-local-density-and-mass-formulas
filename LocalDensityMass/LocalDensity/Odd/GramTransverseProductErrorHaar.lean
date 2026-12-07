import LocalDensityMass.LocalDensity.Odd.GramTransverseProductNormalizedHaar

/-! The local ambient Haar marginal of the literal upper Gram error. -/

noncomputable section

open Filter Metric Set Topology MeasureTheory
open scoped Matrix.Norms.Elementwise BigOperators ENNReal

namespace LocalDensity.Odd.GramTransverseCoordinates

variable {K : Type*} [NontriviallyNormedField K] [CompleteSpace K] [ProperSpace K] {n : ℕ}

local notation "M" => Matrix (Fin n) (Fin n) K
local notation "L" => Lower n → K
local notation "V" => Upper n → K

variable [MeasurableSpace ((Lower n → K) × (Upper n → K))]
  [BorelSpace ((Lower n → K) × (Upper n → K))]

set_option maxHeartbeats 700000 in
/-- On small balls of the analytic product, the ambient upper Gram
error reads the normalized upper coordinates multiplied by the power of the uniformizer. The ambient Haar marginal has the inverse of
the chart index as its factor relative to this coordinate map. -/
theorem integralGramTube_productAtIsometry_gramErrorHaar
    [mV : MeasurableSpace V] [bV : @BorelSpace V _ mV]
    [mM : MeasurableSpace M] [bM : @BorelSpace M _ mM]
    (A : Subring K) [IsDiscreteValuationRing A] [Finite (IsLocalRing.ResidueField A)]
    (hA : IsOpen (A : Set K)) (hball : ∀ x : K, x ∈ A ↔ ‖x‖ ≤ 1)
    (μ : Measure (L × V)) (ν : Measure M) [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure]
    (hμ : μ (gramTubeSourceLattice n A : Set (L × V)) = 1)
    (hν : ν (gramTubeTargetLattice n A : Set M) = 1)
    (I : Ideal A) [IsAdicComplete I A] (π : A) (hπirred : Irreducible π) (hπ : π ∈ I)
    (hna : IsNonarchimedean (norm : K → ℝ)) (hπnorm : ‖(π : K)‖ < 1)
    (hTwo : IsUnit (2 : A)) (hTwoNorm : ‖(2 : K)‖ = 1)
    (s : Fin n → ℕ) (hsorted : Monotone s) (u : Fin n → Aˣ)
    (hu : ∀ a, ‖((u a : A) : K)‖ = 1) (j : ℕ) (hs : ∀ a, s a < j) (z : Upper n → A)
    (g : M) (hgA : ∀ a b, g a b ∈ A)
    (hg : g.transpose * Matrix.diagonal (fun a => (π : K) ^ s a * ((u a : A) : K)) * g =
      Matrix.diagonal (fun a => (π : K) ^ s a * ((u a : A) : K))) :
    let incl : (Upper n → A) → V := fun x q => (x q : K)
    let E := integralCoordinatesEquiv I π s u j hπ hTwo hs
    let G : M := Matrix.diagonal (fun a => (π : K) ^ s a * ((u a : A) : K))
    let a : L × V := (0, incl (E z))
    let gramError : M → V := fun X t => (X.transpose * G * X - G) t.val.1 t.val.2
    let errorCoords : L × V → V := fun p t => (π : K) ^ j * p.2 t
    let c : ℝ≥0∞ := (LocalDensityMass.Hanke.DVR.q A ^ (∑ t : Upper n, (j - s t.val.1)) : ℕ)
    ∃ (φ : L → M) (ψ : V → V) (D : (L × V) ≃L[K] M) (ρ : ℝ),
      let f := fun p : L × V => φ p.1 * (1 + scaledUpper (π : K) s j (ψ p.2))
      φ 0 = g ∧ ψ (incl (E z)) = incl z ∧ HasStrictFDerivAt f D.toContinuousLinearMap a ∧
      0 < ρ ∧ ∀ r : ℝ, 0 ≤ r → r ≤ ρ →
        (∀ p ∈ closedBall a r, gramError (f p) = errorCoords p) ∧
        Measure.map gramError (ν.restrict (D '' closedBall (D.symm (f a)) r)) =
          c⁻¹ • Measure.map errorCoords (μ.restrict (closedBall a r)) := by
  dsimp only
  let incl : (Upper n → A) → V := fun x t => (x t : K)
  let E := integralCoordinatesEquiv I π s u j hπ hTwo hs
  let G : M := Matrix.diagonal (fun i => (π : K) ^ s i * ((u i : A) : K))
  let a : L × V := (0, incl (E z))
  let gramError : M → V := fun X t => (X.transpose * G * X - G) t.val.1 t.val.2
  let errorCoords : L × V → V := fun p t => (π : K) ^ j * p.2 t
  let c : ℝ≥0∞ := (LocalDensityMass.Hanke.DVR.q A ^ (∑ t : Upper n, (j - s t.val.1)) : ℕ)
  obtain ⟨φ, ψ, D, ρ, hφ, hψ, hgroup, hinverse, hderiv, hρ, hmap⟩ :=
    integralGramTube_productAtIsometry_normalizedHaar (mM := mM) (bM := bM)
      A hA hball μ ν hμ hν I π hπirred hπ hna hπnorm hTwo hTwoNorm s hsorted u hu j hs z g hgA hg
  let f : L × V → M := fun p => φ p.1 * (1 + scaledUpper (π : K) s j (ψ p.2))
  have hfirst : Tendsto (Prod.fst : L × V → L) (𝓝 a) (𝓝 (0 : L)) :=
    continuous_fst.continuousAt
  have hsecond : Tendsto (Prod.snd : L × V → V) (𝓝 a) (𝓝 (incl (E z))) :=
    continuous_snd.continuousAt
  let S : Set V := {y | ∀ t, y t ∈ A}
  have hopen : IsOpen S := by
    have hset : S = ⋂ t : Upper n, (fun y : V => y t) ⁻¹' (A : Set K) := by
      ext y
      simp [S]
    rw [hset]
    exact isOpen_iInter_of_finite fun t => hA.preimage (continuous_apply t)
  have hmem : S ∈ 𝓝 (incl (E z)) :=
    hopen.mem_nhds (show ∀ t, incl (E z) t ∈ A from fun t => (E z t).property)
  have herr : ∀ᶠ p in 𝓝 a, gramError (f p) = errorCoords p := by
    filter_upwards [hfirst.eventually hgroup, hsecond.eventually hinverse, hsecond.eventually hmem]
      with p hg' hψ' hy
    let t : Upper n → A := fun q => ⟨p.2 q, hy q⟩
    have ht : incl t = p.2 := rfl
    have hψp : ψ p.2 = incl (E.symm t) := hψ' t ht
    have hpoly : normalizedCoordinates π s u j (E.symm t) = t := E.apply_symm_apply t
    have hlift := normalizedCoordinates_map A.subtype π s u j (E.symm t)
    rw [hpoly] at hlift
    let uK : Fin n → Kˣ := fun i => Units.map A.subtype.toMonoidHom (u i)
    have hcoord : normalizedCoordinates (π : K) s uK j (ψ p.2) = p.2 := by
      rw [hψp]
      exact hlift.trans ht
    funext q
    change ((f p).transpose * G * f p - G) q.val.1 q.val.2 = _
    calc
      _ = (π : K) ^ j * normalizedCoordinates (π : K) s uK j (ψ p.2) q :=
        gramTubeProduct_gramError_entry (π : K) s uK j (fun i => (hs i).le)
          (φ p.1) (ψ p.2) q hg'.1
      _ = _ := congrArg (fun y : V => (π : K) ^ j * y q) hcoord
  have hstrict : HasStrictFDerivAt f D.toContinuousLinearMap a := hderiv
  obtain ⟨C, T, hT, hLip⟩ := hstrict.exists_lipschitzOnWith
  have hneigh : T ∩ {p | gramError (f p) = errorCoords p} ∈ 𝓝 a := inter_mem hT herr
  obtain ⟨δ, hδ, hballδ⟩ := Metric.mem_nhds_iff.mp hneigh
  let ρ' := min ρ (δ / 2)
  refine ⟨φ, ψ, D, ρ', hφ, hψ, hstrict, lt_min hρ (by positivity), fun r hr hrρ => ?_⟩
  let B := closedBall a r
  let Y := D '' closedBall (D.symm (f a)) r
  have hsmall : B ⊆ T ∩ {p | gramError (f p) = errorCoords p} := by
    intro p hp
    exact hballδ (mem_ball.mpr ((mem_closedBall.mp hp).trans_lt
      (lt_of_le_of_lt (hrρ.trans (min_le_right _ _)) (by linarith))))
  have hpoint : ∀ p ∈ B, gramError (f p) = errorCoords p := fun p hp => (hsmall hp).2
  refine ⟨hpoint, ?_⟩
  have hfOn : ContinuousOn f B :=
    hLip.continuousOn.mono (fun _ hp => (hsmall hp).1)
  have hf : AEMeasurable f (μ.restrict B) :=
    @ContinuousOn.aemeasurable (L × V) M inferInstance inferInstance inferInstance mM
      inferInstance bM f B μ hfOn measurableSet_closedBall
  haveI : @OpensMeasurableSpace M _ mM := @BorelSpace.opensMeasurable M _ mM bM
  have hgram : Continuous (fun X : M => X.transpose * G * X - G) :=
    ((continuous_id.matrix_transpose.matrix_mul continuous_const).matrix_mul
      continuous_id).sub continuous_const
  have he : @Measurable M V mM mV gramError := by
    apply Continuous.measurable
    exact continuous_pi fun t =>
      (continuous_apply t.val.2).comp ((continuous_apply t.val.1).comp hgram)
  have hcomp : Measure.map (gramError ∘ f) (μ.restrict B) =
      Measure.map errorCoords (μ.restrict B) :=
    Measure.map_congr ((ae_restrict_mem measurableSet_closedBall).mono hpoint)
  have hp : Measure.map f (μ.restrict B) = c • ν.restrict Y :=
    hmap r hr (hrρ.trans (min_le_left _ _))
  rw [← AEMeasurable.map_map_of_aemeasurable he.aemeasurable hf, hp,
    Measure.map_smul _ he.aemeasurable] at hcomp
  have hc : c ≠ 0 := Nat.cast_ne_zero.mpr
    (pow_ne_zero _ (Nat.card_pos (α := IsLocalRing.ResidueField A)).ne')
  have htop : c ≠ ∞ := ENNReal.natCast_ne_top _
  have hcancel : c⁻¹ * c = 1 := by
    rw [mul_comm, ENNReal.mul_inv_cancel hc htop]
  change Measure.map gramError (ν.restrict Y) =
    c⁻¹ • Measure.map errorCoords (μ.restrict B)
  rw [← hcomp, smul_smul, hcancel, one_smul]

end LocalDensity.Odd.GramTransverseCoordinates
