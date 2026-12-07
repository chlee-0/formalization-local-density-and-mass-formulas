import LocalDensityMass.LocalDensity.Odd.GramTransverseIsometryTranslation
import LocalDensityMass.LocalDensity.Odd.GramTransverseJordanDVRHaar

/-! Summation step of the global Borel comparison. If finitely many integral
isometries move one measurable set to pairwise disjoint translates, the Gram-error pushforward of normalized matrix Haar on their union is the number of
translates times the pushforward on the set. Applied to the identity chart piece
of the scale-sorted Jordan basis, the union carries the local factor
`q ^ J.Nodd` once per translate. The existence of a disjoint finite cover of the
integral stabilizer by such translates is not proved here. It is a hypothesis. -/

noncomputable section

open LocalDensityMass Metric Set MeasureTheory
open scoped Matrix.Norms.Elementwise BigOperators ENNReal

namespace LocalDensity.Odd.GramTransverseCoordinates

variable {K : Type*} [NontriviallyNormedField K] [ProperSpace K] {n : ℕ}

local notation "M" => Matrix (Fin n) (Fin n) K

/-- Finitely many pairwise disjoint translates of one measurable set by integral
matrices with integral inverses: for a measurable function invariant under each
translation, the pushforward of normalized Haar on the union is the number of
translates times the pushforward on the set. -/
theorem map_restrict_iUnion_leftMul_image_eq [mM : MeasurableSpace M] [bM : BorelSpace M]
    {β : Type*} [MeasurableSpace β]
    (A : Subring K) (hA : IsOpen (A : Set K)) (ν : Measure M) [ν.IsAddHaarMeasure]
    (hν : ν (gramTubeTargetLattice n A : Set M) = 1)
    {ι : Type*} [Fintype ι] (g h : ι → M) (hgh : ∀ i, g i * h i = 1)
    (hhg : ∀ i, h i * g i = 1)
    (hgA : ∀ i a b, g i a b ∈ A) (hhA : ∀ i a b, h i a b ∈ A)
    (F : M → β) (hF : Measurable F) (hFg : ∀ i X, F (g i * X) = F X)
    (S : Set M) (hS : MeasurableSet S)
    (hdisj : Pairwise (Function.onFun Disjoint fun i => (fun X : M => g i * X) '' S)) :
    Measure.map F (ν.restrict (⋃ i, (fun X : M => g i * X) '' S)) =
      (Fintype.card ι : ℝ≥0∞) • Measure.map F (ν.restrict S) := by
  have hT : ∀ i, MeasurableSet ((fun X : M => g i * X) '' S) := by
    intro i
    let e : M ≃ᵐ M :=
      (leftMulContinuousAddEquiv (g i) (h i) (hgh i) (hhg i)).toHomeomorph.toMeasurableEquiv
    have himage : (fun X : M => g i * X) '' S = e '' S := rfl
    rw [himage]
    exact e.measurableSet_image.mpr hS
  ext B hB
  have hterm : ∀ i, ν (F ⁻¹' B ∩ (fun X : M => g i * X) '' S) =
      Measure.map F (ν.restrict S) B := by
    intro i
    have h1 := map_restrict_leftMul_image_eq A hA ν hν (g i) (h i) (hgh i) (hhg i)
      (hgA i) (hhA i) F hF (hFg i) S
    rw [← h1, Measure.map_apply hF hB, Measure.restrict_apply (hF hB)]
  have hdisj' : Pairwise (Function.onFun Disjoint fun i =>
      F ⁻¹' B ∩ (fun X : M => g i * X) '' S) :=
    fun i j hij => (hdisj hij).mono Set.inter_subset_right Set.inter_subset_right
  rw [Measure.map_apply hF hB, Measure.restrict_apply (hF hB), Set.inter_iUnion,
    measure_iUnion hdisj' (fun i => (hF hB).inter (hT i)), tsum_fintype]
  simp only [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Measure.smul_apply,
    smul_eq_mul]

/-- Finitely many pairwise disjoint translates of one measurable set by integral
isometries of `G` with integral inverses: the Gram-error pushforward of normalized
Haar on their union is the number of translates times the pushforward on the set. -/
theorem map_restrict_iUnion_leftMul_isometry_gramError
    [mM : MeasurableSpace M] [bM : BorelSpace M]
    [mV : MeasurableSpace (Upper n → K)] [bV : @BorelSpace (Upper n → K) _ mV]
    (A : Subring K) (hA : IsOpen (A : Set K)) (ν : Measure M) [ν.IsAddHaarMeasure]
    (hν : ν (gramTubeTargetLattice n A : Set M) = 1)
    {ι : Type*} [Fintype ι] (G : M) (g h : ι → M)
    (hg : ∀ i, (g i).transpose * G * g i = G) (hgh : ∀ i, g i * h i = 1)
    (hhg : ∀ i, h i * g i = 1)
    (hgA : ∀ i a b, g i a b ∈ A) (hhA : ∀ i a b, h i a b ∈ A)
    (S : Set M) (hS : MeasurableSet S)
    (hdisj : Pairwise (Function.onFun Disjoint fun i => (fun X : M => g i * X) '' S)) :
    Measure.map (fun (X : M) (t : Upper n) => (X.transpose * G * X - G) t.val.1 t.val.2)
        (ν.restrict (⋃ i, (fun X : M => g i * X) '' S)) =
      (Fintype.card ι : ℝ≥0∞) • Measure.map
        (fun (X : M) (t : Upper n) => (X.transpose * G * X - G) t.val.1 t.val.2)
        (ν.restrict S) := by
  have hc : Continuous (fun X : M => X.transpose * G * X - G) :=
    ((continuous_id.matrix_transpose.matrix_mul continuous_const).matrix_mul
      continuous_id).sub continuous_const
  have hcont : Continuous
      (fun (X : M) (t : Upper n) => (X.transpose * G * X - G) t.val.1 t.val.2) :=
    continuous_pi fun t => hc.matrix_elem t.val.1 t.val.2
  have hinv : ∀ i (X : M),
      (fun t : Upper n => ((g i * X).transpose * G * (g i * X) - G) t.val.1 t.val.2) =
        (fun t : Upper n => (X.transpose * G * X - G) t.val.1 t.val.2) := by
    intro i X
    have hX : (g i * X).transpose * G * (g i * X) = X.transpose * G * X := by
      rw [Matrix.transpose_mul]
      calc X.transpose * (g i).transpose * G * (g i * X) =
            X.transpose * ((g i).transpose * G * g i) * X := by simp only [Matrix.mul_assoc]
        _ = X.transpose * G * X := by rw [hg i]
    simp only [hX]
  exact map_restrict_iUnion_leftMul_image_eq A hA ν hν g h hgh hhg hgA hhA
    (fun (X : M) (t : Upper n) => (X.transpose * G * X - G) t.val.1 t.val.2)
    hcont.measurable hinv S hS hdisj

end LocalDensity.Odd.GramTransverseCoordinates

namespace LocalDensity.Odd.JordanBasis

open GramTransverseCoordinates

variable {K : Type*} [NontriviallyNormedField K] [CompleteSpace K] [ProperSpace K] {n : ℕ}

local notation "M" => Matrix (Fin n) (Fin n) K
local notation "W" => Lower n → K
local notation "V" => Upper n → K

variable [mW : MeasurableSpace (Lower n → K)] [bW : @BorelSpace (Lower n → K) _ mW]
  [mV : MeasurableSpace (Upper n → K)] [bV : @BorelSpace (Upper n → K) _ mV]

set_option maxHeartbeats 800000 in
/-- Gan–Yu chart at the identity on the lattice, summed over finitely
many integral isometries whose translates of one chart piece are pairwise
disjoint: the Gram error pushes the restricted matrix Haar on the union
to the number of translates times `q ^ J.Nodd` times the lower-ball mass times
the upper Haar on the `π ^ j` image of the upper ball. -/
theorem sortedGramTube_translateSum_gramErrorDVRHaar_Nodd
    [mM : MeasurableSpace M] [bM : BorelSpace M]
    (A : Subring K) [IsDiscreteValuationRing A] [Finite (IsLocalRing.ResidueField A)]
    [IsFractionRing A K] {L : BasedLattice A K n} {π : A} (J : JordanBasis L π)
    (hA : IsOpen (A : Set K)) (hball : ∀ x : K, x ∈ A ↔ ‖x‖ ≤ 1)
    (μL : Measure W) (μV : Measure V) (ν : Measure M)
    [μL.IsAddHaarMeasure] [μV.IsAddHaarMeasure] [ν.IsAddHaarMeasure]
    (hL : μL (dvrCoordinateLattice (ι := Lower n) A : Set W) = 1)
    (hV : μV (dvrCoordinateLattice (ι := Upper n) A : Set V) = 1)
    (hν : ν (gramTubeTargetLattice n A : Set M) = 1)
    (I : Ideal A) [IsAdicComplete I A] (hπirred : Irreducible π) (hπ : π ∈ I)
    (hna : IsNonarchimedean (norm : K → ℝ)) (hπnorm : ‖(π : K)‖ < 1)
    (hTwo : IsUnit (2 : A)) (hTwoNorm : ‖(2 : K)‖ = 1)
    (j : ℕ) (hj : ∀ i, J.scale i < j) (z : Upper n → A) :
    let s : Fin n → ℕ := fun a => J.scale (Tuple.sort J.scale a)
    let u : Fin n → Aˣ := fun a => J.unit (Tuple.sort J.scale a)
    let incl : (Upper n → A) → V := fun x t => (x t : K)
    let E := integralCoordinatesEquiv I π s u j hπ hTwo (fun a => hj (Tuple.sort J.scale a))
    let G : M := (LinearMap.BilinForm.toMatrix
      (J.basis.reindex (Tuple.sort J.scale).symm) L.h).map (fun x : A => (x : K))
    let a : W × V := (0, incl (E z))
    let gramError : M → V := fun X t => (X.transpose * G * X - G) t.val.1 t.val.2
    let dilation : V → V := fun x t => (π : K) ^ j * x t
    let q := LocalDensityMass.Hanke.DVR.q A
    ∃ (φ : W → M) (ψ : V → V) (D : (W × V) ≃L[K] M) (ρ : ℝ),
      let f := fun p : W × V => φ p.1 * (1 + scaledUpper (π : K) s j (ψ p.2))
      φ 0 = 1 ∧ ψ a.2 = incl z ∧ HasStrictFDerivAt f D.toContinuousLinearMap a ∧
      0 < ρ ∧ ∀ r : ℝ, 0 ≤ r → r ≤ ρ →
        ∀ {ι : Type} [Fintype ι] (g h : ι → M),
          (∀ i, (g i).transpose * G * g i = G) → (∀ i, g i * h i = 1) →
          (∀ i, h i * g i = 1) → (∀ i a b, g i a b ∈ A) → (∀ i a b, h i a b ∈ A) →
          Pairwise (Function.onFun Disjoint fun i =>
            (fun X : M => g i * X) '' (D '' closedBall (D.symm (f a)) r)) →
          Measure.map gramError
              (ν.restrict (⋃ i, (fun X : M => g i * X) '' (D '' closedBall (D.symm (f a)) r))) =
            ((Fintype.card ι : ℝ≥0∞) * (((q ^ J.Nodd : ℕ) : ℝ≥0∞) * μL (closedBall 0 r))) •
              μV.restrict (dilation '' closedBall a.2 r) := by
  have hone : ∀ a b, (1 : M) a b ∈ A := by
    intro a b
    rw [Matrix.one_apply]
    split_ifs
    · exact A.one_mem
    · exact A.zero_mem
  have hchart := sortedGramTube_productAtIsometry_gramErrorDVRHaar_Nodd (mM := mM) (bM := bM)
    A J hA hball μL μV ν hL hV hν I hπirred hπ hna hπnorm hTwo hTwoNorm j hj z 1 hone
    (by rw [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one])
  dsimp only at hchart ⊢
  obtain ⟨φ, ψ, D, ρ, hφ, hψ, hD, hρ, hr⟩ := hchart
  refine ⟨φ, ψ, D, ρ, hφ, hψ, hD, hρ, ?_⟩
  intro r hr0 hrρ ι _ g h hg hgh hhg hgA hhA hdisj
  obtain ⟨-, hmap⟩ := hr r hr0 hrρ
  refine (map_restrict_iUnion_leftMul_isometry_gramError (mM := mM) (bM := bM)
    A hA ν hν _ g h hg hgh hhg hgA hhA _ ?_ hdisj).trans ?_
  · exact (D.toHomeomorph.isClosedMap _ isClosed_closedBall).measurableSet
  · rw [hmap, smul_smul]

end LocalDensity.Odd.JordanBasis
