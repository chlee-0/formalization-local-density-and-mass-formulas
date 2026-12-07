import LocalDensityMass.LocalDensity.Odd.GramTransverseTranslateSum

/-! Disjointness of isometry translates from metric separation. In the entrywise
sup norm over a nonarchimedean field, left multiplication by a matrix with entries
of norm at most one does not increase distances. Hence translates of a set inside
a closed ball of radius `R` are pairwise disjoint when the translated centres are
more than `R` apart. Applied to the identity chart piece of the sorted Jordan Gram,
the summed Gram-error formula holds for every separated finite family of integral
isometries. The covering of the integral Gram tube by such a family is not proved
here. -/

noncomputable section

open LocalDensityMass Metric Set MeasureTheory
open scoped Matrix.Norms.Elementwise BigOperators ENNReal

namespace LocalDensity.Odd.GramTransverseCoordinates

variable {K : Type*} [NontriviallyNormedField K] {n : ℕ}

local notation "M" => Matrix (Fin n) (Fin n) K

/-- Left multiplication by a matrix whose entries have norm at most one does not
increase the entrywise sup norm over a nonarchimedean field. -/
theorem norm_mul_le_of_entries_le_one (hna : IsNonarchimedean (norm : K → ℝ)) {g Y : M}
    (hg : ∀ a b, ‖g a b‖ ≤ 1) : ‖g * Y‖ ≤ ‖Y‖ := by
  refine (Matrix.norm_le_iff (norm_nonneg Y)).2 fun a b => ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_induction _ (fun x : K => ‖x‖ ≤ ‖Y‖)
    (fun x y hx hy => (hna x y).trans (max_le hx hy)) (by simpa using norm_nonneg Y)
    fun k _ => ?_
  rw [norm_mul]
  calc ‖g a k‖ * ‖Y k b‖ ≤ 1 * ‖Y‖ :=
        mul_le_mul (hg a k) (Matrix.norm_entry_le_entrywise_sup_norm Y) (norm_nonneg _)
          zero_le_one
    _ = ‖Y‖ := one_mul _

/-- The entrywise sup norm of matrices over a nonarchimedean field is ultrametric. -/
theorem norm_add_le_max_of_isNonarchimedean (hna : IsNonarchimedean (norm : K → ℝ))
    (X Y : M) : ‖X + Y‖ ≤ max ‖X‖ ‖Y‖ := by
  refine (Matrix.norm_le_iff (le_max_of_le_left (norm_nonneg X))).2 fun a b => ?_
  rw [Matrix.add_apply]
  exact (hna _ _).trans (max_le_max (Matrix.norm_entry_le_entrywise_sup_norm X)
    (Matrix.norm_entry_le_entrywise_sup_norm Y))

/-- Translates of a set inside `closedBall c R` by matrices with entries of norm at
most one are pairwise disjoint when the translated centres are more than `R` apart. -/
theorem pairwise_disjoint_leftMul_images_of_separated
    (hna : IsNonarchimedean (norm : K → ℝ)) {ι : Type*} (g : ι → M)
    (hg : ∀ i a b, ‖g i a b‖ ≤ 1) (S : Set M) (c : M) (R : ℝ)
    (hS : S ⊆ closedBall c R) (hsep : Pairwise fun i j => R < ‖g i * c - g j * c‖) :
    Pairwise (Function.onFun Disjoint fun i => (fun X : M => g i * X) '' S) := by
  intro i j hij
  rw [Function.onFun, Set.disjoint_left]
  rintro _ ⟨X, hX, rfl⟩ ⟨Y, hY, hXY⟩
  dsimp only at hXY
  have hXc : ‖X - c‖ ≤ R := by
    have h := hS hX
    rwa [Metric.mem_closedBall, dist_eq_norm] at h
  have hYc : ‖Y - c‖ ≤ R := by
    have h := hS hY
    rwa [Metric.mem_closedBall, dist_eq_norm] at h
  have h1 : ‖g i * X - g i * c‖ ≤ R := by
    rw [← Matrix.mul_sub]
    exact (norm_mul_le_of_entries_le_one hna (hg i)).trans hXc
  have h2 : ‖g j * Y - g j * c‖ ≤ R := by
    rw [← Matrix.mul_sub]
    exact (norm_mul_le_of_entries_le_one hna (hg j)).trans hYc
  have hle : ‖g i * c - g j * c‖ ≤ R := by
    have heq : g i * c - g j * c = (g j * Y - g j * c) + -(g i * X - g i * c) := by
      rw [hXY]
      abel
    rw [heq]
    exact (norm_add_le_max_of_isNonarchimedean hna _ _).trans
      (max_le h2 (by rwa [norm_neg]))
  exact absurd hle (not_le.2 (hsep hij))

/-- The image of a closed ball under a continuous linear equivalence with norm bound
`‖D x‖ ≤ C * ‖x‖` lies in the closed ball of radius `C * r` around the image of the
centre. -/
theorem image_closedBall_subset_closedBall {E : Type*} [NormedAddCommGroup E]
    [Module K E]
    (D : E ≃L[K] M) {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ x, ‖D x‖ ≤ C * ‖x‖) (x : E) (r : ℝ) :
    D '' closedBall x r ⊆ closedBall (D x) (C * r) := by
  rintro _ ⟨y, hy, rfl⟩
  rw [Metric.mem_closedBall, dist_eq_norm, ← map_sub]
  rw [Metric.mem_closedBall, dist_eq_norm] at hy
  exact (hC (y - x)).trans (mul_le_mul_of_nonneg_left hy hC0)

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
/-- Gan–Yu chart at the identity on the lattice, summed over every finite
family of integral isometries whose translated chart centres are more than
`C * r` apart, for any norm bound `‖D x‖ ≤ C * ‖x‖`: the Gram error pushes the restricted matrix Haar on the
union to the number of translates times `q ^ J.Nodd` times the lower-ball mass
times the upper Haar on the `π ^ j` image of the upper ball. -/
theorem sortedGramTube_separatedSum_gramErrorDVRHaar_Nodd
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
          ∀ C : ℝ, 0 ≤ C → (∀ x, ‖D x‖ ≤ C * ‖x‖) →
          Pairwise (fun i i' => C * r < ‖g i * f a - g i' * f a‖) →
          Measure.map gramError
              (ν.restrict (⋃ i, (fun X : M => g i * X) '' (D '' closedBall (D.symm (f a)) r))) =
            ((Fintype.card ι : ℝ≥0∞) * (((q ^ J.Nodd : ℕ) : ℝ≥0∞) * μL (closedBall 0 r))) •
              μV.restrict (dilation '' closedBall a.2 r) := by
  have hsum := sortedGramTube_translateSum_gramErrorDVRHaar_Nodd (mM := mM) (bM := bM)
    A J hA hball μL μV ν hL hV hν I hπirred hπ hna hπnorm hTwo hTwoNorm j hj z
  dsimp only at hsum ⊢
  obtain ⟨φ, ψ, D, ρ, hφ, hψ, hD, hρ, hr⟩ := hsum
  refine ⟨φ, ψ, D, ρ, hφ, hψ, hD, hρ, ?_⟩
  intro r hr0 hrρ ι _ g h hg hgh hhg hgA hhA C hC0 hC hsep
  refine hr r hr0 hrρ g h hg hgh hhg hgA hhA ?_
  refine pairwise_disjoint_leftMul_images_of_separated hna g
    (fun i a b => (hball _).1 (hgA i a b)) _ _ _
    (image_closedBall_subset_closedBall D hC0 hC _ r) ?_
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using hsep

end LocalDensity.Odd.JordanBasis
