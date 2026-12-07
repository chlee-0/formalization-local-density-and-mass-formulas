import LocalDensityMass.LocalDensity.Odd.GanYuDensityFormula
import LocalDensityMass.LocalDensity.Odd.GramTransverseProductDVRHaar
import LocalDensityMass.LocalDensity.Odd.GramTransverseScaleOrder

/-! The Gram-error marginal on the scale-sorted Jordan basis.
The Haar factor is `q ^ J.Nodd`, the exponent of the odd Gan–Yu formula. -/

noncomputable section

open LocalDensityMass Metric Set MeasureTheory
open scoped Matrix.Norms.Elementwise BigOperators ENNReal

namespace LocalDensity.Odd.JordanBasis

open GramTransverseCoordinates

section Exponent

variable {A F : Type*} [CommRing A] [IsDomain A] [Field F]
  [Algebra A F] [IsFractionRing A F] {n : ℕ}
  {L : BasedLattice A F n} {π : A} (J : JordanBasis L π)

/-- The upper row-scale sum in the sorted basis is the odd Gan–Yu exponent. -/
theorem sortedUpperRowScaleSum_eq_Nodd :
    (∑ p : Upper n, J.scale (Tuple.sort J.scale p.val.1)) = J.Nodd :=
  J.sortedUpperRowScaleSum_eq_groupedMinimum.trans J.admissibleDefectLowerScale_sum_eq_Nodd

end Exponent

variable {K : Type*} [NontriviallyNormedField K] [CompleteSpace K] [ProperSpace K] {n : ℕ}

local notation "M" => Matrix (Fin n) (Fin n) K
local notation "W" => Lower n → K
local notation "V" => Upper n → K

private theorem norm_unit_eq_one (A : Subring K) (hball : ∀ x : K, x ∈ A ↔ ‖x‖ ≤ 1)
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

variable [mW : MeasurableSpace (Lower n → K)] [bW : @BorelSpace (Lower n → K) _ mW]
  [mV : MeasurableSpace (Upper n → K)] [bV : @BorelSpace (Upper n → K) _ mV]

set_option maxHeartbeats 800000 in
/-- Gan–Yu chart on the lattice: in its scale-sorted Jordan basis,
the ambient Gram error near an integral isometry pushes restricted
matrix Haar to `q ^ J.Nodd` times the lower-ball mass times the upper Haar
restricted to the `π ^ j` image of the upper ball. The Gram is the matrix of `L.h` in the sorted basis, mapped into `K`. -/
theorem sortedGramTube_productAtIsometry_gramErrorDVRHaar_Nodd
    [mM : MeasurableSpace M] [bM : @BorelSpace M _ mM]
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
    (j : ℕ) (hj : ∀ i, J.scale i < j) (z : Upper n → A)
    (g : M) (hgA : ∀ a b, g a b ∈ A)
    (hg : g.transpose *
        (LinearMap.BilinForm.toMatrix (J.basis.reindex (Tuple.sort J.scale).symm) L.h).map
          (fun x : A => (x : K)) * g =
      (LinearMap.BilinForm.toMatrix (J.basis.reindex (Tuple.sort J.scale).symm) L.h).map
          (fun x : A => (x : K))) :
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
      φ 0 = g ∧ ψ a.2 = incl z ∧ HasStrictFDerivAt f D.toContinuousLinearMap a ∧
      0 < ρ ∧ ∀ r : ℝ, 0 ≤ r → r ≤ ρ →
        (∀ p ∈ closedBall a r, gramError (f p) = dilation p.2) ∧
        Measure.map gramError (ν.restrict (D '' closedBall (D.symm (f a)) r)) =
          (((q ^ J.Nodd : ℕ) : ℝ≥0∞) * μL (closedBall 0 r)) •
            μV.restrict (dilation '' closedBall a.2 r) := by
  have hG0 : LinearMap.BilinForm.toMatrix (J.basis.reindex (Tuple.sort J.scale).symm) L.h =
      Matrix.diagonal (fun i => π ^ J.scale (Tuple.sort J.scale i) *
        (J.unit (Tuple.sort J.scale i) : A)) :=
    J.gram_in_sorted_scale_basis
  have hGram : (LinearMap.BilinForm.toMatrix
      (J.basis.reindex (Tuple.sort J.scale).symm) L.h).map (fun x : A => (x : K)) =
      Matrix.diagonal (fun i => (π : K) ^ J.scale (Tuple.sort J.scale i) *
        ((J.unit (Tuple.sort J.scale i) : A) : K)) := by
    rw [hG0]
    ext a b
    by_cases hab : a = b
    · subst hab
      simp only [Matrix.map_apply, Matrix.diagonal_apply_eq, Subring.coe_mul, Subring.coe_pow]
    · simp only [Matrix.map_apply, Matrix.diagonal_apply_ne _ hab, Subring.coe_zero]
  have hNodd := J.sortedUpperRowScaleSum_eq_Nodd
  have h := integralGramTube_productAtIsometry_gramErrorDVRHaar (mM := mM) (bM := bM)
    A hA hball μL μV ν hL hV hν I π hπirred hπ hna hπnorm hTwo hTwoNorm
    (fun a => J.scale (Tuple.sort J.scale a)) (Tuple.monotone_sort J.scale)
    (fun a => J.unit (Tuple.sort J.scale a)) (fun a => norm_unit_eq_one A hball _)
    j (fun a => hj (Tuple.sort J.scale a)) z g hgA (by simpa only [hGram] using hg)
  dsimp only at h ⊢
  rw [hGram]
  rw [hNodd] at h
  exact h

end LocalDensity.Odd.JordanBasis
