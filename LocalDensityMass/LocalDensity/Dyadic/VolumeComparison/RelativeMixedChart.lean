import LocalDensityMass.LocalDensity.Odd.GramIdentityChart
import LocalDensityMass.LocalDensity.Odd.GramTransverseProductTranslation
import LocalDensityMass.Lattice.GramCountStabilization

/-! Mixed coordinates for the Gram error in `eq:smooth-model-density`.
At a centre c the tangent entries are the strict lower part of
cᵀ S (X − c). The normal entries are the upper part of Xᵀ S X − S.
The chart uses the unscaled error and its strict derivative. -/

noncomputable section

open LocalDensity.GramMapDifferential
open LocalDensity.Odd.GramTransverseCoordinates
open scoped Matrix.Norms.Elementwise

namespace LocalDensityMass.Manuscript.Section08

local notation "Upper" => BasedLattice.GramUpperIndex

private def lowerUpperOrder (n : ℕ) : Lower n ⊕ Upper n ≃ Fin n × Fin n :=
  (Equiv.sumCongr (Equiv.refl (Lower n))
    (Equiv.subtypeEquivRight fun p => not_lt.symm)).trans
    (Equiv.sumCompl fun p : Fin n × Fin n => p.2 < p.1)

private def lowerOrder (n : ℕ) : Fin (orthogonalDimension n) ≃ Lower n := by
  classical
  have h := Fintype.card_congr (lowerUpperOrder n)
  rw [Fintype.card_sum, gramUpperIndex_card, Fintype.card_prod, Fintype.card_fin,
    gram_index_split] at h
  exact (Fintype.equivFinOfCardEq (by omega : Fintype.card (Lower n) = _)).symm

/-- The basis order used for the signed determinant in the mixed chart. -/
def relativeGramEntryOrder (n : ℕ) :
    Fin (orthogonalDimension n) ⊕ Upper n ≃ Fin n × Fin n :=
  (Equiv.sumCongr (lowerOrder n) (Equiv.refl (Upper n))).trans (lowerUpperOrder n)

section Field

variable {K : Type*} [NontriviallyNormedField K] [CompleteSpace K] [CharZero K] {n : ℕ}

local notation "M" => Matrix (Fin n) (Fin n) K
local notation "W" => (Fin (orthogonalDimension n) → K)
local notation "V" => (Upper n → K)

local instance relativeGramChartMatrixComplete : CompleteSpace M :=
  inferInstanceAs (CompleteSpace (Fin n → Fin n → K))

private def upperEntryProjection : M →L[K] V :=
  ContinuousLinearMap.pi fun q =>
    (ContinuousLinearMap.proj (R := K) (φ := fun _ : Fin n => K) q.val.2).comp
      (ContinuousLinearMap.proj (R := K) (φ := fun _ : Fin n => Fin n → K) q.val.1)

private def matrixLeftEquiv (B : M) (hB : IsUnit B.det) : M ≃L[K] M :=
  ContinuousLinearEquiv.ofBijective (gramTubeLeftMul B)
    (LinearMap.ker_eq_bot.mpr (show Function.Injective (gramTubeLeftMul B) from
      (show Function.LeftInverse (fun X => B⁻¹ * X) (gramTubeLeftMul B) from
        fun X => by
          simp only [gramTubeLeftMul_apply, ← mul_assoc, Matrix.nonsing_inv_mul B hB,
            one_mul]).injective))
    (LinearMap.range_eq_top.mpr (show Function.Surjective (gramTubeLeftMul B) from
      fun X => ⟨B⁻¹ * X, by
        simp only [gramTubeLeftMul_apply, ← mul_assoc, Matrix.mul_nonsing_inv B hB, one_mul]⟩))

private def reindexTangent :
    ((Lower n → K) × (Upper n → K)) ≃L[K] (W × V) := by
  let f : ((Lower n → K) × (Upper n → K)) →L[K] W × V :=
    (ContinuousLinearMap.pi fun i =>
      (ContinuousLinearMap.proj (R := K) (φ := fun _ : Lower n => K) (lowerOrder n i)).comp
        (ContinuousLinearMap.fst K (Lower n → K) (Upper n → K))).prod
      (ContinuousLinearMap.snd K (Lower n → K) (Upper n → K))
  let g (p : W × V) : (Lower n → K) × (Upper n → K) :=
    (fun i => p.1 ((lowerOrder n).symm i), p.2)
  have hl : Function.LeftInverse g f := by
    intro x
    apply Prod.ext
    · funext i
      change x.1 (lowerOrder n ((lowerOrder n).symm i)) = x.1 i
      rw [Equiv.apply_symm_apply]
    · rfl
  have hr : Function.RightInverse g f := by
    intro x
    apply Prod.ext
    · funext i
      change x.1 ((lowerOrder n).symm (lowerOrder n i)) = x.1 i
      rw [Equiv.symm_apply_apply]
    · rfl
  exact ContinuousLinearEquiv.ofBijective f
    (LinearMap.ker_eq_bot.mpr hl.injective) (LinearMap.range_eq_top.mpr hr.surjective)

/-- The invertible mixed derivative on the full ambient matrix space. -/
def relativeGramMixedDerivative (S c : M) (h : IsUnit (c.transpose * S).det) :
    M ≃L[K] W × V :=
  ((matrixLeftEquiv (c.transpose * S) h).trans
    (gramIdentityCoordinateLinearEquiv (fun _ : Fin n => (1 : K))
      (fun _ => one_ne_zero) two_ne_zero)).trans (reindexTangent (n := n))

private theorem mixedDerivative_normal (S c H : M) (h : IsUnit (c.transpose * S).det)
    (hS : S.IsSymm) :
    (relativeGramMixedDerivative S c h H).2 =
      fun p : Upper n => gramDerivative S c H p.val.1 p.val.2 := by
  have hSym :
      gramDerivative (Matrix.diagonal (fun _ : Fin n => (1 : K))) 1
        ((c.transpose * S) * H) = gramDerivative S c H := by
    rw [Matrix.diagonal_one]
    simp only [gramDerivative_apply, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_one, hS.eq, mul_one, one_mul, mul_assoc]
  funext p
  change gramDerivative (Matrix.diagonal (fun _ : Fin n => (1 : K))) 1
    ((c.transpose * S) * H) p.val.1 p.val.2 = gramDerivative S c H p.val.1 p.val.2
  exact congrArg (fun X : M => X p.val.1 p.val.2) hSym

/-- The mixed chart reads linear tangent entries through the centre and the
literal, unscaled upper Gram error. -/
def relativeGramMixed (S c : M) (h : IsUnit (c.transpose * S).det) (X : M) : W × V :=
  ((relativeGramMixedDerivative S c h (X - c)).1,
    fun p => (X.transpose * S * X - S) p.val.1 p.val.2)

/-- The centre is on the zero fibre. -/
theorem relativeGramMixed_center (S c : M) (h : IsUnit (c.transpose * S).det)
    (hc : c.transpose * S * c = S) : relativeGramMixed S c h c = 0 := by
  simp [relativeGramMixed, hc, Pi.zero_def]

/-- The strict derivative of the mixed coordinates is the invertible
derivative including the normal Gram-map differential. -/
theorem relativeGramMixed_strictDerivative (S c : M) (h : IsUnit (c.transpose * S).det)
    (hS : S.IsSymm) :
    HasStrictFDerivAt (relativeGramMixed S c h)
      (relativeGramMixedDerivative S c h).toContinuousLinearMap c := by
  let D := (relativeGramMixedDerivative S c h).toContinuousLinearMap
  let U : M →L[K] V := upperEntryProjection
  have hTan' : HasStrictFDerivAt (fun X : M => (D (X - c)).1)
      ((ContinuousLinearMap.fst K W V).comp D) c := by
    have hFun : (fun X : M => (D (X - c)).1) = fun X => (D X).1 - (D c).1 := by
      funext X
      rw [map_sub]
      rfl
    rw [hFun]
    exact (((ContinuousLinearMap.fst K W V).comp D).hasStrictFDerivAt (x := c)).sub_const
      (D c).1
  have hNor := U.hasStrictFDerivAt.comp c (hasStrictFDerivAt_gramError S c)
  have hD : ((ContinuousLinearMap.fst K W V).comp D).prod
      (U.comp (gramDerivative S c)) = D := by
    apply ContinuousLinearMap.ext
    intro H
    exact Prod.ext rfl (mixedDerivative_normal S c H h hS).symm
  change HasStrictFDerivAt (relativeGramMixed S c h) D c
  rw [← hD]
  exact hTan'.prodMk hNor

/-- Both chart coordinates are continuous in the field topology. -/
theorem relativeGramMixed_continuous (S c : M) (h : IsUnit (c.transpose * S).det) :
    Continuous (relativeGramMixed S c h) := by
  have he : Continuous (fun X : M => X.transpose * S * X - S) :=
    ((continuous_id.matrix_transpose.matrix_mul continuous_const).matrix_mul
      continuous_id).sub continuous_const
  exact ((relativeGramMixedDerivative S c h).continuous.comp
    (continuous_id.sub continuous_const)).fst.prodMk
      ((upperEntryProjection (K := K) (n := n)).continuous.comp he)

end Field
end LocalDensityMass.Manuscript.Section08
