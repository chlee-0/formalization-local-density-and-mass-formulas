import LocalDensityMass.LocalDensity.Basic.NonarchimedeanAmbientHaar

/-! The full closed-ball change of variables used in the Cho volume comparison. -/

open Function MeasureTheory Metric Set
open scoped NNReal

namespace LocalDensityMass.Manuscript.Section08

variable {K E F : Type*} [NontriviallyNormedField K]
  [NormedAddCommGroup E] [NormedSpace K E] [IsUltrametricDist E] [ProperSpace E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace K F] [MeasurableSpace F] [BorelSpace F]

/-- The inverse-derivative error is a strict contraction on the given ball.
The chart takes the full ball onto the linear image and transports restricted
Haar by the same linear map. -/
theorem choAmbient_lipschitz
    (μ : Measure E) [μ.IsAddHaarMeasure] (f : E → F) (D : E ≃L[K] F)
    (a : E) (r : ℝ) (hr : 0 ≤ r) (hf : f a = 0)
    {c : ℝ≥0} (hc : c < 1)
    (hsmall : LipschitzOnWith c (fun x => D.symm (f x) - x) (closedBall a r)) :
    BijOn f (closedBall a r) (D '' closedBall 0 r) ∧
    AEMeasurable f (μ.restrict (closedBall a r)) ∧
    Measure.map f (μ.restrict (closedBall a r)) =
      (Measure.map D μ).restrict (D '' closedBall 0 r) := by
  let g : E → E := fun x => D.symm (f x)
  have hg0 : g a = 0 := by simp [g, hf]
  have hbij : BijOn g (closedBall a r) (closedBall 0 r) := by
    rw [← hg0]
    exact LocalDensity.bijOn_closedBall_of_lipschitzOnWith_sub_id hc hsmall hr Subset.rfl
  have hdist (x : E) (hx : x ∈ closedBall a r) (y : E) (hy : y ∈ closedBall a r) :
      dist (g x) (g y) = dist x y :=
    LocalDensity.dist_eq_of_lipschitzOnWith_sub_id hc hsmall hx hy
  have hmk : ContinuousOn g (closedBall a r) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (isometry_iff_dist_eq.mpr (fun (x y : closedBall a r) =>
      hdist x x.property y y.property)).continuous
  have hm := hmk.aemeasurable (μ := μ) measurableSet_closedBall
  have hcomp : (D : E → F) ∘ g = f := funext fun x => D.apply_symm_apply (f x)
  have hD : BijOn D (closedBall 0 r) (D '' closedBall 0 r) :=
    ⟨fun y hy => ⟨y, hy, rfl⟩, D.injective.injOn, surjOn_image _ _⟩
  have himage : D '' closedBall 0 r = D.symm ⁻¹' closedBall 0 r :=
    D.image_eq_preimage_symm _
  have hIm : MeasurableSet (D '' closedBall 0 r) := by
    rw [himage]
    exact D.symm.continuous.measurable measurableSet_closedBall
  refine ⟨hcomp ▸ hD.comp hbij, hcomp ▸ D.continuous.measurable.comp_aemeasurable hm, ?_⟩
  rw [← hcomp, ← AEMeasurable.map_map_of_aemeasurable D.continuous.measurable.aemeasurable hm,
    LocalDensity.map_restrict_addHaar_of_isometry_closedBall μ g a 0 r hbij hdist,
    Measure.restrict_map D.continuous.measurable hIm,
    D.injective.preimage_image]

/-- A strict derivative supplies a positive uniform radius for the same
full-ball transport. -/
theorem choAmbient_strict
    (μ : Measure E) [μ.IsAddHaarMeasure] (f : E → F) (D : E ≃L[K] F) (a : E)
    (hf : HasStrictFDerivAt f D.toContinuousLinearMap a) (hz : f a = 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ r : ℝ, 0 ≤ r → r ≤ ρ →
      BijOn f (closedBall a r) (D '' closedBall 0 r) ∧
      AEMeasurable f (μ.restrict (closedBall a r)) ∧
      Measure.map f (μ.restrict (closedBall a r)) =
        (Measure.map D μ).restrict (D '' closedBall 0 r) := by
  obtain ⟨ρ, hρ, hdist, hbij⟩ := LocalDensity.strictDerivative_closedBall_comparison f D a hf
  obtain ⟨σ, hσ, hmap⟩ := LocalDensity.map_restrict_addHaar_strictDerivative μ f D a hf
  have hz' : D.symm (f a) = 0 := by rw [hz, map_zero]
  refine ⟨min ρ σ, lt_min hρ hσ, fun r hr hsmall => ?_⟩
  have hrρ := hsmall.trans (min_le_left ρ σ)
  have hrσ := hsmall.trans (min_le_right ρ σ)
  have hsub : closedBall a r ⊆ closedBall a ρ := closedBall_subset_closedBall hrρ
  have hg : ContinuousOn (fun x => D.symm (f x)) (closedBall a r) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (isometry_iff_dist_eq.mpr (fun (x y : closedBall a r) =>
      hdist x (hsub x.property) y (hsub y.property))).continuous
  have hfcont : ContinuousOn f (closedBall a r) := by
    simpa only [Function.comp_def, D.apply_symm_apply] using D.continuous.comp_continuousOn hg
  exact ⟨hz' ▸ hbij a r (mem_closedBall_self hρ.le) hr hrρ,
    hfcont.aemeasurable measurableSet_closedBall, hz' ▸ hmap r hr hrσ⟩

end LocalDensityMass.Manuscript.Section08
