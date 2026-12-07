import LocalDensityMass.LocalDensity.Basic.NonarchimedeanBallHaar
import Mathlib.MeasureTheory.Measure.AEMeasurable

/-! The ambient pushforward of a local ultrametric chart is the restriction
of the Haar pushforward by its linear derivative. -/

open Metric Set MeasureTheory

namespace LocalDensity

variable {K E F : Type*} [NontriviallyNormedField K]
  [NormedAddCommGroup E] [NormedSpace K E] [CompleteSpace E]
  [IsUltrametricDist E] [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace K F] [mF : MeasurableSpace F] [bF : BorelSpace F]

/-- The additive Haar image of each sufficiently small ball is the linear
pushforward of Haar restricted to the exact translated derivative image. -/
theorem map_restrict_addHaar_strictDerivative
    (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    (f : E → F) (D : E ≃L[K] F) (a : E)
    (hf : HasStrictFDerivAt f D.toContinuousLinearMap a) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ r : ℝ, 0 ≤ r → r ≤ ρ →
      Measure.map f (μ.restrict (closedBall a r)) =
        (Measure.map D μ).restrict (D '' closedBall (D.symm (f a)) r) := by
  obtain ⟨ρ, hρ, hmap⟩ := map_restrict_addHaar_strictDerivative_symm μ f D a hf
  obtain ⟨σ, hσ, hd, _⟩ := strictDerivative_closedBall_comparison f D a hf
  refine ⟨min ρ σ, lt_min hρ hσ, fun r hr hradius => ?_⟩
  let N : E → E := fun x => D.symm (f x)
  have hsub : closedBall a r ⊆ closedBall a σ :=
    closedBall_subset_closedBall (hradius.trans (min_le_right _ _))
  have hcon : ContinuousOn N (closedBall a r) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (isometry_iff_dist_eq.mpr (fun (x y : closedBall a r) =>
      hd x (hsub x.property) y (hsub y.property))).continuous
  have hN : AEMeasurable N (μ.restrict (closedBall a r)) :=
    hcon.aemeasurable measurableSet_closedBall
  have hD : Measurable (D : E → F) := D.continuous.measurable
  have hcomp : (D : E → F) ∘ N = f := funext fun x => D.apply_symm_apply (f x)
  let C := closedBall (D.symm (f a)) r
  have himage : D '' C = D.symm ⁻¹' C := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa only [mem_preimage, D.symm_apply_apply] using hx
    · intro hy
      exact ⟨D.symm y, hy, D.apply_symm_apply y⟩
  have hC : MeasurableSet (D '' C) := by
    rw [himage]
    exact D.symm.continuous.measurable measurableSet_closedBall
  have hpre : D ⁻¹' (D '' C) = C := D.injective.preimage_image C
  calc
    Measure.map f (μ.restrict (closedBall a r)) =
        Measure.map D (Measure.map N (μ.restrict (closedBall a r))) := by
      rw [AEMeasurable.map_map_of_aemeasurable hD.aemeasurable hN, hcomp]
    _ = Measure.map D (μ.restrict C) := by
      rw [show Measure.map N (μ.restrict (closedBall a r)) = μ.restrict C from
        hmap r hr (hradius.trans (min_le_left _ _))]
    _ = (Measure.map D μ).restrict (D '' C) := by
      rw [Measure.restrict_map hD hC, hpre]

end LocalDensity
