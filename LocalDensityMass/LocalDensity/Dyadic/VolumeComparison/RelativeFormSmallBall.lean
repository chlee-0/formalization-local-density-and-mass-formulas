import LocalDensityMass.LocalDensity.Basic.NonarchimedeanClosedBall
import Mathlib.Analysis.SpecificLimits.Basic

noncomputable section

namespace LocalDensityMass.Manuscript.Section08

open Set Metric Filter
open scoped Topology

variable {F E H : Type*} [NontriviallyNormedField F]
  [NormedAddCommGroup E] [NormedSpace F E] [IsUltrametricDist E] [CompleteSpace E]
  [MetricSpace H]

/-- A small ball of uniformizer-power radius simultaneously controls the
physical matrix and realizes the image of the invertible strict derivative. -/
theorem choFinal_small_parameter_ball (q : F) (hq : ‖q‖ < 1)
    (f : E → H) (φ : E → E) (e : E ≃L[F] E) (r : ℝ) (hr : 0 < r)
    (hf : ContinuousAt f 0) (hφ : HasStrictFDerivAt φ e.toContinuousLinearMap 0)
    (hφ0 : φ 0 = 0) :
    ∃ a : ℕ, (∀ w ∈ closedBall (0 : E) ‖q ^ a‖, dist (f w) (f 0) ≤ r) ∧
      φ '' closedBall 0 ‖q ^ a‖ = e '' closedBall 0 ‖q ^ a‖ := by
  obtain ⟨ρ, hρ, _, hBij⟩ := LocalDensity.strictDerivative_closedBall_comparison φ e 0 hφ
  obtain ⟨ε, hε, hNear⟩ := Metric.continuousAt_iff.mp hf r hr
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq
  obtain ⟨a, ha⟩ := eventually_atTop.mp
    (hpow.eventually (gt_mem_nhds (lt_min hρ hε)))
  have haρ : ‖q ^ a‖ ≤ ρ := by rw [norm_pow]; exact ((ha a le_rfl).trans_le (min_le_left _ _)).le
  have haε : ‖q ^ a‖ < ε := by rw [norm_pow]; exact (ha a le_rfl).trans_le (min_le_right _ _)
  refine ⟨a, fun w hw => (hNear (show dist w 0 < ε from hw.trans_lt haε)).le, ?_⟩
  have h := hBij 0 ‖q ^ a‖ (mem_closedBall_self hρ.le) (norm_nonneg _) haρ
  rw [hφ0, map_zero] at h
  exact h.image_eq

end LocalDensityMass.Manuscript.Section08
