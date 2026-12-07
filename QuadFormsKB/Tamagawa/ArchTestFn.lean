import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Null sets detected by averaging along lines -/

open MeasureTheory

noncomputable section

namespace QuadFormsKB.ArchTest

/-- **Line averaging.** Let $E$ be a real topological vector space with a translation-invariant s-finite measure $\mu$, $N \subseteq E$
measurable and $v \in E$. If every line $x + \mathbb R v$ meets $N$ in a Lebesgue-null set of parameters, then $\mu(N) = 0$:
$\mu(N) = \int_0^1\mu(N - tv)\,dt = \int_E\int_0^1\mathbf 1_N(x + tv)\,dt\,d\mu(x) = 0$ (Tonelli). -/
theorem measure_eq_zero_of_lines {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [SFinite μ] [μ.IsAddRightInvariant] {N : Set E} (hN : MeasurableSet N) (v : E)
    (h : ∀ x : E, volume {t : ℝ | x + t • v ∈ N} = 0) : μ N = 0 := by
  set ν : Measure ℝ := volume.restrict (Set.Icc 0 1)
  have hν : ν Set.univ = 1 := by simp [ν]
  have hcont : Continuous fun p : ℝ × E => p.2 + p.1 • v :=
    continuous_snd.add (continuous_fst.smul continuous_const)
  have hmeas : Measurable fun p : ℝ × E => N.indicator (1 : E → ENNReal) (p.2 + p.1 • v) :=
    (measurable_one.indicator hN).comp hcont.measurable
  have key : ∀ t : ℝ, μ N = ∫⁻ x, N.indicator 1 (x + t • v) ∂μ := by
    intro t
    have hpre : MeasurableSet ((fun x => x + t • v) ⁻¹' N) :=
      hN.preimage (continuous_id.add continuous_const).measurable
    rw [show (fun x => N.indicator (1 : E → ENNReal) (x + t • v)) =
        ((fun x => x + t • v) ⁻¹' N).indicator 1 from by
          ext x; rfl,
      lintegral_indicator_one hpre, measure_preimage_add_right]
  calc μ N = ∫⁻ _ : ℝ, μ N ∂ν := by rw [lintegral_const, hν, mul_one]
    _ = ∫⁻ t, ∫⁻ x, N.indicator 1 (x + t • v) ∂μ ∂ν := lintegral_congr fun t => key t
    _ = ∫⁻ x, ∫⁻ t, N.indicator 1 (x + t • v) ∂ν ∂μ :=
        lintegral_lintegral_swap hmeas.aemeasurable
    _ = ∫⁻ _ : E, 0 ∂μ := by
        refine lintegral_congr fun x => ?_
        have hpre : MeasurableSet {t : ℝ | x + t • v ∈ N} :=
          hN.preimage (continuous_const.add (continuous_id.smul continuous_const)).measurable
        rw [show (fun t : ℝ => N.indicator (1 : E → ENNReal) (x + t • v)) =
            {t : ℝ | x + t • v ∈ N}.indicator 1 from by
              ext t; simp only [Set.indicator, Set.mem_ofPred_eq, Pi.one_apply],
          lintegral_indicator_one hpre, Measure.restrict_apply hpre]
        exact measure_mono_null Set.inter_subset_left (h x)
    _ = 0 := lintegral_zero

end QuadFormsKB.ArchTest
