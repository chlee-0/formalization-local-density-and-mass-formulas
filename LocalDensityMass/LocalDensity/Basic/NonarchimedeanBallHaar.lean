import LocalDensityMass.LocalDensity.Basic.NonarchimedeanClosedBall
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Topology.MetricSpace.ProperSpace

/-! Restricted additive Haar on the exact ultrametric balls of a local chart. -/

open Metric Set TopologicalSpace MeasureTheory
open scoped ENNReal

namespace LocalDensity

variable {E : Type*} [NormedAddCommGroup E] [IsUltrametricDist E] [ProperSpace E]
  [MeasurableSpace E] [BorelSpace E]

private theorem measure_centered_inter (μ : Measure E) [Measure.IsAddLeftInvariant μ]
    (a b : E) (r t : ℝ) :
    μ (ball a t ∩ closedBall a r) = μ (ball b t ∩ closedBall b r) := by
  let c := b - a
  have hc : c + a = b := sub_add_cancel b a
  have hd (x : E) : dist (c + x) b = dist x a := by
    rw [dist_eq_norm, dist_eq_norm]
    congr 1
    calc
      c + x - b = c + x - (c + a) := by rw [hc]
      _ = x - a := by abel
  have he : (fun x => c + x) ⁻¹' (ball b t ∩ closedBall b r) =
      ball a t ∩ closedBall a r := by
    ext x
    simp only [mem_preimage, mem_inter_iff, mem_ball, mem_closedBall, hd]
  rw [← he, measure_preimage_add]

/-- An isometry with full image a closed ball preserves the ambient additive
Haar restrictions on the two balls. The map need only be continuous on the
source ball, as is the case for the local analytic chart. -/
theorem map_restrict_addHaar_of_isometry_closedBall
    (μ : Measure E) [Measure.IsAddHaarMeasure μ] (f : E → E)
    (a b : E) (r : ℝ)
    (hf : BijOn f (closedBall a r) (closedBall b r))
    (hd : ∀ x ∈ closedBall a r, ∀ y ∈ closedBall a r, dist (f x) (f y) = dist x y) :
    Measure.map f (μ.restrict (closedBall a r)) = μ.restrict (closedBall b r) := by
  let C : Set (Set E) := range (fun p : E × ℝ => ball p.1 p.2)
  have hbasis : IsTopologicalBasis C := by
    apply isTopologicalBasis_of_isOpen_of_nhds
    · rintro _ ⟨⟨x,t⟩, rfl⟩
      exact isOpen_ball
    · intro x u hxu hu
      obtain ⟨t, ht, hsub⟩ := Metric.isOpen_iff.mp hu x hxu
      exact ⟨ball x t, ⟨(x,t), rfl⟩, mem_ball_self ht, hsub⟩
  have hpi : IsPiSystem C := by
    rintro _ ⟨⟨x,s⟩, rfl⟩ _ ⟨⟨y,t⟩, rfl⟩ h
    rcases IsUltrametricDist.ball_subset_trichotomy x y s t with hxy | hyx | hdis
    · exact ⟨(x,s), (inter_eq_left.mpr hxy).symm⟩
    · exact ⟨(y,t), (inter_eq_right.mpr hyx).symm⟩
    · exact (h.ne_empty (disjoint_iff_inter_eq_empty.mp hdis)).elim
  have hcon : ContinuousOn f (closedBall a r) := by
    rw [continuousOn_iff_continuous_restrict]
    have hIso : Isometry ((closedBall a r).restrict f) := isometry_iff_dist_eq.mpr
      (fun x y => hd x x.property y y.property)
    exact hIso.continuous
  have hm : AEMeasurable f (μ.restrict (closedBall a r)) :=
    hcon.aemeasurable measurableSet_closedBall
  let : IsFiniteMeasure (μ.restrict (closedBall b r)) :=
    isFiniteMeasure_restrict.mpr (isCompact_closedBall b r).measure_ne_top
  symm
  apply ext_of_generate_finite C (BorelSpace.measurable_eq.trans hbasis.borel_eq_generateFrom) hpi
  · rintro _ ⟨⟨y,t⟩, rfl⟩
    rw [Measure.map_apply_of_aemeasurable hm measurableSet_ball,
      Measure.restrict_apply measurableSet_ball,
      Measure.restrict_apply' measurableSet_closedBall]
    by_cases hn : (ball y t ∩ closedBall b r).Nonempty
    · obtain ⟨w, hw, hwb⟩ := hn
      obtain ⟨x, hxa, hfx⟩ := hf.2.2 hwb
      have htarget : ball y t ∩ closedBall b r = ball w t ∩ closedBall w r := by
        rw [IsUltrametricDist.ball_eq_of_mem hw, IsUltrametricDist.closedBall_eq_of_mem hwb]
      have hsrc : f ⁻¹' ball y t ∩ closedBall a r = ball x t ∩ closedBall x r := by
        rw [IsUltrametricDist.ball_eq_of_mem hw]
        ext v
        simp only [mem_inter_iff, mem_preimage, mem_ball]
        constructor
        · rintro ⟨hv, hvA⟩
          exact ⟨by rwa [← hfx, hd v hvA x hxa] at hv,
            IsUltrametricDist.closedBall_eq_of_mem hxa ▸ hvA⟩
        · rintro ⟨hv, hvX⟩
          have hvA := (IsUltrametricDist.closedBall_eq_of_mem hxa).symm ▸ hvX
          exact ⟨by rwa [← hfx, hd v hvA x hxa], hvA⟩
      rw [htarget, hsrc, measure_centered_inter μ x w r t]
    · rw [Set.not_nonempty_iff_eq_empty.mp hn]
      have hempty : f ⁻¹' ball y t ∩ closedBall a r = ∅ := by
        apply Set.not_nonempty_iff_eq_empty.mp
        rintro ⟨x, hx, hxa⟩
        exact hn ⟨f x, hx, hf.1 hxa⟩
      rw [hempty]
  · rw [Measure.map_apply_of_aemeasurable hm MeasurableSet.univ, preimage_univ]
    simp only [Measure.restrict_apply_univ]
    have ht : (fun x => (a-b) + x) ⁻¹' closedBall a r = closedBall b r := by
      ext x
      simp only [mem_preimage, mem_closedBall, dist_eq_norm]
      have he : a - b + x - a = x - b := by abel
      rw [he]
    rw [← ht, measure_preimage_add]

variable {K F : Type*} [NontriviallyNormedField K] [NormedSpace K E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace K F]

/-- In inverse-derivative coordinates, a strictly differentiable chart
with invertible derivative pushes restricted additive Haar onto the full
same-radius target ball. -/
theorem map_restrict_addHaar_strictDerivative_symm
    (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    (f : E → F) (D : E ≃L[K] F) (a : E)
    (hf : HasStrictFDerivAt f D.toContinuousLinearMap a) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ r : ℝ, 0 ≤ r → r ≤ ρ →
      Measure.map (fun x => D.symm (f x)) (μ.restrict (closedBall a r)) =
        μ.restrict (closedBall (D.symm (f a)) r) := by
  obtain ⟨ρ, hρ, hd, hball⟩ := strictDerivative_closedBall_comparison f D a hf
  refine ⟨ρ, hρ, fun r hr hrρ => ?_⟩
  have hB : closedBall a r ⊆ closedBall a ρ := closedBall_subset_closedBall hrρ
  have h := hball a r (mem_closedBall_self hρ.le) hr hrρ
  apply map_restrict_addHaar_of_isometry_closedBall μ _ _ _ _
  · refine ⟨?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨y, hy, hxy⟩ := h.1 hx
      change D.symm (f x) ∈ closedBall (D.symm (f a)) r
      rw [← hxy, D.symm_apply_apply]
      exact hy
    · intro x hx y hy hxy
      exact h.2.1 hx hy (D.symm.injective hxy)
    · intro y hy
      obtain ⟨x, hx, hxy⟩ := h.2.2 ⟨y, hy, rfl⟩
      refine ⟨x, hx, ?_⟩
      change D.symm (f x) = y
      rw [hxy, D.symm_apply_apply]
  · exact fun x hx y hy => hd x (hB hx) y (hB hy)

end LocalDensity
