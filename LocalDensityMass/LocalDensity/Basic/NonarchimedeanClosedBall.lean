import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.MetricSpace.Ultra.Basic

/-! The local ball comparison for a strict derivative over an ultrametric field. -/

open Set Metric
open scoped NNReal

namespace LocalDensity

variable {E : Type*} [NormedAddCommGroup E] [IsUltrametricDist E]

/-- A perturbation of the identity by a strict contraction preserves the
distance between any two points in its domain of control. -/
theorem dist_eq_of_lipschitzOnWith_sub_id {f : E → E} {s : Set E}
    {c : ℝ≥0} (hc : c < 1) (h : LipschitzOnWith c (fun x => f x - x) s)
    {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    dist (f x) (f y) = dist x y := by
  rcases eq_or_ne x y with rfl | hne
  · simp
  let z := f y + (x - y)
  have hzy : dist z (f y) = dist x y := by
    rw [dist_eq_norm, dist_eq_norm]
    congr 1
    dsimp [z]
    abel
  have hxz : dist (f x) z = dist (f x - x) (f y - y) := by
    rw [dist_eq_norm, dist_eq_norm]
    congr 1
    dsimp [z]
    abel
  have hlt : dist (f x) z < dist z (f y) := by
    rw [hxz, hzy]
    exact (h.dist_le_mul x hx y hy).trans_lt
      ((mul_lt_mul_of_pos_right (show (c : ℝ) < 1 from hc) (dist_pos.mpr hne)).trans_eq (one_mul _))
  calc
    dist (f x) (f y) = max (dist (f x) z) (dist z (f y)) :=
      IsUltrametricDist.dist_eq_max_of_dist_ne_dist (f x) z (f y) hlt.ne
    _ = dist x y := (max_eq_right hlt.le).trans hzy

/-- On a complete closed subball the image is the entire closed ball of the
same radius about the image of the center. -/
theorem bijOn_closedBall_of_lipschitzOnWith_sub_id [CompleteSpace E]
    {f : E → E} {s : Set E} {c : ℝ≥0}
    (hc : c < 1) (h : LipschitzOnWith c (fun x => f x - x) s)
    {x : E} {r : ℝ} (hr : 0 ≤ r) (hs : closedBall x r ⊆ s) :
    BijOn f (closedBall x r) (closedBall (f x) r) := by
  have hx : x ∈ closedBall x r := mem_closedBall_self hr
  refine ⟨?_, ?_, ?_⟩
  · intro u hu
    rw [mem_closedBall, dist_eq_of_lipschitzOnWith_sub_id hc h (hs hu) (hs hx)]
    exact hu
  · intro u hu v hv huv
    apply dist_eq_zero.mp
    rw [← dist_eq_of_lipschitzOnWith_sub_id hc h (hs hu) (hs hv), huv, dist_self]
  · intro y hy
    let step (u : E) := y - (f u - u)
    have hstep (u v : E) :
        dist (step u) (step v) = dist (f u - u) (f v - v) := by
      rw [dist_eq_norm, dist_eq_norm']
      congr 1
      dsimp [step]
      abel
    have hstepx : dist (step x) x = dist y (f x) := by
      rw [dist_eq_norm, dist_eq_norm]
      congr 1
      dsimp [step]
      abel
    have hsx : MapsTo step (closedBall x r) (closedBall x r) := by
      intro u hu
      have hmove := h.dist_le_mul u (hs hu) x (hs hx)
      rw [← hstep] at hmove
      have hcr : (c : ℝ) * dist u x ≤ r := by
        calc
          _ ≤ 1 * dist u x :=
            mul_le_mul_of_nonneg_right (show (c : ℝ) ≤ 1 from hc.le) dist_nonneg
          _ = dist u x := one_mul _
          _ ≤ r := hu
      exact (dist_triangle_max (step u) (step x) x).trans
        (max_le (hmove.trans hcr) (hstepx.trans_le hy))
    have hcontract : ContractingWith c (hsx.restrict step _ _) := by
      refine ⟨hc, LipschitzWith.of_dist_le_mul ?_⟩
      intro u v
      change dist (step (u : E)) (step (v : E)) ≤ (c : ℝ) * dist (u : E) (v : E)
      rw [hstep]
      exact h.dist_le_mul u (hs u.property) v (hs v.property)
    obtain ⟨u, hu, hfixed, _, _⟩ := ContractingWith.exists_fixedPoint'
      isClosed_closedBall.isComplete hsx hcontract hx (edist_ne_top x (step x))
    refine ⟨u, hu, ?_⟩
    change y - (f u - u) = u at hfixed
    apply Eq.symm
    apply sub_eq_zero.mp
    calc
      y - f u = (y - (f u - u)) - u := by abel
      _ = 0 := by rw [hfixed, sub_self]

variable {K F : Type*} [NontriviallyNormedField K] [NormedSpace K E]
  [NormedAddCommGroup F] [NormedSpace K F] [CompleteSpace E]

/-- After normalization by the inverse derivative, the map is an
isometry on a neighborhood and maps each contained closed ball onto the
full translated derivative ball. -/
theorem strictDerivative_closedBall_comparison
    (f : E → F) (D : E ≃L[K] F) (a : E)
    (hf : HasStrictFDerivAt f D.toContinuousLinearMap a) :
    ∃ ρ : ℝ, 0 < ρ ∧
      (∀ x ∈ closedBall a ρ, ∀ y ∈ closedBall a ρ,
        dist (D.symm (f x)) (D.symm (f y)) = dist x y) ∧
      ∀ x r, x ∈ closedBall a ρ → 0 ≤ r → r ≤ ρ →
        BijOn f (closedBall x r) (D '' closedBall (D.symm (f x)) r) := by
  let g (x : E) : E := D.symm (f x)
  have hcomp : D.symm.toContinuousLinearMap.comp D.toContinuousLinearMap =
      ContinuousLinearMap.id K E := by
    ext x
    exact D.symm_apply_apply x
  have hg : HasStrictFDerivAt g (ContinuousLinearMap.id K E) a := by
    change HasStrictFDerivAt (fun x => D.symm.toContinuousLinearMap (f x))
      (ContinuousLinearMap.id K E) a
    rw [← hcomp]
    exact D.symm.toContinuousLinearMap.hasStrictFDerivAt.comp a hf
  let c : ℝ≥0 := 1 / 2
  have hc : c < 1 := by norm_num [c]
  obtain ⟨s, hsn, hs⟩ := hg.approximates_deriv_on_nhds
    (c := c) (Or.inr (by norm_num [c]))
  have hsLip : LipschitzOnWith c (fun x => g x - x) s := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [dist_eq_norm, dist_eq_norm]
    have hEq : (g x - x) - (g y - y) = g x - g y - (x - y) := by abel
    rw [hEq]
    exact hs x hx y hy
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.mp hsn
  have hbase : closedBall a (δ / 2) ⊆ s := fun x hx =>
    hb (mem_ball.mpr ((mem_closedBall.mp hx).trans_lt (by linarith)))
  refine ⟨δ / 2, by positivity, ?_, ?_⟩
  · intro x hx y hy
    exact dist_eq_of_lipschitzOnWith_sub_id hc hsLip (hbase hx) (hbase hy)
  · intro x r hx hr hrρ
    have hsmall : closedBall x r ⊆ s := by
      intro y hy
      exact hbase ((dist_triangle_max y x a).trans (max_le (hy.trans hrρ) hx))
    have hbij := bijOn_closedBall_of_lipschitzOnWith_sub_id hc hsLip hr hsmall
    have hD : BijOn D (closedBall (g x) r) (D '' closedBall (g x) r) :=
      ⟨fun y hy => ⟨y, hy, rfl⟩, D.injective.injOn, surjOn_image _ _⟩
    simpa only [Function.comp_def, g, ContinuousLinearEquiv.apply_symm_apply] using hD.comp hbij

end LocalDensity
