import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Analyticity of individual matrix entries and inversion on the unit locus. -/

noncomputable section

set_option autoImplicit false

open Filter Metric Set
open scoped Topology Matrix.Norms.Elementwise NNReal

namespace LocalDensityMass.Manuscript.Section08

variable (K : Type*) [NontriviallyNormedField K] {n : ℕ}
local notation "MK" => Matrix (Fin n) (Fin n) K

theorem GramTubeSupport.matrixEntry_analyticAt (i k : Fin n) (X : MK) :
    AnalyticAt K (fun Z : MK => Z i k) X := by
  let row : MK →L[K] (Fin n → K) :=
    ContinuousLinearMap.proj (R := K) (φ := fun _ : Fin n => Fin n → K) i
  let entry : (Fin n → K) →L[K] K :=
    ContinuousLinearMap.proj (R := K) (φ := fun _ : Fin n => K) k
  exact (entry.comp row).analyticAt X

open GramTubeSupport

private theorem matrixDet_analyticAt {V : Type*} [NormedAddCommGroup V] [NormedSpace K V]
    (M : V → MK) (x : V) (h : ∀ i k, AnalyticAt K (fun z => M z i k) x) :
    AnalyticAt K (fun z => (M z).det) x := by
  simp only [Matrix.det_apply']
  refine Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul ?_
  exact Finset.analyticAt_fun_prod _ fun i _ => h (σ i) i

theorem GramTubeSupport.matrixInverse_analyticAt [CompleteSpace K] (X : MK) (hX : X.det ≠ 0) :
    AnalyticAt K (Inv.inv : MK → MK) X := by
  have hd := matrixDet_analyticAt K (fun Z => Z) X (fun i k => matrixEntry_analyticAt K i k X)
  have ha : AnalyticAt K (Matrix.adjugate : MK → MK) X := by
    apply analyticAt_pi_iff.mpr
    intro i
    apply analyticAt_pi_iff.mpr
    intro k
    simp only [Matrix.adjugate_apply]
    apply matrixDet_analyticAt
    intro a c
    by_cases h : a = k
    · subst a
      simpa only [Matrix.updateRow_self] using
        (analyticAt_const : AnalyticAt K (fun _ : MK => (Pi.single i 1 : Fin n → K) c) X)
    · simpa only [Matrix.updateRow_ne h] using matrixEntry_analyticAt K a c X
  have heq : (Inv.inv : MK → MK) = fun Z : MK => Z.det⁻¹ • Z.adjugate := by
    funext Z
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [heq]
  exact (hd.inv hX).smul ha

end LocalDensityMass.Manuscript.Section08
