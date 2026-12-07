import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Topology.MetricSpace.ProperSpace

noncomputable section

namespace LocalDensityMass.Manuscript.Section08

open MeasureTheory MeasureTheory.Measure Set Metric TopologicalSpace
open scoped Topology

variable (P : Type*) [NormedAddCommGroup P] [ProperSpace P]

/-- Normalize additive Haar on the compact field unit ball. -/
def choFinal_unitBall : PositiveCompacts P :=
  ⟨⟨closedBall 0 1, isCompact_closedBall _ _⟩,
    ⟨0, mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds _ zero_lt_one)⟩⟩

variable [MeasurableSpace P] [BorelSpace P]

/-- A proper normed additive group has Haar measure normalized on the
compact unit ball. -/
theorem choFinal_exists_unitBallHaar :
    ∃ μ : Measure P, μ.IsAddHaarMeasure ∧ μ (closedBall 0 1) = 1 := by
  let c := choFinal_unitBall P
  exact ⟨addHaarMeasure c, Measure.isAddHaarMeasure_addHaarMeasure c,
    addHaarMeasure_self (K₀ := c)⟩

/-- A set identified with the compact unit ball has normalized Haar mass. -/
theorem choFinal_exists_setHaar (s : Set P) (hs : s = closedBall 0 1) :
    ∃ μ : Measure P, μ.IsAddHaarMeasure ∧ μ s = 1 := by
  rw [hs]
  exact choFinal_exists_unitBallHaar P

/-- In a proper normed additive group this normalization is sigma-finite. -/
theorem choFinal_exists_setHaar_sigmaFinite (s : Set P) (hs : s = closedBall 0 1) :
    ∃ μ : Measure P, μ.IsAddHaarMeasure ∧ SigmaFinite μ ∧ μ s = 1 := by
  obtain ⟨μ, hHaar, hMass⟩ := choFinal_exists_setHaar P s hs
  letI finalSetHaar : μ.IsAddHaarMeasure := hHaar
  exact ⟨μ, hHaar, Measure.IsAddHaarMeasure.sigmaFinite μ, hMass⟩

end LocalDensityMass.Manuscript.Section08
