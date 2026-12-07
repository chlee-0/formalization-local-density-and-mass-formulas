import Mathlib.MeasureTheory.Group.Measure

namespace LocalDensityMass.Manuscript.Section08

open MeasureTheory MeasureTheory.Measure Set

variable {M W U : Type*}
  [AddGroup M] [TopologicalSpace M] [MeasurableSpace M]
  [AddGroup W] [TopologicalSpace W] [MeasurableSpace W]
  [AddGroup U] [TopologicalSpace U] [MeasurableSpace U]

/-- An assertion proved from any three normalized Haar measures follows
from their existence. The normal measure is sigma-finite. -/
theorem choFinal_apply_normalizedMeasures (sM : Set M) (sW : Set W) (sU : Set U)
    {P : Prop}
    (hexM : ∃ μ : Measure M, μ.IsAddHaarMeasure ∧ μ sM = 1)
    (hexW : ∃ μ : Measure W, μ.IsAddHaarMeasure ∧ SigmaFinite μ ∧ μ sW = 1)
    (hexU : ∃ μ : Measure U, μ.IsAddHaarMeasure ∧ SigmaFinite μ ∧ μ sU = 1)
    (h : ∀ (μM : Measure M) [μM.IsAddHaarMeasure]
      (μW : Measure W) [μW.IsAddHaarMeasure]
      (μU : Measure U) [μU.IsAddHaarMeasure] [SFinite μU],
      μM sM = 1 → μW sW = 1 → μU sU = 1 → P) : P := by
  obtain ⟨μM, hHaarM, hM⟩ := hexM
  obtain ⟨μW, hHaarW, _, hW⟩ := hexW
  obtain ⟨μU, hHaarU, hSigmaU, hU⟩ := hexU
  letI finalAssemblySigmaFinite : SigmaFinite μU := hSigmaU
  exact @h μM hHaarM μW hHaarW μU hHaarU inferInstance hM hW hU

end LocalDensityMass.Manuscript.Section08
