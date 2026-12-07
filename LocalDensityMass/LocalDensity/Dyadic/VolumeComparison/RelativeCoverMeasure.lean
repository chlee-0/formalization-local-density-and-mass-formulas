import Mathlib.MeasureTheory.Measure.Restrict

/-! The relative measure on the zero fibre in `eq:smooth-model-density`.
The tangent factor uses the determinant coefficient of the same mixed chart. -/

noncomputable section

open Function MeasureTheory Set
open scoped ENNReal

namespace LocalDensityMass.Manuscript.Section08

variable {G W ι : Type*} [MeasurableSpace G] [MeasurableSpace W]

private def chartContribution (piece : Set G) (image : Set W)
    (e : piece ≃ᵐ image) (ν : Measure W) : Measure G :=
  Measure.map (fun x : image => (e.symm x).val)
    (ν.comap (Subtype.val : image → W))

private theorem chartContribution_apply (piece : Set G) (image : Set W)
    (e : piece ≃ᵐ image) (ν : Measure W) {s : Set G} (hs : MeasurableSet s) :
    chartContribution piece image e ν s =
      (ν.comap (Subtype.val : image → W)) ((fun x : image => (e.symm x).val) ⁻¹' s) := by
  exact Measure.map_apply (measurable_subtype_coe.comp e.symm.measurable) hs

private theorem chartContribution_inter_piece (piece : Set G) (image : Set W)
    (e : piece ≃ᵐ image) (ν : Measure W) (hp : MeasurableSet piece)
    {s : Set G} (hs : MeasurableSet s) :
    chartContribution piece image e ν (s ∩ piece) = chartContribution piece image e ν s := by
  rw [chartContribution_apply piece image e ν (hs.inter hp),
    chartContribution_apply piece image e ν hs]
  have he : (fun x : image => (e.symm x).val) ⁻¹' (s ∩ piece) =
      (fun x : image => (e.symm x).val) ⁻¹' s :=
    Set.ext fun x => and_iff_left (e.symm x).property
  rw [he]

private theorem chartContribution_inter_disjoint (piece p' : Set G) (image : Set W)
    (e : piece ≃ᵐ image) (ν : Measure W) (hp' : MeasurableSet p')
    {s : Set G} (hs : MeasurableSet s) (hd : Disjoint piece p') :
    chartContribution piece image e ν (s ∩ p') = 0 := by
  rw [chartContribution_apply piece image e ν (hs.inter hp')]
  have he : (fun x : image => (e.symm x).val) ⁻¹' (s ∩ p') = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun x hx => Set.disjoint_left.mp hd (e.symm x).property hx.2
  rw [he, measure_empty]

private theorem chartContribution_map (piece : Set G) (image : Set W)
    (e : piece ≃ᵐ image) (ν : Measure W) (hi : MeasurableSet image)
    (coord : G → W) (hm : Measurable coord) (hc : ∀ x : piece, coord x.val = (e x).val) :
    Measure.map coord (chartContribution piece image e ν) = ν.restrict image := by
  let inverse : image → G := fun x => (e.symm x).val
  have hInverse : Measurable inverse := measurable_subtype_coe.comp e.symm.measurable
  have he : coord ∘ inverse = Subtype.val := by
    funext x
    exact (hc (e.symm x)).trans (congrArg Subtype.val (e.apply_symm_apply x))
  change Measure.map coord (Measure.map inverse (ν.comap Subtype.val)) = ν.restrict image
  rw [Measure.map_map hm hInverse, he, (MeasurableEmbedding.subtype_coe hi).map_comap,
    Subtype.range_coe]

/-- The relative measure is a sum of the inverse-chart pushforwards of
tangent Haar restricted to each slice and weighted by its relative coefficient. -/
def choRelativeCoverMeasure (piece : ι → Set G) (image : ι → Set W)
    (e : ∀ i, piece i ≃ᵐ image i) (μW : Measure W) (c : ι → ℝ≥0∞) : Measure G :=
  Measure.sum fun i => chartContribution (piece i) (image i) (e i) (c i • μW)

/-- Glue the densities prescribed on disjoint charts into a single measure.
The same measure restricts to the prescribed local density on every piece. -/
theorem relativeGramZeroFibre_measure [Fintype ι]
    (piece : ι → Set G) (image : ι → Set W)
    (hp : ∀ i, MeasurableSet (piece i)) (hi : ∀ i, MeasurableSet (image i))
    (hd : Pairwise (Disjoint on piece)) (coord : ι → G → W)
    (hm : ∀ i, Measurable (coord i))
    (e : ∀ i, piece i ≃ᵐ image i)
    (hc : ∀ i (x : piece i), coord i x.val = (e i x).val)
    (μW : Measure W) (c : ι → ℝ≥0∞) :
    ∀ i, Measure.map (coord i) ((choRelativeCoverMeasure piece image e μW c).restrict (piece i)) =
      c i • μW.restrict (image i) := by
  classical
  intro i
  let ν (i : ι) := chartContribution (piece i) (image i) (e i) (c i • μW)
  change Measure.map (coord i) ((Measure.sum ν).restrict (piece i)) = _
  have hRestr : (Measure.sum ν).restrict (piece i) = ν i := by
    ext s hs
    rw [Measure.restrict_apply hs, Measure.sum_apply ν (hs.inter (hp i))]
    have hzero (j : ι) (hj : j ≠ i) : ν j (s ∩ piece i) = 0 :=
      chartContribution_inter_disjoint (piece j) (piece i) (image j)
        (e j) (c j • μW) (hp i) hs (hd hj)
    rw [tsum_eq_single i hzero]
    exact chartContribution_inter_piece (piece i) (image i) (e i) (c i • μW) (hp i) hs
  rw [hRestr]
  change Measure.map (coord i) (chartContribution (piece i) (image i) (e i) (c i • μW)) =
    c i • μW.restrict (image i)
  rw [chartContribution_map (piece i) (image i) (e i) (c i • μW) (hi i)
    (coord i) (hm i) (hc i), Measure.restrict_smul]

end LocalDensityMass.Manuscript.Section08
