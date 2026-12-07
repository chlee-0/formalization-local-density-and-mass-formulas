import Mathlib.MeasureTheory.Measure.Haar.Unique
import LocalDensityMass.LocalDensity.Basic.NonarchimedeanAmbientHaar

/-! Haar transport for an additive equivalence between normalized lattice coordinates. -/

open Set MeasureTheory
open scoped ENNReal NNReal

namespace LocalDensity

variable {E F : Type*}
  [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [MeasurableSpace E] [BorelSpace E]
  [AddCommGroup F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [MeasurableSpace F] [BorelSpace F] [LocallyCompactSpace F] [SecondCountableTopology F]

private theorem index_mul_measure_of_le
    (ν : Measure F) [ν.IsAddLeftInvariant] (U Q : AddSubgroup F)
    (hle : U ≤ Q) (hU : MeasurableSet (U : Set F)) (hQ : MeasurableSet (Q : Set F))
    [(U.addSubgroupOf Q).FiniteIndex] :
    (U.relIndex Q : ℝ≥0∞) * ν U = ν Q := by
  let νQ : Measure Q := ν.comap Q.subtype
  have hcoe : MeasurableEmbedding Q.subtype := MeasurableEmbedding.subtype_coe hQ
  letI : νQ.IsAddLeftInvariant := Measure.IsAddLeftInvariant.comap ν hcoe
  have hsub : MeasurableSet ((U.addSubgroupOf Q : AddSubgroup Q) : Set Q) := hcoe.measurable hU
  have himage : Q.subtype '' (U.addSubgroupOf Q : Set Q) = (U : Set F) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x, hle hx⟩, hx, rfl⟩
  have hfull : Q.subtype '' (univ : Set Q) = (Q : Set F) := by
    exact image_univ.trans Subtype.range_coe
  have h := (U.addSubgroupOf Q).index_mul_measure hsub νQ
  change (U.relIndex Q : ℝ≥0∞) * ν.comap Q.subtype
    (U.addSubgroupOf Q : Set Q) = ν.comap Q.subtype univ at h
  rwa [hcoe.comap_apply, hcoe.comap_apply, himage, hfull] at h

/-- When both Haar measures give their coordinate lattices mass one, the
pushforward has density equal to the index of the image lattice in the
target lattice. The index uses the image under the equivalence. -/
theorem map_addHaar_eq_smul_latticeIndex
    (e : E ≃ₜ+ F) (μ : Measure E) (ν : Measure F)
    [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure]
    (P : AddSubgroup E) (Q : AddSubgroup F) (hP : IsOpen (P : Set E))
    (hQ : IsOpen (Q : Set F)) (hle : P.map e.toAddEquiv.toAddMonoidHom ≤ Q)
    [((P.map e.toAddEquiv.toAddMonoidHom).addSubgroupOf Q).FiniteIndex]
    (hμ : μ P = 1) (hν : ν Q = 1) :
    μ.map e = ((P.map e.toAddEquiv.toAddMonoidHom).relIndex Q : ℝ≥0∞) • ν := by
  let U := P.map e.toAddEquiv.toAddMonoidHom
  have hset : (U : Set F) = e '' (P : Set E) := rfl
  have hopen : IsOpen (U : Set F) := by
    rw [hset]
    exact e.toHomeomorph.isOpenMap _ hP
  have hpre : e ⁻¹' (U : Set F) = (P : Set E) := by
    rw [hset, e.injective.preimage_image]
  have he : Measurable (e : E → F) := e.continuous.measurable
  have hmass : μ.map e U = 1 := by
    rw [Measure.map_apply he hopen.measurableSet, hpre, hμ]
  letI : (μ.map e).IsAddHaarMeasure := e.isAddHaarMeasure_map μ
  let a : ℝ≥0 := Measure.addHaarScalarFactor (μ.map e) ν
  have hcmp : μ.map e = a • ν := Measure.isAddLeftInvariant_eq_smul (μ.map e) ν
  have hscale : (a : ℝ≥0∞) * ν U = 1 := by
    rw [hcmp] at hmass
    exact hmass
  have hind : (U.relIndex Q : ℝ≥0∞) * ν U = 1 :=
    (index_mul_measure_of_le ν U Q hle hopen.measurableSet hQ.measurableSet).trans hν
  have ha : (a : ℝ≥0∞) = (U.relIndex Q : ℝ≥0∞) := by
    calc
      (a : ℝ≥0∞) = a * ((U.relIndex Q : ℝ≥0∞) * ν U) := by rw [hind, mul_one]
      _ = (U.relIndex Q : ℝ≥0∞) * ((a : ℝ≥0∞) * ν U) := by ac_rfl
      _ = (U.relIndex Q : ℝ≥0∞) := by rw [hscale, mul_one]
  rw [hcmp]
  change (a : ℝ≥0∞) • ν = (U.relIndex Q : ℝ≥0∞) • ν
  rw [ha]

section StrictDerivative

variable {K E F : Type*} [NontriviallyNormedField K]
  [NormedAddCommGroup E] [NormedSpace K E] [CompleteSpace E]
  [IsUltrametricDist E] [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace K F] [MeasurableSpace F] [BorelSpace F]
  [LocallyCompactSpace F] [SecondCountableTopology F]

/-- The local chart has density equal to the index of the derivative's
image of the source lattice in the target lattice. -/
theorem map_restrict_addHaar_strictDerivative_latticeIndex
    (μ : Measure E) (ν : Measure F) [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure]
    (f : E → F) (D : E ≃L[K] F) (a : E)
    (hf : HasStrictFDerivAt f D.toContinuousLinearMap a)
    (P : AddSubgroup E) (Q : AddSubgroup F)
    (hP : IsOpen (P : Set E)) (hQ : IsOpen (Q : Set F))
    (hle : P.map D.toContinuousAddEquiv.toAddEquiv.toAddMonoidHom ≤ Q)
    [((P.map D.toContinuousAddEquiv.toAddEquiv.toAddMonoidHom).addSubgroupOf Q).FiniteIndex]
    (hμ : μ P = 1) (hν : ν Q = 1) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ r : ℝ, 0 ≤ r → r ≤ ρ →
      Measure.map f (μ.restrict (Metric.closedBall a r)) =
        ((P.map D.toContinuousAddEquiv.toAddEquiv.toAddMonoidHom).relIndex Q : ℝ≥0∞) •
          ν.restrict (D '' Metric.closedBall (D.symm (f a)) r) := by
  have hlin : μ.map D =
      ((P.map D.toContinuousAddEquiv.toAddEquiv.toAddMonoidHom).relIndex Q : ℝ≥0∞) • ν :=
    map_addHaar_eq_smul_latticeIndex D.toContinuousAddEquiv μ ν P Q hP hQ hle hμ hν
  obtain ⟨ρ, hρ, hmap⟩ := map_restrict_addHaar_strictDerivative μ f D a hf
  refine ⟨ρ, hρ, fun r hr hrρ => ?_⟩
  rw [hmap r hr hrρ, hlin, Measure.restrict_smul]

end StrictDerivative

end LocalDensity
