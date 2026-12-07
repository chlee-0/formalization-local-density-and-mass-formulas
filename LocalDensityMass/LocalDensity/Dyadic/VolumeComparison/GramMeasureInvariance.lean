import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.GramRelativeMeasureTransport
import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.GramStageBorelTranslation
import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.GramTubeInvariance

/-! Finiteness and left invariance in the comparison of
`eq:smooth-model-density`. Translate the normalized ambient Haar
measure on the integral Gram tube and project it to the whole Cho
Borel space. -/

noncomputable section

namespace LocalDensityMass.Manuscript.Section08

open FiniteExtension MeasureTheory Set
open scoped ENNReal Matrix.Norms.Elementwise
open LocalDensity.Odd.GramTransverseCoordinates
  (gramTubeTargetLattice)

universe u

local instance gramInvariancePrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
variable (K : Type u) [Field K] [Algebra ℚ_[2] K] [FiniteDimensional ℚ_[2] K]
local instance gramInvarianceCharZero : CharZero K := charZero K
local instance gramInvarianceNormed : NontriviallyNormedField K := normedFieldStructure K
local instance gramInvarianceUltra : IsUltrametricDist K := ultrametric K
local instance gramInvarianceProper : ProperSpace K := proper K
local instance gramInvarianceDVR : IsDiscreteValuationRing (Integers K) := (integer_facts K).2.1
local instance gramInvarianceResidueFintype : Fintype (Residue K) := residueFintype K
local instance gramInvarianceResidueCharTwo : CharP (Residue K) 2 := residue_charTwo K
local instance gramInvarianceAdicComplete :
    IsAdicComplete (IsLocalRing.maximalIdeal (Integers K)) (Integers K) := integer_isAdicComplete K

variable {n : ℕ} (L : BasedLattice (Integers K) K n)

local notation "A" => Integers K
local notation "D" => base K
local notation "X" => (L.wholeRhoFibreRing D →ₐ[A] A)
local notation "G" => RelativeGramIsometryPoints K L
local notation "M" => Matrix (Fin n) (Fin n) K

local instance gramInvarianceMeasurable : MeasurableSpace X := choIntegralBorel L D

private theorem gramStageLeft_transport {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
    (e : α ≃ᵐ β) {f : α → α} (g : β → β)
    (hf : MeasurePreserving f μ μ) (h : g ∘ e = e ∘ f) :
    MeasurePreserving g (Measure.map e μ) (Measure.map e μ) := by
  have hg_eq : g = e ∘ f ∘ e.symm := by
    funext x
    have hx := congrFun h (e.symm x)
    simpa only [Function.comp_apply, e.apply_symm_apply] using hx
  have hg : Measurable g := by
    rw [hg_eq]
    exact e.measurable.comp (hf.measurable.comp e.symm.measurable)
  refine ⟨hg, ?_⟩
  rw [Measure.map_map hg e.measurable, h, ← Measure.map_map e.measurable hf.measurable, hf.map_eq]

variable [MeasurableSpace (RelativeGramIsometryPoints K L)]
  [BorelSpace (RelativeGramIsometryPoints K L)]

/-- The left-invariance input of the Gram–Cho comparison for the projected tube measure. -/
theorem gramTubePushforward_measurePreserving
    (m : ℕ) (hm : L.geometricDilatationStage_identityDefect (base K) 0 ≤ m)
    [MeasurableSpace M] [BorelSpace M]
    (μM : Measure M) [μM.IsAddHaarMeasure]
    (hM : μM (gramTubeTargetLattice n A : Set M) = 1)
    (r : ℕ) (hr : dyadicGramRelativeTubeValuation K L + 2 * (base K).ramificationIndex + 1 ≤ r)
    (g : X) :
    MeasurePreserving (L.densityStageLeftEquiv D m hm A g)
      (gramRelativeMeasure K L m hm (gramTubeRelativeMeasure K L μM r hr))
      (gramRelativeMeasure K L m hm (gramTubeRelativeMeasure K L μM r hr)) := by
  let e : G ≃ᵐ X := gramMeasurableEquiv K L m hm
  let p := relativeGramNaivePointEquiv L (e.symm g)
  let f : G ≃ G := gramGramLeftEquiv K L p
  let ν : Measure G := gramTubeRelativeMeasure K L μM r hr
  change MeasurePreserving _ (Measure.map e ν) (Measure.map e ν)
  have hf : MeasurePreserving f ν ν :=
    gramTubeRelativeMeasure_measurePreserving K L μM hM r hr p
  exact gramStageLeft_transport e _ hf (funext (gramStageLeft_commutes K L m hm g))

/-- Supply the exact left-invariance input for a relative measure presented
by a separate construction, once that construction identifies its measure
with the normalized projection from the tube. -/
theorem of_inputs_gramRelativeMeasure_leftInvariant
    (m : ℕ) (hm : L.geometricDilatationStage_identityDefect (base K) 0 ≤ m)
    [MeasurableSpace M] [BorelSpace M]
    (μM : Measure M) [μM.IsAddHaarMeasure]
    (hM : μM (gramTubeTargetLattice n A : Set M) = 1)
    (r : ℕ) (hr : dyadicGramRelativeTubeValuation K L + 2 * (base K).ramificationIndex + 1 ≤ r)
    (μ : Measure G) (hProjection : μ = gramTubeRelativeMeasure K L μM r hr) :
    ∀ g : X, MeasurePreserving (L.densityStageLeftEquiv D m hm A g)
      (gramRelativeMeasure K L m hm μ) (gramRelativeMeasure K L m hm μ) := by
  rw [hProjection]
  exact gramTubePushforward_measurePreserving K L m hm μM hM r hr

end LocalDensityMass.Manuscript.Section08
