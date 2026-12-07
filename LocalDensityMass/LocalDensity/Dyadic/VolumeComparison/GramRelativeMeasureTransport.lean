import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.GramBorelComparison
import Mathlib.MeasureTheory.Measure.WithDensity

/-! Transport of the relative form in `eq:smooth-model-density`. -/

noncomputable section

namespace LocalDensityMass.Manuscript.Section08

open FiniteExtension MeasureTheory Set
open scoped ENNReal Matrix.Norms.Elementwise

universe u

local instance gramTransportPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
variable (K : Type u) [Field K] [Algebra ℚ_[2] K] [FiniteDimensional ℚ_[2] K]
local instance gramTransportCharZero : CharZero K := charZero K
local instance gramTransportNormedField : NontriviallyNormedField K := normedFieldStructure K
local instance gramTransportUltrametric : IsUltrametricDist K := ultrametric K
local instance gramTransportProper : ProperSpace K := proper K
local instance gramTransportDVR : IsDiscreteValuationRing (Integers K) := (integer_facts K).2.1
local instance gramTransportResidueFintype : Fintype (Residue K) := residueFintype K
local instance gramTransportResidueCharTwo : CharP (Residue K) 2 := residue_charTwo K
local instance gramTransportAdicComplete : IsAdicComplete (IsLocalRing.maximalIdeal (Integers K)) (Integers K) :=
  integer_isAdicComplete K

variable {n : ℕ} (L : BasedLattice (Integers K) K n)

local notation "A" => Integers K
local notation "D" => base K
local notation "C" => L.wholeRhoFibreRing D
local notation "X" => (C →ₐ[A] A)
local notation "Q" k => (C →ₐ[A] CongruenceRing (DyadicBase.uniformizer D) (k + 1))
local notation "G" => RelativeGramIsometryPoints K L
local notation "W" => (Fin (orthogonalDimension n) → K)
local notation "U" => (BasedLattice.GramUpperIndex n → K)
local notation "M" => Matrix (Fin n) (Fin n) K

local instance gramTransportMeasurable : MeasurableSpace X := choIntegralBorel L D

variable [MeasurableSpace (RelativeGramIsometryPoints K L)] [BorelSpace (RelativeGramIsometryPoints K L)] (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect (base K) 0 ≤ m)

/-- The relative-form measure transported to the whole Cho Borel space. -/
def gramRelativeMeasure (μ : Measure G) : Measure X :=
  Measure.map (gramMeasurableEquiv K L m hm) μ

/-- The Borel point comparison preserves the total mass of the relative-form measure. -/
theorem gramRelativeMeasure_univ (μ : Measure G) :
    gramRelativeMeasure K L m hm μ univ = μ univ := by
  rw [gramRelativeMeasure, (gramMeasurableEquiv K L m hm).map_apply, preimage_univ]

/-- The Gram-count limit uses the pushforward of the relative-form
measure to the whole Cho point space. -/
theorem gramRelativeMeasure_hasLocalDensity (μ : Measure G)
    (hGram : HasLocalDensity D L ((1 / 2 : ℝ) * (μ univ).toReal)) :
    HasLocalDensity D L ((1 / 2 : ℝ) * (gramRelativeMeasure K L m hm μ univ).toReal) := by
  rwa [gramRelativeMeasure_univ]

variable [MeasurableSpace (Matrix (Fin n) (Fin n) K)] [MeasurableSpace (Fin (orthogonalDimension n) → K)]
  [MeasurableSpace (BasedLattice.GramUpperIndex n → K)]

/-- Transfer the relative-form chart law to the shared cylinder. The chart
identifications give its preimage, the Cho chart parameter, and the
weighted coordinate measure in that parameter. -/
theorem gramRelativeMeasure_restrict
    {μM : Measure M} {μW : Measure W} {μU : Measure U} {μ : Measure G} {b : ℕ}
    {E : ∀ r : ℕ, b + 2 * DyadicBase.ramificationIndex D + 1 ≤ r →
      RelativeGramTubePoints K L r ≃ₜ (G × RelativeGramErrorPoints K (n := n) r)}
    (cover : DyadicGramRelativeChartCover K L b E μM μW μU μ)
    (i : Fin cover.size) (k : ℕ) (p : Q k)
    {V : Type*} [MeasurableSpace V]
    (chart : V ≃ {x : X // gramReduction L D k x = p})
    (recover : W → V) (hRecover : Measurable recover)
    (hMeas : Measurable (fun z => (chart z).val))
    (hPiece : (gramMeasurableEquiv K L m hm) ⁻¹'
      {x : X | gramReduction L D k x = p} = cover.pieces i)
    (hChart : ∀ g ∈ cover.pieces i,
      (chart (recover (cover.coordinates i g))).val = gramMeasurableEquiv K L m hm g)
    (ν : Measure V)
    (hWeight : Measure.map recover
      ((distribHaarChar K (cover.relative_coefficient i) : ℝ≥0∞) •
        μW.restrict (cover.tangent_image i)) = ν) :
    (gramRelativeMeasure K L m hm μ).restrict
      {x : X | gramReduction L D k x = p} = Measure.map (fun z => (chart z).val) ν := by
  let e := gramMeasurableEquiv K L m hm
  let param : V → X := fun z => (chart z).val
  let coord := cover.coordinates i
  have hAgree : (e : G → X) =ᵐ[μ.restrict (cover.pieces i)] (param ∘ recover) ∘ coord :=
    (ae_restrict_mem (cover.pieces_measurable i)).mono fun g hg => (hChart g hg).symm
  calc
    _ = Measure.map e (μ.restrict (cover.pieces i)) := by
      rw [gramRelativeMeasure, Measure.restrict_map e.measurable
        (gramCylinder_measurable K L k p), hPiece]
    _ = Measure.map ((param ∘ recover) ∘ coord) (μ.restrict (cover.pieces i)) :=
      Measure.map_congr hAgree
    _ = Measure.map param ν := by
      rw [← Measure.map_map (hMeas.comp hRecover) (cover.coordinates_measurable i),
        cover.relative_law i, ← Measure.map_map hMeas hRecover, hWeight]

end LocalDensityMass.Manuscript.Section08
