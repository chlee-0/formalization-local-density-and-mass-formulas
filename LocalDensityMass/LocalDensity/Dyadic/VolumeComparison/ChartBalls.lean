import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.ChartNormalization
import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.AmbientLawGram

/-! Ambient Haar transport on balls for the corrected mixed Gram chart. -/

noncomputable section

open Metric MeasureTheory Set
open scoped ENNReal Matrix.Norms.Elementwise

namespace LocalDensityMass.Manuscript.Section08

open FiniteExtension
open LocalDensity (dvrCoordinateLattice)
open LocalDensity.Odd.GramTransverseCoordinates (gramTubeTargetLattice)

local instance ballPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
variable (K : Type*) [Field K] [Algebra ℚ_[2] K] [FiniteDimensional ℚ_[2] K]

attribute [local instance] LocalDensityMass.FiniteExtension.normedFieldStructure
local instance ballCharZero : CharZero K := FiniteExtension.charZero K
local instance ballComplete : CompleteSpace K := complete_field K
local instance ballUltra : IsUltrametricDist K := ultrametric K
local instance ballProper : ProperSpace K := proper K
local instance ballDVR : IsDiscreteValuationRing (Integers K) :=
  (integer_facts K).2.1
local instance ballResidueFintype : Fintype (Residue K) := residueFintype K

variable {n : ℕ} (L : BasedLattice (Integers K) K n)

local notation "A" => Integers K
local notation "M" => Matrix (Fin n) (Fin n) K
local notation "W" => (Fin (orthogonalDimension n) → K)
local notation "U" => (BasedLattice.GramUpperIndex n → K)
local notation "G" => RelativeGramIsometryPoints K L
local notation "J" => RingHom.mapMatrix (m := Fin n) (Subring.subtype A)
local notation "S" => J L.gram
local notation "centreAt[" g "]" => choRelativeCoverCentre K L g
local notation "derivativeAt[" g "]" => chartDerivative K L g
local notation "mixedAt[" g "]" => chartMixed K L g
local notation "ballAt[" g ", " t "]" => closedBall centreAt[g] t

variable [mM : MeasurableSpace (Matrix (Fin n) (Fin n) K)]
  [mW : MeasurableSpace (Fin (orthogonalDimension n) → K)]
  [mU : MeasurableSpace (BasedLattice.GramUpperIndex n → K)]

/-- The closed-ball laws in Cho, Theorem 3.25, with the zero-slice weight
expressed in the basis of the uncorrected derivative. -/
structure ChartBallLaws
    (μM : @Measure M mM) (μW : @Measure W mW) (μU : @Measure U mU)
    (g : G) (r : ℝ) : Prop where
  strict_derivative : HasStrictFDerivAt mixedAt[g] derivativeAt[g].toContinuousLinearMap centreAt[g]
  centred : mixedAt[g] centreAt[g] = 0
  ambient_law : Measure.map mixedAt[g] (μM.restrict ballAt[g, r]) =
    (Measure.map derivativeAt[g] μM).restrict (derivativeAt[g] '' closedBall 0 r)
  linear_law : Measure.map derivativeAt[g] μM =
    (distribHaarChar K (relativeGramMixedCoefficient (choRelativeCoverDerivative K L g)) : ℝ≥0∞) •
      (μW.prod μU)
  ambient_measurable : AEMeasurable mixedAt[g] (μM.restrict ballAt[g, r])
  ambient_integral : ballAt[g, r] ⊆ (gramTubeTargetLattice n A : Set M)
  ambient_normal : ∀ X ∈ ballAt[g, r], (mixedAt[g] X).2 =
    fun p => (X.transpose * S * X - S) p.val.1 p.val.2
  rectangle_inside : ∃ depth : ℕ, ∀ s ≥ depth,
    relativeGramTangentSlice (choRelativeCoverDerivative K L g) r ×ˢ
      relativeGramErrorBall K (n := n) s ⊆ derivativeAt[g] '' closedBall 0 r

/-- Supply the ambient Haar laws for the corrected chart at each isometry. -/
theorem chartBallLaws_exists
    [BorelSpace M] [BorelSpace W] [BorelSpace U]
    (μM : Measure M) [μM.IsAddHaarMeasure] (μW : Measure W) [μW.IsAddHaarMeasure]
    (μU : Measure U) [μU.IsAddHaarMeasure]
    (hM : μM (gramTubeTargetLattice n A : Set M) = 1)
    (hW : μW (dvrCoordinateLattice (ι := Fin (orthogonalDimension n)) A : Set W) = 1)
    (hU : μU (dvrCoordinateLattice (ι := BasedLattice.GramUpperIndex n) A : Set U) = 1)
    (g : G) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ r : ℝ, 0 < r → r ≤ ρ →
      ChartBallLaws K L μM μW μU g r := by
  let D := derivativeAt[g]
  let t := chartTangent K L g
  have hJet := chartDerivative_eq_jet K L g
  obtain ⟨hStrict, hZero, hLinear, ρ, hρ, hBall⟩ :=
    gram_ambientFields K L g t t t.hasStrictFDerivAt
      D hJet (relativeGramEntryOrder n) (relativeGramMixedCoefficient D)
      (relativeGramMixedCoefficient_eq D) μM μW μU hM hW hU
  refine ⟨ρ, hρ, fun r hr hle => ?_⟩
  obtain ⟨hInt, hNormal, _, hMeas, hMap, hRect⟩ := hBall r hr hle
  refine ⟨hStrict, hZero, hMap, ?_, hMeas, hInt, hNormal, ?_⟩
  · rw [← chartDerivative_coefficient K L g]
    exact hLinear
  · rw [← chartDerivative_slice K L g]
    exact hRect _ (fun _ hw => hw)

end LocalDensityMass.Manuscript.Section08
