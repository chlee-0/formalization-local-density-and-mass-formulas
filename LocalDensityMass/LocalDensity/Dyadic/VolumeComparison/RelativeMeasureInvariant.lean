import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.RelativeMeasureProjection
import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.GramMeasureInvariance

/-! For the volume-form comparison in Cho, Theorem 3.25, integral left
multiplication preserves ambient Haar and leaves the Gram error unchanged.
Transport through the equivariant Gram-tube product proves left invariance
of the common relative measure. -/

noncomputable section

namespace LocalDensityMass.Manuscript.Section08

open FiniteExtension MeasureTheory Set
open scoped ENNReal Matrix.Norms.Elementwise
open LocalDensity (dvrCoordinateLattice)
open LocalDensity.Odd.GramTransverseCoordinates (gramTubeTargetLattice)

universe u

local instance choRelativeInvariantPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
variable (K : Type u) [Field K] [Algebra ℚ_[2] K] [FiniteDimensional ℚ_[2] K]
local instance choRelativeInvariantCharZero : CharZero K := charZero K
local instance choRelativeInvariantNormed : NontriviallyNormedField K := normedFieldStructure K
local instance choRelativeInvariantUltra : IsUltrametricDist K := ultrametric K
local instance choRelativeInvariantProper : ProperSpace K := proper K
local instance choRelativeInvariantDVR : IsDiscreteValuationRing (Integers K) := (integer_facts K).2.1
local instance choRelativeInvariantResidueFintype : Fintype (Residue K) := residueFintype K
local instance choRelativeInvariantResidueCharTwo : CharP (Residue K) 2 := residue_charTwo K
local instance choRelativeInvariantAdicComplete :
    IsAdicComplete (IsLocalRing.maximalIdeal (Integers K)) (Integers K) := integer_isAdicComplete K

variable {n : ℕ} (L : BasedLattice (Integers K) K n)

local notation "A" => Integers K
local notation "D" => base K
local notation "X" => (L.wholeRhoFibreRing D →ₐ[A] A)
local notation "G" => RelativeGramIsometryPoints K L
local notation "T" r => RelativeGramTubePoints K L r
local notation "M" => Matrix (Fin n) (Fin n) K
local notation "W" => (Fin (orthogonalDimension n) → K)
local notation "Upper" => BasedLattice.GramUpperIndex n
local notation "U" => (Upper → K)

local instance choRelativeInvariantMeasurable : MeasurableSpace X := choIntegralBorel L D

variable [MeasurableSpace (Matrix (Fin n) (Fin n) K)]
  [BorelSpace (Matrix (Fin n) (Fin n) K)]
  [MeasurableSpace (Fin (orthogonalDimension n) → K)]
  [MeasurableSpace (BasedLattice.GramUpperIndex n → K)]
  [BorelSpace (BasedLattice.GramUpperIndex n → K)]
  [MeasurableSpace (RelativeGramIsometryPoints K L)]
  [BorelSpace (RelativeGramIsometryPoints K L)]

/-- Left invariance of the relative-form measure on the smooth integral model.
Measurable zero-slice recovery and pointwise recovery compatibility
on the same tube identify its normalized projection with the
relative measure. Integral left multiplication then preserves this measure. -/
theorem relativeMeasure_leftInvariant
    (m : ℕ) (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
    (μM : Measure M) [μM.IsAddHaarMeasure]
    (hM : μM (gramTubeTargetLattice n A : Set M) = 1)
    (μW : Measure W) (μU : Measure U) [μU.IsAddHaarMeasure] [SFinite μU]
    (hU : μU (dvrCoordinateLattice (ι := Upper) A : Set U) = 1)
    (μ : Measure G)
    (cover : DyadicGramRelativeChartCover K L (dyadicGramRelativeTubeValuation K L)
      (dyadicGramRelativeTubeProduct K L) μM μW μU μ)
    (r : ℕ) (hr : dyadicGramRelativeTubeValuation K L + 2 * (base K).ramificationIndex + 1 ≤ r)
    (hrC : cover.depth ≤ r)
    (recover : Fin cover.size → W → G) (hMeas : ∀ i, Measurable (recover i))
    (hRecover : ∀ i g, g ∈ cover.pieces i → recover i (cover.coordinates i g) = g)
    (hTube : ∀ i (x : T r), (dyadicGramRelativeTubeProduct K L r hr x).1 ∈ cover.pieces i →
      recover i ((cover.mixed i (gramTubeInclusion K L r x)).1) =
        (dyadicGramRelativeTubeProduct K L r hr x).1) :
    ∀ g : X, MeasurePreserving (L.densityStageLeftEquiv D m hm A g)
      (gramRelativeMeasure K L m hm μ) (gramRelativeMeasure K L m hm μ) := by
  exact of_inputs_gramRelativeMeasure_leftInvariant K L m hm μM hM r hr μ
    (relativeMeasure_eq_projection K L cover hU r hr hrC recover hMeas hRecover hTube)

end LocalDensityMass.Manuscript.Section08
