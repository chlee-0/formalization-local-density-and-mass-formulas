import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.DyadicGramTubeIntegral
import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.DyadicGramTubeRelativeMeasure

/-! The Gram-tube product gives the relative-volume calculation in
`eq:bilinear-density-definition` and `eq:smooth-model-density`. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Matrix.Norms.Elementwise NNReal Topology

namespace LocalDensityMass.Manuscript.Section08

open FiniteExtension
open LocalDensity (dvrCoordinateLattice)
open LocalDensity.Odd.GramTransverseCoordinates (gramTubeTargetLattice integralTubeSet)

universe u

local instance instS08TubePrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
variable (K : Type u) [Field K] [Algebra ℚ_[2] K] [FiniteDimensional ℚ_[2] K]
local instance instS08TubeCharZero : CharZero K := charZero K
local instance instS08TubeNormedField : NontriviallyNormedField K := normedFieldStructure K
local instance instS08TubeUltrametric : IsUltrametricDist K := ultrametric K
local instance instS08TubeProper : ProperSpace K := proper K
local instance instS08TubeDVR : IsDiscreteValuationRing (Integers K) := (integer_facts K).2.1
local instance instS08TubeResidueFintype : Fintype (Residue K) := residueFintype K
local instance instS08TubeResidueCharTwo : CharP (Residue K) 2 := residue_charTwo K
local instance instS08TubeCompactIntegers : CompactSpace (Integers K) :=
  NormedDyadicField.integer_compact K

variable {n : ℕ} (L : BasedLattice (Integers K) K n)

local notation "A" => Integers K
local notation "D" => base K
local notation "M" => Matrix (Fin n) (Fin n) K
local notation "W" => (Fin (orthogonalDimension n) → K)
local notation "Upper" => BasedLattice.GramUpperIndex n
local notation "U" => (Upper → K)
local notation "G" => RelativeGramIsometryPoints K L

/-- The determinant valuation selected in the product construction. -/
def dyadicGramRelativeTubeValuation : ℕ :=
  (gramTube_inverseBound K L).choose

/-- The Gram-tube product homeomorphism in the relative-form
coordinates, with inverse bound from the determinant of the Gram matrix. -/
def dyadicGramRelativeTubeProduct (r : ℕ)
    (hr : dyadicGramRelativeTubeValuation K L + 2 * (base K).ramificationIndex + 1 ≤ r) :
    RelativeGramTubePoints K L r ≃ₜ (G × RelativeGramErrorPoints K (n := n) r) :=
  dyadicGramTubeProduct K L (b := dyadicGramRelativeTubeValuation K L) (r := r)
    hr (gramTube_inverseBound K L).choose_spec.2

/-- The second coordinate is the upper-entry Gram error used in the relative volume. -/
theorem dyadicGramRelativeTubeProduct_error
    (r : ℕ) (hr : dyadicGramRelativeTubeValuation K L + 2 * (base K).ramificationIndex + 1 ≤ r)
    (X : RelativeGramTubePoints K L r) (p : Upper) :
    (dyadicGramRelativeTubeProduct K L r hr X).2.val p =
      (X.val.transpose * L.gram * X.val - L.gram) p.val.1 p.val.2 := by
  unfold dyadicGramRelativeTubeProduct
  exact dyadicGramTubeProduct_error K L (b := dyadicGramRelativeTubeValuation K L) (r := r)
    hr (gramTube_inverseBound K L).choose_spec.2 X p

variable [MeasurableSpace (Matrix (Fin n) (Fin n) K)]
  [bM : BorelSpace (Matrix (Fin n) (Fin n) K)]
  [MeasurableSpace (Fin (orthogonalDimension n) → K)]
  [bW : BorelSpace (Fin (orthogonalDimension n) → K)]
  [MeasurableSpace (BasedLattice.GramUpperIndex n → K)]
  [bU : BorelSpace (BasedLattice.GramUpperIndex n → K)]
  [MeasurableSpace (RelativeGramIsometryPoints K L)]
  [bG : BorelSpace (RelativeGramIsometryPoints K L)]

include bM bW bU bG in
/-- The mixed-chart cover on the Gram-tube product gives the limit and
the half-normalized density for the same relative measure. -/
theorem dyadicGramTubeRelativeMeasure_of_product
    (μM : Measure M) [μM.IsAddHaarMeasure]
    (hM : μM (gramTubeTargetLattice n A : Set M) = 1)
    (μW : Measure W) [μW.IsAddHaarMeasure] (μU : Measure U) [μU.IsAddHaarMeasure] [SFinite μU]
    (hU : μU (dvrCoordinateLattice (ι := Upper) A : Set U) = 1)
    (μ : Measure G)
    (cover : DyadicGramRelativeChartCover K L (dyadicGramRelativeTubeValuation K L)
      (dyadicGramRelativeTubeProduct K L) μM μW μU μ) :
    Tendsto (fun r : ℕ => (Nat.card (Residue K) : ℝ) ^ (r * (n * (n + 1) / 2)) *
      (μM (integralTubeSet A L.gram (base K).uniformizer r)).toReal) atTop (𝓝 (μ univ).toReal) ∧
    HasLocalDensity D L ((1 / 2 : ℝ) * (μ univ).toReal) :=
  dyadicGramTubeRelativeMeasure K L μM hM μW μU hU μ
    (dyadicGramRelativeTubeValuation K L) (gramTube_inverseBound K L).choose_spec.1
    (dyadicGramRelativeTubeProduct K L) (dyadicGramRelativeTubeProduct_error K L) cover

end LocalDensityMass.Manuscript.Section08
