import LocalDensityMass.LocalDensity.Dyadic.CoframeColumns
import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.DyadicGramTubeRelativeMeasure
import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.CylinderLinearWeight
import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.CylinderScalarWeight

/-! Recovery and relative determinant transport on one whole Cho cylinder.
The Haar weight comes from the invariant top-form evaluation. See Cho,
Theorem 3.25, and the manuscript's volume comparison. -/

noncomputable section

namespace LocalDensityMass.Manuscript.Section08

open MeasureTheory MeasureTheory.Measure Function Set Metric TopologicalSpace
open scoped ENNReal NNReal Matrix.Norms.Elementwise

open FiniteExtension

universe u

local instance choCylinderWeightPrime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
variable (K : Type u) [Field K] [Algebra ℚ_[2] K] [FiniteDimensional ℚ_[2] K]
local instance choCylinderWeightCharZero : CharZero K := charZero K
local instance choCylinderWeightNormed : NontriviallyNormedField K := normedFieldStructure K
local instance choCylinderWeightUltra : IsUltrametricDist K := ultrametric K
local instance choCylinderWeightProper : ProperSpace K := proper K
local instance choCylinderWeightDVR : IsDiscreteValuationRing (Integers K) := (integer_facts K).2.1
local instance choCylinderWeightFintype : Fintype (Residue K) := residueFintype K
local instance choCylinderWeightCharTwo : CharP (Residue K) 2 := residue_charTwo K
local instance choCylinderWeightCompact : CompactSpace (Integers K) := NormedDyadicField.integer_compact K
local instance choCylinderWeightComplete :
    IsAdicComplete (IsLocalRing.maximalIdeal (Integers K)) (Integers K) := integer_isAdicComplete K

variable {n : ℕ} (L : BasedLattice (Integers K) K n)
  (m : ℕ) (hm : L.geometricDilatationStage_identityDefect (base K) 0 ≤ m)

local notation "A" => Integers K
local notation "D" => base K
local notation "d" => orthogonalDimension n
local notation "W" => (Fin d → K)
local notation "U" => (BasedLattice.GramUpperIndex n → K)
local notation "M" => Matrix (Fin n) (Fin n) K
local notation "G" => RelativeGramIsometryPoints K L
local notation "T" => gramStableTangent K L
local notation "B₁" => closedBall (0 : W) 1

variable [MeasurableSpace (RelativeGramIsometryPoints K L)] [BorelSpace (RelativeGramIsometryPoints K L)]
  [MeasurableSpace (Matrix (Fin n) (Fin n) K)]
  [MeasurableSpace (BasedLattice.GramUpperIndex n → K)]
  [MeasurableSpace (Fin (orthogonalDimension n) → K)] [BorelSpace (Fin (orthogonalDimension n) → K)]

/-- The normalization of the tangent coordinate lattice in the cover is
exactly normalization on the integral unit ball of the chart. -/
theorem gramCylinder_unitBall_measure
    {μM : Measure M} {μW : Measure W} {μU : Measure U} {μ : Measure G}
    {b : ℕ} {E : ∀ r : ℕ, b + 2 * DyadicBase.ramificationIndex D + 1 ≤ r →
      RelativeGramTubePoints K L r ≃ₜ (G × RelativeGramErrorPoints K (n := n) r)}
    (cover : DyadicGramRelativeChartCover K L b E μM μW μU μ) :
    μW B₁ = 1 := by
  have he : (LocalDensity.dvrCoordinateLattice (ι := Fin d) A : Set W) = B₁ := by
    ext w
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    constructor
    · rintro ⟨z, _, rfl⟩ j
      exact (NormedDyadicField.integer_mem_iff K _).mp (z j).property
    · intro hw
      exact ⟨fun j => ⟨w j, (NormedDyadicField.integer_mem_iff K _).mpr (hw j)⟩, trivial, rfl⟩
  rw [← he]
  exact cover.tangent_normalized

/-- The remaining cover-side determinant comparison is an equality of first-jet scalars (up to sign), not a cylinder mass or a count formula.
It implies the precise scalar normalization from the integral coframe. -/
theorem gramCylinder_normalization
    {μM : Measure M} (μW : Measure W) [μW.IsAddHaarMeasure] {μU : Measure U} {μ : Measure G}
    {b : ℕ} {E : ∀ r : ℕ, b + 2 * DyadicBase.ramificationIndex D + 1 ≤ r →
      RelativeGramTubePoints K L r ≃ₜ (G × RelativeGramErrorPoints K (n := n) r)}
    (cover : DyadicGramRelativeChartCover K L b E μM μW μU μ)
    (i : Fin cover.size) (k : ℕ)
    (e : W ≃L[K] W) (basis : Module.Basis (Fin d) A T)
    (hDet_of_upstream : ((cover.relative_coefficient i : K) * LinearMap.det e.toLinearEquiv.toLinearMap) ^ 2 =
      (gramRelativeCoefficient K L m hm
        (fun j => gramCoframeScale L D (k + 1) (basis j))) ^ 2) :
    (distribHaarChar K (cover.relative_coefficient i) : ℝ≥0∞) * μW (e '' B₁) =
      (((Nat.card (Residue K) : ℝ≥0) ^ L.physicalLatticeExponent D : ℝ≥0) : ℝ≥0∞) *
        ENNReal.ofReal (((Nat.card (Residue K) : ℝ) ^ ((k + 1) * d))⁻¹) := by
  let u₀ := Units.mk0 (LinearMap.det e.toLinearEquiv.toLinearMap) e.toLinearEquiv.isUnit_det'.ne_zero
  rw [choCylinder_linearImage_weight μW (gramCylinder_unitBall_measure K L cover) e,
    ← ENNReal.coe_mul, ← map_mul]
  have he := gramCylinder_weight_of_sq K (cover.relative_coefficient i * u₀)
    (gramRelativeCoefficient K L m hm
      (fun j => gramCoframeScale L D (k + 1) (basis j))) hDet_of_upstream
  rw [← he]
  exact gramCoframe_relativeWeight_scaledBasis K L m hm (k + 1) basis

end LocalDensityMass.Manuscript.Section08
