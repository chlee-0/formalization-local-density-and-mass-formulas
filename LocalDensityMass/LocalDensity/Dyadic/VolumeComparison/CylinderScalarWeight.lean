import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.GramPhysicalComparison

/-! Recovery and relative determinant transport on one whole Cho cylinder.
The Haar weight comes from the invariant top-form evaluation. See Cho,
Theorem 3.25, and the manuscript's volume comparison. -/

noncomputable section

namespace LocalDensityMass.Manuscript.Section08

open MeasureTheory MeasureTheory.Measure Function Set Metric TopologicalSpace
open scoped ENNReal NNReal

open FiniteExtension

universe u

local instance choCylinderScalarWeightPrime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
variable (K : Type u) [Field K] [Algebra ℚ_[2] K] [FiniteDimensional ℚ_[2] K]
local instance choCylinderScalarWeightCharZero : CharZero K := charZero K
local instance choCylinderScalarWeightNormed : NontriviallyNormedField K := normedFieldStructure K
local instance choCylinderScalarWeightProper : ProperSpace K := proper K

/-- Orientation-sign-independent scalar Haar modulus, on the base field used by the Gram determinant weight. -/
theorem gramCylinder_weight_of_sq (u₀ : Kˣ) (v : K)
    (h : (u₀ : K) ^ 2 = v ^ 2) :
    gramDeterminantWeight K v = (distribHaarChar K u₀ : ℝ≥0∞) := by
  have hv : v ≠ 0 := by
    intro hz
    exact (pow_ne_zero 2 u₀.ne_zero) (by simpa [hz] using h)
  let u₁ := Units.mk0 v hv
  have he : u₀ ^ 2 = u₁ ^ 2 := by
    apply Units.ext
    simp only [Units.val_pow_eq_pow_val]
    change (u₀ : K) ^ 2 = v ^ 2
    exact h
  have hh := congrArg (distribHaarChar K) he
  rw [map_pow, map_pow] at hh
  have hu := (sq_eq_sq₀ (show 0 ≤ distribHaarChar K u₀ from zero_le)
    (show 0 ≤ distribHaarChar K u₁ from zero_le)).mp hh
  unfold gramDeterminantWeight
  rw [dif_neg hv]
  exact congrArg (fun r : ℝ≥0 => (r : ℝ≥0∞)) hu.symm

end LocalDensityMass.Manuscript.Section08
