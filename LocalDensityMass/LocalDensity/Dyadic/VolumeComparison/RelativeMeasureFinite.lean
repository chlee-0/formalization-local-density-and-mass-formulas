import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.RelativeMeasurePieceFinite
import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.GramRelativeMeasureTransport
import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.GramTubeVolumeComparison

/-! Finiteness of the relative measure in the volume-form comparison of
Cho, Theorem 3.25, follows from the finite chart partition. -/

noncomputable section

namespace LocalDensityMass.Manuscript.Section08

open FiniteExtension MeasureTheory Set
open scoped ENNReal Matrix.Norms.Elementwise

universe u

local instance choRelativeFinitePrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
variable (K : Type u) [Field K] [Algebra ℚ_[2] K] [FiniteDimensional ℚ_[2] K]
local instance choRelativeFiniteCharZero : CharZero K := charZero K
local instance choRelativeFiniteNormed : NontriviallyNormedField K := normedFieldStructure K
local instance choRelativeFiniteUltra : IsUltrametricDist K := ultrametric K
local instance choRelativeFiniteProper : ProperSpace K := proper K
local instance choRelativeFiniteDVR : IsDiscreteValuationRing (Integers K) := (integer_facts K).2.1
local instance choRelativeFiniteResidueFintype : Fintype (Residue K) := residueFintype K
local instance choRelativeFiniteResidueCharTwo : CharP (Residue K) 2 := residue_charTwo K
local instance choRelativeFiniteAdicComplete :
    IsAdicComplete (IsLocalRing.maximalIdeal (Integers K)) (Integers K) := integer_isAdicComplete K

variable {n : ℕ} (L : BasedLattice (Integers K) K n)

local notation "A" => Integers K
local notation "D" => base K
local notation "X" => (L.wholeRhoFibreRing D →ₐ[A] A)
local notation "G" => RelativeGramIsometryPoints K L
local notation "M" => Matrix (Fin n) (Fin n) K
local notation "W" => (Fin (orthogonalDimension n) → K)
local notation "U" => (BasedLattice.GramUpperIndex n → K)

local instance choRelativeFiniteMeasurable : MeasurableSpace X := choIntegralBorel L D

variable [MeasurableSpace (Matrix (Fin n) (Fin n) K)]
  [MeasurableSpace (Fin (orthogonalDimension n) → K)]
  [BorelSpace (Fin (orthogonalDimension n) → K)]
  [MeasurableSpace (BasedLattice.GramUpperIndex n → K)]
  [MeasurableSpace (RelativeGramIsometryPoints K L)]

/-- Finiteness on the whole Cho Borel space, without evaluating the mass
from the density count. This uses the existing cover alone. -/
theorem choRelativeMeasure_isFiniteMeasure_of_cover
    [BorelSpace G]
    (m : ℕ) (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
    (μM : Measure M) (μW : Measure W) [μW.IsAddHaarMeasure] (μU : Measure U)
    (μ : Measure G)
    (cover : DyadicGramRelativeChartCover K L (dyadicGramRelativeTubeValuation K L)
      (dyadicGramRelativeTubeProduct K L) μM μW μU μ) :
    IsFiniteMeasure (gramRelativeMeasure K L m hm μ) := by
  refine ⟨?_⟩
  rw [gramRelativeMeasure_univ K L m hm μ, ← cover.pieces_cover,
    measure_iUnion cover.pieces_disjoint cover.pieces_measurable, tsum_fintype]
  exact ENNReal.sum_lt_top.mpr fun i _ => choRelativeMeasure_piece_lt_top K L cover i

end LocalDensityMass.Manuscript.Section08
