import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.RelativeFormNormalizedHaar
import LocalDensityMass.LocalDensity.Dyadic.RelativeFormMatrixLattice

noncomputable section

namespace LocalDensityMass.Manuscript.Section08

open FiniteExtension MeasureTheory MeasureTheory.Measure Set Metric TopologicalSpace
open scoped Matrix.Norms.Elementwise Topology

universe u

local instance finalMatrixHaarPrime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
variable (K : Type u) [Field K] [Algebra ℚ_[2] K] [FiniteDimensional ℚ_[2] K]
local instance finalMatrixHaarCharZero : CharZero K := charZero K
local instance finalMatrixHaarNormed : NontriviallyNormedField K := normedFieldStructure K
local instance finalMatrixHaarUltra : IsUltrametricDist K := ultrametric K
local instance finalMatrixHaarProper : ProperSpace K := proper K

local notation "A" => Integers K

variable {n : ℕ}
local notation "M" => Matrix (Fin n) (Fin n) K

open LocalDensity.Odd.GramTransverseCoordinates (gramTubeTargetLattice)

/-- Normalize the ambient matrix Haar measure on the integral matrix lattice. -/
theorem choFinal_exists_matrixHaar
    [ms : MeasurableSpace (Matrix (Fin n) (Fin n) K)]
    [bs : @BorelSpace (Matrix (Fin n) (Fin n) K) _ ms] :
    ∃ μ : Measure M, μ.IsAddHaarMeasure ∧
      μ (gramTubeTargetLattice n A : Set M) = 1 := by
  letI finalMatrixHaarMatrixProper : ProperSpace M :=
    inferInstanceAs (ProperSpace (Fin n → Fin n → K))
  exact @choFinal_exists_setHaar M inferInstance finalMatrixHaarMatrixProper ms bs
    (gramTubeTargetLattice n A : Set M) (choFinal_matrixLattice_ball K)


end LocalDensityMass.Manuscript.Section08
