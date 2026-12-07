import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.RelativeFormNormalizedHaar
import LocalDensityMass.LocalDensity.Dyadic.RelativeFormCoordinateLattice

noncomputable section

namespace LocalDensityMass.Manuscript.Section08

open FiniteExtension MeasureTheory MeasureTheory.Measure Set Metric TopologicalSpace
open scoped Topology

universe u

local instance finalCoordinateHaarPrime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
variable (K : Type u) [Field K] [Algebra ℚ_[2] K] [FiniteDimensional ℚ_[2] K]
local instance finalCoordinateHaarCharZero : CharZero K := charZero K
local instance finalCoordinateHaarNormed : NontriviallyNormedField K := normedFieldStructure K
local instance finalCoordinateHaarUltra : IsUltrametricDist K := ultrametric K
local instance finalCoordinateHaarProper : ProperSpace K := proper K

local notation "A" => Integers K

open LocalDensity (dvrCoordinateLattice)

variable {ι : Type*} [Fintype ι]

/-- The additive Haar measure on integral field coordinates has mass one
on the coefficient lattice. -/
theorem choFinal_exists_coordinateHaar
    [ms : MeasurableSpace (ι → K)] [bs : @BorelSpace (ι → K) _ ms] :
    ∃ μ : Measure (ι → K), μ.IsAddHaarMeasure ∧ SigmaFinite μ ∧
      μ (dvrCoordinateLattice (ι := ι) A : Set (ι → K)) = 1 := by
  exact @choFinal_exists_setHaar_sigmaFinite (ι → K) inferInstance inferInstance ms bs
    (dvrCoordinateLattice (ι := ι) A : Set (ι → K)) (choFinal_coordinateLattice_ball K)


end LocalDensityMass.Manuscript.Section08
