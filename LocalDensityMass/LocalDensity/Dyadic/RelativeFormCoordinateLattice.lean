import LocalDensityMass.Foundations.LocalFields.FiniteExtension
import LocalDensityMass.LocalDensity.Basic.DVRCoordinateHaar

noncomputable section

namespace LocalDensityMass.Manuscript.Section08

open FiniteExtension MeasureTheory MeasureTheory.Measure Set Metric TopologicalSpace
open scoped Topology

universe u

section Generic

variable {F ι : Type*} [NontriviallyNormedField F] [Fintype ι]

open LocalDensity (dvrCoordinateLattice)

/-- The coordinatewise integral lattice is the unit ball for the
coordinate supremum norm. -/
theorem choFinal_coordinateLattice_ball_of_mem (O : Subring F)
    (hO : ∀ x : F, x ∈ O ↔ ‖x‖ ≤ 1) :
    (dvrCoordinateLattice (ι := ι) O : Set (ι → F)) = closedBall 0 1 := by
  ext w
  rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  constructor
  · rintro ⟨z, _, rfl⟩ j
    exact (hO _).mp (z j).property
  · intro hw
    exact ⟨fun j => ⟨w j, (hO _).mpr (hw j)⟩, trivial, rfl⟩

end Generic

local instance finalCoordinateLatticePrime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
variable (K : Type u) [Field K] [Algebra ℚ_[2] K] [FiniteDimensional ℚ_[2] K]
local instance finalCoordinateLatticeCharZero : CharZero K := charZero K
local instance finalCoordinateLatticeNormed : NontriviallyNormedField K := normedFieldStructure K
local instance finalCoordinateLatticeUltra : IsUltrametricDist K := ultrametric K
local instance finalCoordinateLatticeProper : ProperSpace K := proper K

local notation "A" => Integers K

open LocalDensity (dvrCoordinateLattice)

theorem choFinal_coordinateLattice_ball {ι : Type*} [Fintype ι] :
    (dvrCoordinateLattice (ι := ι) A : Set (ι → K)) = closedBall 0 1 :=
  choFinal_coordinateLattice_ball_of_mem (Integers K) (NormedDyadicField.integer_mem_iff K)

end LocalDensityMass.Manuscript.Section08
