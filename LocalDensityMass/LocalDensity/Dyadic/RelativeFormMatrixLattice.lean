import LocalDensityMass.Foundations.LocalFields.FiniteExtension
import LocalDensityMass.LocalDensity.Odd.GramTransverseProductIndex

noncomputable section

namespace LocalDensityMass.Manuscript.Section08

open FiniteExtension Set Metric
open scoped Matrix.Norms.Elementwise Topology

universe u

section Generic

variable {F : Type*} [NontriviallyNormedField F] {n : ℕ}

open LocalDensity.Odd.GramTransverseCoordinates (gramTubeTargetLattice)

/-- The coefficient-valued matrix lattice is the unit ball for the
entrywise supremum norm. -/
theorem choFinal_matrixLattice_ball_of_mem (O : Subring F)
    (hO : ∀ x : F, x ∈ O ↔ ‖x‖ ≤ 1) :
    (gramTubeTargetLattice n O : Set (Matrix (Fin n) (Fin n) F)) = closedBall 0 1 := by
  ext w
  rw [mem_closedBall, dist_zero_right, Matrix.norm_le_iff zero_le_one]
  constructor
  · rintro ⟨z, _, rfl⟩ i j
    exact (hO _).mp (z i j).property
  · intro hw
    exact ⟨fun i j => ⟨w i j, (hO _).mpr (hw i j)⟩, trivial, rfl⟩

end Generic

local instance finalMatrixLatticePrime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
variable (K : Type u) [Field K] [Algebra ℚ_[2] K] [FiniteDimensional ℚ_[2] K]
local instance finalMatrixLatticeCharZero : CharZero K := charZero K
local instance finalMatrixLatticeNormed : NontriviallyNormedField K := normedFieldStructure K
local instance finalMatrixLatticeUltra : IsUltrametricDist K := ultrametric K
local instance finalMatrixLatticeProper : ProperSpace K := proper K

local notation "A" => Integers K

variable {n : ℕ}
local notation "M" => Matrix (Fin n) (Fin n) K

open LocalDensity.Odd.GramTransverseCoordinates (gramTubeTargetLattice)

theorem choFinal_matrixLattice_ball :
    (gramTubeTargetLattice n A : Set M) = closedBall 0 1 :=
  choFinal_matrixLattice_ball_of_mem (Integers K) (NormedDyadicField.integer_mem_iff K)

end LocalDensityMass.Manuscript.Section08
