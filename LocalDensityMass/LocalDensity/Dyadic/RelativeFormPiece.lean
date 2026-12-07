import LocalDensityMass.LocalDensity.Dyadic.RelativeFormPieceGeometry

noncomputable section

namespace LocalDensityMass.Manuscript.Section08

open FiniteExtension MeasureTheory MeasureTheory.Measure Set Metric Filter Function TopologicalSpace
open scoped BigOperators ENNReal NNReal Matrix.Norms.Elementwise Topology

universe u

local instance finalPiecePrime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
variable (K : Type u) [Field K] [Algebra ℚ_[2] K] [FiniteDimensional ℚ_[2] K]
local instance finalPieceCharZero : CharZero K := charZero K
local instance finalPieceNormed : NontriviallyNormedField K := normedFieldStructure K
local instance finalPieceUltra : IsUltrametricDist K := ultrametric K
local instance finalPieceProper : ProperSpace K := proper K
local instance finalPieceDVR : IsDiscreteValuationRing (Integers K) := (integer_facts K).2.1
local instance finalPieceFintype : Fintype (Residue K) := residueFintype K
local instance finalPieceCharTwo : CharP (Residue K) 2 := residue_charTwo K
local instance finalPieceCompact : CompactSpace (Integers K) := NormedDyadicField.integer_compact K
local instance finalPieceComplete : IsAdicComplete (IsLocalRing.maximalIdeal (Integers K)) (Integers K) :=
  integer_isAdicComplete K
local instance finalPieceFieldComplete : CompleteSpace K := complete_field K

variable {n : ℕ} (L : BasedLattice (Integers K) K n)

local notation "A" => Integers K
local notation "D" => base K
local notation "R" => CongruenceRing (DyadicBase.uniformizer D)
local notation "d" => orthogonalDimension n
local notation "V" => (Fin d → A)
local notation "W" => (Fin d → K)
local notation "U" => (BasedLattice.GramUpperIndex n → K)
local notation "M" => Matrix (Fin n) (Fin n) K
local notation "G" => RelativeGramIsometryPoints K L
local notation "π" => DyadicBase.uniformizer D
local notation "J" => RingHom.mapMatrix (m := Fin n) (Subring.subtype A)

variable [MeasurableSpace (Matrix (Fin n) (Fin n) K)]
  [BorelSpace (Matrix (Fin n) (Fin n) K)]
  [MeasurableSpace (Fin (orthogonalDimension n) → K)]
  [BorelSpace (Fin (orthogonalDimension n) → K)]
  [MeasurableSpace (BasedLattice.GramUpperIndex n → K)]
  [BorelSpace (BasedLattice.GramUpperIndex n → K)]
  [MeasurableSpace (RelativeGramIsometryPoints K L)]
  [BorelSpace (RelativeGramIsometryPoints K L)]

open LocalDensity (dvrCoordinateLattice)
open LocalDensity.Odd.GramTransverseCoordinates (gramTubeTargetLattice)

variable (μM : Measure (Matrix (Fin n) (Fin n) K)) [μM.IsAddHaarMeasure]
  (μW : Measure (Fin (orthogonalDimension n) → K)) [μW.IsAddHaarMeasure]
  (μU : Measure (BasedLattice.GramUpperIndex n → K)) [μU.IsAddHaarMeasure]
  (hM : μM (gramTubeTargetLattice n (Integers K) : Set (Matrix (Fin n) (Fin n) K)) = 1)
  (hW : μW (dvrCoordinateLattice (ι := Fin (orthogonalDimension n)) (Integers K) :
    Set (Fin (orthogonalDimension n) → K)) = 1)
  (hU : μU (dvrCoordinateLattice (ι := BasedLattice.GramUpperIndex n) (Integers K) :
    Set (BasedLattice.GramUpperIndex n → K)) = 1)


set_option maxHeartbeats 800000 in
theorem relativeCover_pieceGeometry :
    PieceGeometry K L μM μW μU (relativeCover K L μM μW μU hM hW hU) := by
  unfold relativeCover
  apply choFinal_geometry_on_pieces


end LocalDensityMass.Manuscript.Section08
