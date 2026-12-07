import LocalDensityMass.LocalDensity.Dyadic.Cover
import LocalDensityMass.LocalDensity.Dyadic.RelativeFormRawGeometry

noncomputable section

namespace LocalDensityMass.Manuscript.Section08

open FiniteExtension MeasureTheory MeasureTheory.Measure Set Metric Filter Function TopologicalSpace
open scoped BigOperators ENNReal NNReal Matrix.Norms.Elementwise Topology

universe u

local instance finalGeometryPrime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
variable (K : Type u) [Field K] [Algebra ℚ_[2] K] [FiniteDimensional ℚ_[2] K]
local instance finalGeometryCharZero : CharZero K := charZero K
local instance finalGeometryNormed : NontriviallyNormedField K := normedFieldStructure K
local instance finalGeometryUltra : IsUltrametricDist K := ultrametric K
local instance finalGeometryProper : ProperSpace K := proper K
local instance finalGeometryDVR : IsDiscreteValuationRing (Integers K) := (integer_facts K).2.1
local instance finalGeometryFintype : Fintype (Residue K) := residueFintype K
local instance finalGeometryCharTwo : CharP (Residue K) 2 := residue_charTwo K
local instance finalGeometryCompact : CompactSpace (Integers K) := NormedDyadicField.integer_compact K
local instance finalGeometryComplete : IsAdicComplete (IsLocalRing.maximalIdeal (Integers K)) (Integers K) :=
  integer_isAdicComplete K
local instance finalGeometryFieldComplete : CompleteSpace K := complete_field K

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


/-- A ball of physical matrices need not be a congruence cylinder of the
smooth model. For example, over Z₂ with Gram diag(1,1) orthogonally summed
with a hyperbolic plane, rotations on the first summand and split torus
elements on the second can have the same matrix distance and different
smooth-model reductions. We use a cylinder contained in a ball. -/
def PieceGeometry (C₀ : RelativeCover K L μM μW μU) : Prop :=
  ∃ i : Fin C₀.relative.2.size, ∃ g : G,
    0 < C₀.relative.2.radius i ∧ C₀.relative.2.centre i = J g.val ∧
    C₀.relative.2.pieces i =
      {x : G | J x.val ∈ closedBall (J g.val) (C₀.relative.2.radius i)} ∧
    MapsTo (C₀.relative.2.coordinates i) (C₀.relative.2.pieces i) (C₀.relative.2.tangent_image i)

set_option maxHeartbeats 800000 in
theorem choFinal_geometry_on_pieces
    (P : RelativeCoverPieces K L)
    (hBij : ∀ i, BijOn (choRelativeCoverMixed K L (P.point i))
      (closedBall (choRelativeCoverCentre K L (P.point i)) (P.radius i))
      (choRelativeCoverDerivative K L (P.point i) '' closedBall 0 (P.radius i)))
    (hAmbient : ∀ i, ChartBallLaws K L μM μW μU (P.point i) (P.radius i)) :
    PieceGeometry K L μM μW μU
      (relativeCoverOnPieces K L μM μW μU hW P hBij hAmbient) := by
  let onePoint : G := ⟨1, by simp⟩
  obtain ⟨i, _⟩ := P.covers onePoint
  exact ⟨i, P.point i, P.radius_pos i, rfl, rfl,
    choFinal_raw_mapsTo K L (P.point i) (P.radius i) (hBij i)⟩

end LocalDensityMass.Manuscript.Section08
