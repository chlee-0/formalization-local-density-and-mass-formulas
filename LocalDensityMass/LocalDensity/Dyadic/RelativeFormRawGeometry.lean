import LocalDensityMass.LocalDensity.Dyadic.RelativeCoverPieces
import LocalDensityMass.LocalDensity.Dyadic.RelativeCoverSlice

noncomputable section

namespace LocalDensityMass.Manuscript.Section08

open FiniteExtension MeasureTheory MeasureTheory.Measure Set Metric Filter Function TopologicalSpace
open scoped BigOperators ENNReal NNReal Matrix.Norms.Elementwise Topology

universe u

local instance finalRawGeometryPrime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
variable (K : Type u) [Field K] [Algebra ℚ_[2] K] [FiniteDimensional ℚ_[2] K]
local instance finalRawGeometryCharZero : CharZero K := charZero K
local instance finalRawGeometryNormed : NontriviallyNormedField K := normedFieldStructure K
local instance finalRawGeometryUltra : IsUltrametricDist K := ultrametric K
local instance finalRawGeometryProper : ProperSpace K := proper K
local instance finalRawGeometryDVR : IsDiscreteValuationRing (Integers K) := (integer_facts K).2.1
local instance finalRawGeometryFintype : Fintype (Residue K) := residueFintype K
local instance finalRawGeometryCharTwo : CharP (Residue K) 2 := residue_charTwo K
local instance finalRawGeometryCompact : CompactSpace (Integers K) := NormedDyadicField.integer_compact K
local instance finalRawGeometryComplete : IsAdicComplete (IsLocalRing.maximalIdeal (Integers K)) (Integers K) :=
  integer_isAdicComplete K
local instance finalRawGeometryFieldComplete : CompleteSpace K := complete_field K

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

/-- The Gram zero fibre maps into the tangent slice of the same ball. -/
theorem choFinal_raw_mapsTo (g : G) (r : ℝ)
    (hBij : BijOn (choRelativeCoverMixed K L g)
      (closedBall (choRelativeCoverCentre K L g) r)
      (choRelativeCoverDerivative K L g '' closedBall 0 r)) :
    MapsTo (fun x : G => (choRelativeCoverMixed K L g (J x.val)).1)
      {x : G | J x.val ∈ closedBall (J g.val) r}
      (relativeGramTangentSlice (choRelativeCoverDerivative K L g) r) := by
  intro x hx
  let f := choRelativeCoverMixed K L g
  have hzero : (f (J x.val)).2 = 0 := by
    funext j
    change ((J x.val).transpose * J L.gram * J x.val - J L.gram) j.val.1 j.val.2 = 0
    rw [relativeGramCentre_gram K L x, sub_self] <;> rfl
  change ((f (J x.val)).1, (0 : U)) ∈
    choRelativeCoverDerivative K L g '' closedBall 0 r
  rw [← hzero]
  exact hBij.mapsTo hx

end LocalDensityMass.Manuscript.Section08
