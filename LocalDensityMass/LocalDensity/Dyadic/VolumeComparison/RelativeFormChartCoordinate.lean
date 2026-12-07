import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.CylinderAlgebraicChart
import LocalDensityMass.LocalDensity.Dyadic.RelativeFormQuotientCoordinate

noncomputable section

namespace LocalDensityMass.Manuscript.Section08

open FiniteExtension Set Metric Filter Function TopologicalSpace Section07
open scoped BigOperators ENNReal NNReal Matrix.Norms.Elementwise Topology

universe u

local instance finalChartCoordinatePrime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
variable (K : Type u) [Field K] [Algebra ℚ_[2] K] [FiniteDimensional ℚ_[2] K]
local instance finalChartCoordinateCharZero : CharZero K := charZero K
local instance finalChartCoordinateNormed : NontriviallyNormedField K := normedFieldStructure K
local instance finalChartCoordinateUltra : IsUltrametricDist K := ultrametric K
local instance finalChartCoordinateProper : ProperSpace K := proper K
local instance finalChartCoordinateDVR : IsDiscreteValuationRing (Integers K) := (integer_facts K).2.1
local instance finalChartCoordinateFintype : Fintype (Residue K) := residueFintype K
local instance finalChartCoordinateCharTwo : CharP (Residue K) 2 := residue_charTwo K
local instance finalChartCoordinateCompact : CompactSpace (Integers K) := NormedDyadicField.integer_compact K
local instance finalChartCoordinateComplete : IsAdicComplete (IsLocalRing.maximalIdeal (Integers K)) (Integers K) :=
  integer_isAdicComplete K

variable {n : ℕ} (L : BasedLattice (Integers K) K n)

local notation "A" => Integers K
local notation "D" => base K
local notation "C" => L.wholeRhoFibreRing D
local notation "R" => CongruenceRing (DyadicBase.uniformizer D)
local notation "d" => orthogonalDimension n
local notation "V" => (Fin d → A)
local notation "π" => DyadicBase.uniformizer D

variable (m : ℕ) (hm : L.geometricDilatationStage_identityDefect (base K) 0 ≤ m)
  {k : ℕ} {p : L.wholeRhoFibreRing (base K) →ₐ[Integers K]
    CongruenceRing (DyadicBase.uniformizer (base K)) (k + 1)}
  (c : GramCylinderAlgebraicChart K L m hm k p)

local notation "redA" r => Ideal.Quotient.mkₐ A (Ideal.span {π ^ r})

/-- Reduction of a polynomial chart coordinate reads the parameter
modulo the additional depth. -/
theorem choFinal_chart_coordinate_iff (a : ℕ) (z : V) (j : ULift.{u} (Fin d)) :
    (redA (k + a + 1)) (c.lift z (c.coordinateMap (MvPolynomial.X j))) =
      (redA (k + a + 1)) (c.lift 0 (c.coordinateMap (MvPolynomial.X j))) ↔
      π ^ a ∣ z j.down := by
  exact choFinal_quotient_coordinate_of_eq (π : A)
    (base K).uniformizer_irreducible.ne_zero k a
    (c.lift 0 (c.coordinateMap (MvPolynomial.X j)))
    (c.lift z (c.coordinateMap (MvPolynomial.X j))) (z j.down)
    (c.coordinate_lift z j)

end LocalDensityMass.Manuscript.Section08
