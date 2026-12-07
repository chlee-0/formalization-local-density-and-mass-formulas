import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.CylinderAlgebraicChart
import LocalDensityMass.Foundations.AffineGeometry.Points.UniversalPointEvaluation

/-! Forward coordinates in the localized Cho cylinder. -/

noncomputable section

namespace LocalDensityMass.Manuscript.Section08

open FiniteExtension Filter Metric Set Function
open scoped Topology Matrix.Norms.Elementwise

universe u

local instance choForwardCoordinatePrime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
variable (K : Type u) [Field K] [Algebra ℚ_[2] K] [FiniteDimensional ℚ_[2] K]
local instance choForwardCoordinateCharZero : CharZero K := charZero K
local instance choForwardCoordinateNormed : NontriviallyNormedField K := normedFieldStructure K
local instance choForwardCoordinateUltra : IsUltrametricDist K := ultrametric K
local instance choForwardCoordinateProper : ProperSpace K := proper K
local instance choForwardCoordinateFieldComplete : CompleteSpace K := complete_field K
local instance choForwardCoordinateDVR : IsDiscreteValuationRing (Integers K) := (integer_facts K).2.1
local instance choForwardCoordinateFintype : Fintype (Residue K) := residueFintype K
local instance choForwardCoordinateCharTwo : CharP (Residue K) 2 := residue_charTwo K
local instance choForwardCoordinateCompact : CompactSpace (Integers K) := NormedDyadicField.integer_compact K
local instance choForwardCoordinateComplete :
    IsAdicComplete (IsLocalRing.maximalIdeal (Integers K)) (Integers K) := integer_isAdicComplete K

local notation "A" => Integers K
local notation "D" => base K

variable {n : ℕ} (L : BasedLattice (Integers K) K n)
  (m : ℕ) (hm : L.geometricDilatationStage_identityDefect (base K) 0 ≤ m)

local notation "B" => AffineEtaleReduction.GroupAlgebra.carrier (L.geometricDilatationStage D m)
local notation "C" => L.wholeRhoFibreRing D
local notation "QDepth" => CongruenceRing (DyadicBase.uniformizer D)
local notation "d" => orthogonalDimension n
local notation "V" => (Fin d → A)
local notation "W" => (Fin d → K)
local notation "M" => Matrix (Fin n) (Fin n) K
local notation "π" => DyadicBase.uniformizer D


/-- Stage forward coordinate, retained in the localization. -/
def gramCylinderForwardEntry
    {k : ℕ} {p : C →ₐ[A] QDepth (k + 1)}
    (c : GramCylinderAlgebraicChart K L m hm k p) (i j : Fin n) : Localization.Away c.denominator :=
  algebraMap (L.geometricDilatationStage (base K) m).carrier
    (Localization.Away c.denominator) ((L.universalPoint (base K) m).matrix i j)

end LocalDensityMass.Manuscript.Section08
