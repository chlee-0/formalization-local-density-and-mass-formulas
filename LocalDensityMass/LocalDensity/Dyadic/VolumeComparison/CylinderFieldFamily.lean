import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.CylinderAlgebraicChart
import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.CylinderIntegralCoordinates

/-! Field-valued evaluation of the localized étale coordinate family.
The integral coordinates constitute an open set in the local field. -/

noncomputable section

namespace LocalDensityMass.Manuscript.Section08

open FiniteExtension Filter Metric Set Function
open scoped Topology Matrix.Norms.Elementwise

universe u

local instance choFieldFamilyPrime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
variable (K : Type u) [Field K] [Algebra ℚ_[2] K] [FiniteDimensional ℚ_[2] K]
local instance choFieldFamilyCharZero : CharZero K := charZero K
local instance choFieldFamilyNormed : NontriviallyNormedField K := normedFieldStructure K
local instance choFieldFamilyUltra : IsUltrametricDist K := ultrametric K
local instance choFieldFamilyProper : ProperSpace K := proper K
local instance choFieldFamilyFieldComplete : CompleteSpace K := complete_field K
local instance choFieldFamilyDVR : IsDiscreteValuationRing (Integers K) := (integer_facts K).2.1
local instance choFieldFamilyFintype : Fintype (Residue K) := residueFintype K
local instance choFieldFamilyCharTwo : CharP (Residue K) 2 := residue_charTwo K
local instance choFieldFamilyCompact : CompactSpace (Integers K) := NormedDyadicField.integer_compact K
local instance choFieldFamilyComplete :
    IsAdicComplete (IsLocalRing.maximalIdeal (Integers K)) (Integers K) := integer_isAdicComplete K

local notation "A₀" => Integers K
local notation "D" => base K

variable {n : ℕ} (L : BasedLattice (Integers K) K n)
  (m : ℕ) (hm : L.geometricDilatationStage_identityDefect (base K) 0 ≤ m)

local notation "B" => AffineEtaleReduction.GroupAlgebra.carrier (L.geometricDilatationStage D m)
local notation "C" => L.wholeRhoFibreRing D
local notation "QDepth" => CongruenceRing (DyadicBase.uniformizer D)
local notation "d" => orthogonalDimension n
local notation "V" => (Fin d → A₀)
local notation "W" => (Fin d → K)
local notation "M" => Matrix (Fin n) (Fin n) K
local notation "π" => DyadicBase.uniformizer D


/-- One field-valued family of algebra points of the exact localized chart.
It agrees everywhere on integral coordinates with the specified integral
points; choices outside the integral open set have no effect on first jets. -/
def gramCylinderFieldFamily
    {k : ℕ} {p : C →ₐ[A₀] QDepth (k + 1)}
    (c : GramCylinderAlgebraicChart K L m hm k p) (w : W) : Localization.Away c.denominator →ₐ[A₀] K :=
  (Algebra.ofId A₀ K).comp (c.lift (choCylinderIntegralRetract K w))

theorem gramCylinderFieldFamily_embed
    {k : ℕ} {p : C →ₐ[A₀] QDepth (k + 1)}
    (c : GramCylinderAlgebraicChart K L m hm k p) (z : V) :
    gramCylinderFieldFamily K L m hm c (choCylinderIntegralEmbed K z) =
      (Algebra.ofId A₀ K).comp (c.lift z) := by
  unfold gramCylinderFieldFamily
  rw [choCylinderIntegralRetract_embed]

/-- The étale coordinate has the affine expression on the integral
open neighborhood of every point of the cylinder. -/
theorem gramCylinderFieldCoordinate_eventuallyEq
    {k : ℕ} {p : C →ₐ[A₀] QDepth (k + 1)}
    (c : GramCylinderAlgebraicChart K L m hm k p) (z : V) (j : ULift.{u} (Fin d)) :
    (fun w : W => algebraMap A₀ K (c.lift 0 (c.coordinateMap (MvPolynomial.X j))) +
      algebraMap A₀ K (π ^ (k + 1)) * w j.down) =ᶠ[𝓝 (choCylinderIntegralEmbed K z)]
      (fun w : W => gramCylinderFieldFamily K L m hm c w (c.coordinateMap (MvPolynomial.X j))) := by
  filter_upwards [choCylinderIntegralRetract_eventually K z] with w hw
  have hval := c.coordinate_lift (choCylinderIntegralRetract K w) j
  change _ = algebraMap A₀ K (c.lift (choCylinderIntegralRetract K w)
    (c.coordinateMap (MvPolynomial.X j)))
  rw [hval, map_add, map_mul, show algebraMap A₀ K (choCylinderIntegralRetract K w j.down) =
    w j.down from congrFun hw j.down] <;> rfl

end LocalDensityMass.Manuscript.Section08
