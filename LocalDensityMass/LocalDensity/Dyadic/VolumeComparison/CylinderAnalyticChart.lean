import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.CylinderFieldAnalytic
import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.CylinderForwardCoordinate

/-! The physical matrix on the integral cylinder is the
analytic realization of the localized universal forward array. -/

noncomputable section

namespace LocalDensityMass.Manuscript.Section08

open FiniteExtension Filter Metric Set Function
open scoped Topology Matrix.Norms.Elementwise

universe u

local instance choAnalyticPrime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
variable (K : Type u) [Field K] [Algebra ℚ_[2] K] [FiniteDimensional ℚ_[2] K]
local instance choAnalyticCharZero : CharZero K := charZero K
local instance choAnalyticNormed : NontriviallyNormedField K := normedFieldStructure K
local instance choAnalyticUltra : IsUltrametricDist K := ultrametric K
local instance choAnalyticProper : ProperSpace K := proper K
local instance choAnalyticFieldComplete : CompleteSpace K := complete_field K
local instance choAnalyticDVR : IsDiscreteValuationRing (Integers K) := (integer_facts K).2.1
local instance choAnalyticFintype : Fintype (Residue K) := residueFintype K
local instance choAnalyticCharTwo : CharP (Residue K) 2 := residue_charTwo K
local instance choAnalyticCompact : CompactSpace (Integers K) := NormedDyadicField.integer_compact K
local instance choAnalyticComplete :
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


/-- The required field matrix chart is one function on the entire open
integral ball, not an arbitrary choice of germs at its points. -/
def gramCylinderAnalyticMap
    {k : ℕ} {p : C →ₐ[A] QDepth (k + 1)}
    (c : GramCylinderAlgebraicChart K L m hm k p) (w : W) : M :=
  fun i j => gramCylinderFieldFamily K L m hm c w
    (gramCylinderForwardEntry K L m hm c i j)

theorem gramCylinderAnalyticMap_analyticAt
    {k : ℕ} {p : C →ₐ[A] QDepth (k + 1)}
    (c : GramCylinderAlgebraicChart K L m hm k p) (z : V) :
    AnalyticAt (E := W) (F := M) K (gramCylinderAnalyticMap K L m hm c)
      (choCylinderIntegralEmbed K z : W) := by
  apply analyticAt_pi_iff.mpr
  intro i
  apply analyticAt_pi_iff.mpr
  intro j
  exact gramCylinderFieldFamily_analyticAt K L m hm c z
    (gramCylinderForwardEntry K L m hm c i j)

/-- The field function is the literal physical isometry matrix, evaluated
on the exact same algebraic cylinder chart. -/
theorem gramCylinderAnalyticMap_value
    {k : ℕ} {p : C →ₐ[A] QDepth (k + 1)}
    (c : GramCylinderAlgebraicChart K L m hm k p) (z : V) :
    gramCylinderAnalyticMap K L m hm c (choCylinderIntegralEmbed K z) =
      (L.geometricDilatationSource_smoothAlgebraIsometryEquiv D m A
        (L.densityStagePointEquiv D m hm A (c.chart z).val)).matrix.map (algebraMap A K) := by
  apply Matrix.ext
  intro i j
  change gramCylinderFieldFamily K L m hm c (choCylinderIntegralEmbed K z)
    (gramCylinderForwardEntry K L m hm c i j) = _
  rw [gramCylinderFieldFamily_embed]
  have h := AlgHom.congr_fun (c.restrict_lift z)
    ((L.universalPoint D m).matrix i j)
  rw [L.geometricDilatationSource_smoothAlgebraIsometryEquiv_apply D m A,
    ← L.universalPoint_map D m _]
  exact congrArg (algebraMap A K) h

end LocalDensityMass.Manuscript.Section08
