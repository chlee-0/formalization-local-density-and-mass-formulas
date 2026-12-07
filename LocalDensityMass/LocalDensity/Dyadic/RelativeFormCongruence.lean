import LocalDensityMass.LocalDensity.Dyadic.RelativeFormEtaleReduction
import LocalDensityMass.LocalDensity.Dyadic.RelativeFormFirstReduction
import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.RelativeFormChartCoordinate

noncomputable section

namespace LocalDensityMass.Manuscript.Section08

open FiniteExtension Set Metric Filter Function TopologicalSpace Section07
open scoped BigOperators ENNReal NNReal Matrix.Norms.Elementwise Topology

universe u

local instance finalCongruencePrime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
variable (K : Type u) [Field K] [Algebra ℚ_[2] K] [FiniteDimensional ℚ_[2] K]
local instance finalCongruenceCharZero : CharZero K := charZero K
local instance finalCongruenceNormed : NontriviallyNormedField K := normedFieldStructure K
local instance finalCongruenceUltra : IsUltrametricDist K := ultrametric K
local instance finalCongruenceProper : ProperSpace K := proper K
local instance finalCongruenceDVR : IsDiscreteValuationRing (Integers K) := (integer_facts K).2.1
local instance finalCongruenceFintype : Fintype (Residue K) := residueFintype K
local instance finalCongruenceCharTwo : CharP (Residue K) 2 := residue_charTwo K
local instance finalCongruenceCompact : CompactSpace (Integers K) := NormedDyadicField.integer_compact K
local instance finalCongruenceComplete : IsAdicComplete (IsLocalRing.maximalIdeal (Integers K)) (Integers K) :=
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

set_option maxHeartbeats 800000 in
/-- A deeper cylinder at the centre of the retained chart is exactly a
uniformizer-power subball in its integral parameters. -/
theorem choFinal_fine_reduction_iff (a : ℕ) (z : V) :
    gramReduction L D (k + a) (c.chart z).val =
      gramReduction L D (k + a) (c.chart 0).val ↔
    ∀ j : Fin d, π ^ a ∣ z j := by
  change ((redA (k + a + 1)).comp (c.chart z).val =
    (redA (k + a + 1)).comp (c.chart 0).val) ↔ _
  refine (choFinal_lift_reduction_eq K L m hm c (k + a + 1) z 0).symm.trans ?_
  constructor
  · intro h j
    exact (choFinal_chart_coordinate_iff K L m hm c a z ⟨j⟩).1
      (AlgHom.congr_fun h (c.coordinateMap (MvPolynomial.X ⟨j⟩)))
  · intro h
    have hp : ((redA (k + a + 1)).comp (c.lift z)).comp c.coordinateMap =
        ((redA (k + a + 1)).comp (c.lift 0)).comp c.coordinateMap :=
      MvPolynomial.algHom_ext fun j =>
        (choFinal_chart_coordinate_iff K L m hm c a z j).2 (h j.down)
    exact choFinal_etale_span_reduction_eq c.coordinateMap c.formallyEtale
      (c.lift z) (c.lift 0) π (k + a) (choFinal_lift_first_reduction K L m hm c z) hp

end LocalDensityMass.Manuscript.Section08
