import LocalDensityMass.LocalDensity.Dyadic.RelativeFormLiftReduction

noncomputable section

namespace LocalDensityMass.Manuscript.Section08

open FiniteExtension Set Metric Filter Function TopologicalSpace Section07
open scoped BigOperators ENNReal NNReal Matrix.Norms.Elementwise Topology

universe u

local instance finalFirstReductionPrime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
variable (K : Type u) [Field K] [Algebra ℚ_[2] K] [FiniteDimensional ℚ_[2] K]
local instance finalFirstReductionCharZero : CharZero K := charZero K
local instance finalFirstReductionNormed : NontriviallyNormedField K := normedFieldStructure K
local instance finalFirstReductionUltra : IsUltrametricDist K := ultrametric K
local instance finalFirstReductionProper : ProperSpace K := proper K
local instance finalFirstReductionDVR : IsDiscreteValuationRing (Integers K) := (integer_facts K).2.1
local instance finalFirstReductionFintype : Fintype (Residue K) := residueFintype K
local instance finalFirstReductionCharTwo : CharP (Residue K) 2 := residue_charTwo K
local instance finalFirstReductionCompact : CompactSpace (Integers K) := NormedDyadicField.integer_compact K
local instance finalFirstReductionComplete : IsAdicComplete (IsLocalRing.maximalIdeal (Integers K)) (Integers K) :=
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

/-- The first localized reductions agree throughout a single Cho cylinder. -/
theorem choFinal_lift_first_reduction (z : V) :
    (redA 1).comp (c.lift z) = (redA 1).comp (c.lift 0) := by
  apply (choFinal_lift_reduction_eq K L m hm c 1 z 0).2
  have h := (c.chart z).property.trans (c.chart 0).property.symm
  exact congrArg (fun x => ((base K).densityQuotientReductionLE 1 (k + 1)
    (Nat.succ_pos k)).comp x) h


end LocalDensityMass.Manuscript.Section08
