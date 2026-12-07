import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.CylinderAlgebraicChart
import LocalDensityMass.LocalDensity.Dyadic.RelativeFormLiftNaturality

noncomputable section

namespace LocalDensityMass.Manuscript.Section08

open FiniteExtension Set Metric Filter Function TopologicalSpace Section07
open scoped BigOperators ENNReal NNReal Matrix.Norms.Elementwise Topology

universe u

local instance finalLiftReductionPrime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
variable (K : Type u) [Field K] [Algebra ℚ_[2] K] [FiniteDimensional ℚ_[2] K]
local instance finalLiftReductionCharZero : CharZero K := charZero K
local instance finalLiftReductionNormed : NontriviallyNormedField K := normedFieldStructure K
local instance finalLiftReductionUltra : IsUltrametricDist K := ultrametric K
local instance finalLiftReductionProper : ProperSpace K := proper K
local instance finalLiftReductionDVR : IsDiscreteValuationRing (Integers K) := (integer_facts K).2.1
local instance finalLiftReductionFintype : Fintype (Residue K) := residueFintype K
local instance finalLiftReductionCharTwo : CharP (Residue K) 2 := residue_charTwo K
local instance finalLiftReductionCompact : CompactSpace (Integers K) := NormedDyadicField.integer_compact K
local instance finalLiftReductionComplete : IsAdicComplete (IsLocalRing.maximalIdeal (Integers K)) (Integers K) :=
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

/-- Congruence of the whole Cho points is equivalent to congruence of
their localized lifts, including over the finite receiving quotients. -/
theorem choFinal_lift_reduction_eq (r : ℕ) (v w : V) :
    (redA r).comp (c.lift v) = (redA r).comp (c.lift w) ↔
      (redA r).comp (c.chart v).val = (redA r).comp (c.chart w).val := by
  let B₀ := (L.geometricDilatationStage (base K) m).carrier
  let q : A →ₐ[A] R r := redA r
  let j : B₀ →ₐ[A] Localization.Away c.denominator := Algebra.algHom A B₀ (Localization.Away c.denominator)
  let e := L.densityStagePointEquiv D m hm (R r)
  have h (z : V) : (q.comp (c.lift z)).comp j = e (q.comp (c.chart z).val) := by
    let x : C →ₐ[A] A := (c.chart z).val
    let b : B₀ →ₐ[A] A := L.densityStagePointEquiv D m hm A x
    exact choFinal_lift_reduction_natural q j (c.lift z) b (e (q.comp x))
      (c.restrict_lift z) (L.density_StagePointEquiv_comp D m hm q x)
  constructor
  · intro he
    apply e.injective
    exact (h v).symm.trans ((congrArg (fun x => x.comp j) he).trans (h w))
  · intro he
    apply Section07.awayChart_restrict_injective c.denominator
    exact (h v).trans ((congrArg e he).trans (h w).symm)


end LocalDensityMass.Manuscript.Section08
