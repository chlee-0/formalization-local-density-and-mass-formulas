import LocalDensityMass.LocalDensity.Dyadic.RelativeFormParameterImage

noncomputable section

namespace LocalDensityMass.Manuscript.Section08

open FiniteExtension MeasureTheory MeasureTheory.Measure Set Metric Filter Function TopologicalSpace
open scoped BigOperators ENNReal NNReal Matrix.Norms.Elementwise Topology

universe u

local instance finalCenteredParameterPrime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
variable (K : Type u) [Field K] [Algebra ℚ_[2] K] [FiniteDimensional ℚ_[2] K]
local instance finalCenteredParameterCharZero : CharZero K := charZero K
local instance finalCenteredParameterNormed : NontriviallyNormedField K := normedFieldStructure K
local instance finalCenteredParameterUltra : IsUltrametricDist K := ultrametric K
local instance finalCenteredParameterProper : ProperSpace K := proper K
local instance finalCenteredParameterDVR : IsDiscreteValuationRing (Integers K) := (integer_facts K).2.1
local instance finalCenteredParameterFintype : Fintype (Residue K) := residueFintype K
local instance finalCenteredParameterCharTwo : CharP (Residue K) 2 := residue_charTwo K
local instance finalCenteredParameterCompact : CompactSpace (Integers K) := NormedDyadicField.integer_compact K
local instance finalCenteredParameterComplete : IsAdicComplete (IsLocalRing.maximalIdeal (Integers K)) (Integers K) :=
  integer_isAdicComplete K
local instance finalCenteredParameterFieldComplete : CompleteSpace K := complete_field K

variable {n : ℕ} (L : BasedLattice (Integers K) K n)

local notation "A" => Integers K
local notation "D" => base K
local notation "C" => L.wholeRhoFibreRing D
local notation "X" => (C →ₐ[A] A)
local notation "R" => CongruenceRing (DyadicBase.uniformizer D)
local notation "d" => orthogonalDimension n
local notation "V" => (Fin d → A)
local notation "W" => (Fin d → K)
local notation "U" => (BasedLattice.GramUpperIndex n → K)
local notation "M" => Matrix (Fin n) (Fin n) K
local notation "G" => RelativeGramIsometryPoints K L
local notation "π" => DyadicBase.uniformizer D
local notation "J" => RingHom.mapMatrix (m := Fin n) (Subring.subtype A)

local instance finalCenteredParameterMeas : MeasurableSpace X := choIntegralBorel L D

variable [MeasurableSpace (Matrix (Fin n) (Fin n) K)]
  [BorelSpace (Matrix (Fin n) (Fin n) K)]
  [MeasurableSpace (Fin (orthogonalDimension n) → K)]
  [BorelSpace (Fin (orthogonalDimension n) → K)]
  [MeasurableSpace (BasedLattice.GramUpperIndex n → K)]
  [BorelSpace (BasedLattice.GramUpperIndex n → K)]
  [MeasurableSpace (RelativeGramIsometryPoints K L)]
  [BorelSpace (RelativeGramIsometryPoints K L)]

variable (m : ℕ) (hm : L.geometricDilatationStage_identityDefect (base K) 0 ≤ m)


set_option maxHeartbeats 800000 in
/-- At the selected centre of a residue chart the deeper parameter ideal
maps to the congruence cylinder of that centre. -/
theorem choFinal_centered_parameter_image
    (g : G)
    (c : GramCylinderAlgebraicChart K L m hm 0 (gramReduction L D 0 ((gramMeasurableEquiv K L m hm) g)))
    (h0 : c.chart 0 = ⟨(gramMeasurableEquiv K L m hm) g, rfl⟩) (a : ℕ) :
    (fun z : V => (gramMeasurableEquiv K L m hm).symm (c.chart z).val) '' {z : V | ∀ j, π ^ a ∣ z j} =
      (gramMeasurableEquiv K L m hm) ⁻¹' {y : X | gramReduction L D a y =
        gramReduction L D a ((gramMeasurableEquiv K L m hm) g)} := by
  classical
  let x := (gramMeasurableEquiv K L m hm) g
  let s : Set G := (gramMeasurableEquiv K L m hm) ⁻¹' {y : X | gramReduction L D a y = gramReduction L D a x}
  change _ = s
  have h := choFinal_cylinder_parameter_image K L m hm c a
  have hx : (c.chart 0).val = x := congrArg Subtype.val h0
  have hcyl : ((gramMeasurableEquiv K L m hm) ⁻¹'
      {y : X | gramReduction L D (0 + a) y =
        gramReduction L D (0 + a) (c.chart 0).val}) =
    ((gramMeasurableEquiv K L m hm) ⁻¹'
      {y : X | gramReduction L D (0 + a) y = gramReduction L D (0 + a) x}) :=
    congrArg (fun w : X => (gramMeasurableEquiv K L m hm) ⁻¹'
      {y : X | gramReduction L D (0 + a) y = gramReduction L D (0 + a) w}) hx
  have hdepth : ((gramMeasurableEquiv K L m hm) ⁻¹'
      {y : X | gramReduction L D (0 + a) y = gramReduction L D (0 + a) x}) = s :=
    congrArg (fun j : ℕ => (gramMeasurableEquiv K L m hm) ⁻¹'
      {y : X | gramReduction L D j y = gramReduction L D j x}) (Nat.zero_add a)
  exact h.trans (hcyl.trans hdepth)

end LocalDensityMass.Manuscript.Section08
