import LocalDensityMass.LocalDensity.Dyadic.RelativeFormCongruence
import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.GramBorelComparison

noncomputable section

namespace LocalDensityMass.Manuscript.Section08

open FiniteExtension MeasureTheory MeasureTheory.Measure Set Metric Filter Function TopologicalSpace
open scoped BigOperators ENNReal NNReal Matrix.Norms.Elementwise Topology

universe u

local instance finalParameterImagePrime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
variable (K : Type u) [Field K] [Algebra ℚ_[2] K] [FiniteDimensional ℚ_[2] K]
local instance finalParameterImageCharZero : CharZero K := charZero K
local instance finalParameterImageNormed : NontriviallyNormedField K := normedFieldStructure K
local instance finalParameterImageUltra : IsUltrametricDist K := ultrametric K
local instance finalParameterImageProper : ProperSpace K := proper K
local instance finalParameterImageDVR : IsDiscreteValuationRing (Integers K) := (integer_facts K).2.1
local instance finalParameterImageFintype : Fintype (Residue K) := residueFintype K
local instance finalParameterImageCharTwo : CharP (Residue K) 2 := residue_charTwo K
local instance finalParameterImageCompact : CompactSpace (Integers K) := NormedDyadicField.integer_compact K
local instance finalParameterImageComplete : IsAdicComplete (IsLocalRing.maximalIdeal (Integers K)) (Integers K) :=
  integer_isAdicComplete K
local instance finalParameterImageFieldComplete : CompleteSpace K := complete_field K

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

local instance finalParameterImageMeas : MeasurableSpace X := choIntegralBorel L D

variable [MeasurableSpace (Matrix (Fin n) (Fin n) K)]
  [BorelSpace (Matrix (Fin n) (Fin n) K)]
  [MeasurableSpace (Fin (orthogonalDimension n) → K)]
  [BorelSpace (Fin (orthogonalDimension n) → K)]
  [MeasurableSpace (BasedLattice.GramUpperIndex n → K)]
  [BorelSpace (BasedLattice.GramUpperIndex n → K)]
  [MeasurableSpace (RelativeGramIsometryPoints K L)]
  [BorelSpace (RelativeGramIsometryPoints K L)]

variable (m : ℕ) (hm : L.geometricDilatationStage_identityDefect (base K) 0 ≤ m)


/-- The matrix chart, on the selected deeper cylinder. -/
theorem choFinal_cylinder_parameter_image {k : ℕ} {p : C →ₐ[A] R (k + 1)}
    (c : GramCylinderAlgebraicChart K L m hm k p) (a : ℕ) :
    (fun z : V => (gramMeasurableEquiv K L m hm).symm (c.chart z).val) '' {z : V | ∀ j, π ^ a ∣ z j} =
      (gramMeasurableEquiv K L m hm) ⁻¹' {x : X | gramReduction L D (k + a) x =
        gramReduction L D (k + a) (c.chart 0).val} := by
  ext g
  constructor
  · rintro ⟨z, hz, rfl⟩
    change gramReduction L D (k + a) ((gramMeasurableEquiv K L m hm) ((gramMeasurableEquiv K L m hm).symm (c.chart z).val)) = _
    rw [MeasurableEquiv.apply_symm_apply]
    exact (choFinal_fine_reduction_iff K L m hm c a z).2 hz
  · intro hg
    change gramReduction L D (k + a) ((gramMeasurableEquiv K L m hm) g) =
      gramReduction L D (k + a) (c.chart 0).val at hg
    have h : gramReduction L D k ((gramMeasurableEquiv K L m hm) g) = p := by
      have he := congrArg (fun x => ((base K).densityQuotientReductionLE (k + 1)
        (k + a + 1) (by omega)).comp x) hg
      exact he.trans (c.chart 0).property
    let z := c.chart.symm ⟨(gramMeasurableEquiv K L m hm) g, h⟩
    have hz : c.chart z = ⟨(gramMeasurableEquiv K L m hm) g, h⟩ := c.chart.apply_symm_apply _
    refine ⟨z, (choFinal_fine_reduction_iff K L m hm c a z).1 ?_, ?_⟩
    · rw [hz]; exact hg
    · change (gramMeasurableEquiv K L m hm).symm (c.chart z).val = g
      rw [hz]
      exact (gramMeasurableEquiv K L m hm).symm_apply_apply g


end LocalDensityMass.Manuscript.Section08
