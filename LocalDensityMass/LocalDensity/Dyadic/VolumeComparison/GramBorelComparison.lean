import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.GramPointComparison
import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.DyadicGramTubeRelativeMeasure
import LocalDensityMass.Manuscript.Section08.LocalDensityInvariants
import LocalDensityMass.Invariants.StageCongruenceLimitCompact
import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.GramCongruenceTopology

/-! The Borel comparison of integral points in `eq:smooth-model-density`. -/

noncomputable section

namespace LocalDensityMass.Manuscript.Section08

open FiniteExtension Section07 Set Topology
open scoped Matrix.Norms.Elementwise

universe u

local instance gramBorelPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
variable (K : Type u) [Field K] [Algebra ℚ_[2] K] [FiniteDimensional ℚ_[2] K]
local instance gramBorelCharZero : CharZero K := charZero K
local instance gramBorelNormedField : NontriviallyNormedField K := normedFieldStructure K
local instance gramBorelUltrametric : IsUltrametricDist K := ultrametric K
local instance gramBorelProper : ProperSpace K := proper K
local instance gramBorelDVR : IsDiscreteValuationRing (Integers K) := (integer_facts K).2.1
local instance gramBorelResidueFintype : Fintype (Residue K) := residueFintype K
local instance gramBorelResidueCharTwo : CharP (Residue K) 2 := residue_charTwo K
local instance gramBorelAdicComplete : IsAdicComplete (IsLocalRing.maximalIdeal (Integers K)) (Integers K) :=
  integer_isAdicComplete K

variable {n : ℕ} (L : BasedLattice (Integers K) K n)

local notation "A" => Integers K
local notation "D" => base K
local notation "C" => L.wholeRhoFibreRing D
local notation "X" => (C →ₐ[A] A)
local notation "Q" k => (C →ₐ[A] CongruenceRing (DyadicBase.uniformizer D) (k + 1))
local notation "G" => RelativeGramIsometryPoints K L

local notation "red" => gramReduction L D

private theorem continuous_choRelativeGramPointEquiv (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) :
    @Continuous X G affineIntegralPointTopology inferInstance (choRelativeGramPointEquiv L D m hm) := by
  letI : TopologicalSpace X := affineIntegralPointTopology
  have h : Continuous (fun x : X => (choRelativeGramPointEquiv L D m hm x).val) := by
    apply continuous_matrix
    intro i j
    simp only [choRelativeGramPointEquiv_entry]
    exact (continuous_apply _).comp continuous_induced_dom
  exact h.subtype_mk fun x => (choRelativeGramPointEquiv L D m hm x).property

private def choRelativeGramHomeomorph (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) :
    @Homeomorph X G affineIntegralPointTopology inferInstance := by
  letI : TopologicalSpace X := affineIntegralPointTopology
  letI : CompactSpace X := L.density_IntegralPoint_compactSpace D m hm
    (NormedDyadicField.integer_isAdic K)
  let e := choRelativeGramPointEquiv L D m hm
  have hc : Continuous e := continuous_choRelativeGramPointEquiv K L m hm
  exact e.toHomeomorphOfContinuousClosed hc hc.isClosedMap

local instance gramBorelUniform : UniformSpace X := reductionUniformSpace red
local instance gramBorelMeasurable : MeasurableSpace X := choIntegralBorel L D
local instance gramBorelBorel : BorelSpace X := by
  refine ⟨?_⟩
  change choIntegralBorel L D = @borel X (reductionUniformSpace red).toTopologicalSpace
  rfl

/-- The point bijection from the Gram zero fibre with its Borel structure
to the whole Cho Borel space of integral points. -/
def gramMeasurableEquiv [MeasurableSpace G] [BorelSpace G]
    (m : ℕ) (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) : G ≃ᵐ X := by
  let e := choRelativeGramPointEquiv L D m hm
  have hForward : Continuous e := by
    change @Continuous X G (reductionUniformSpace red).toTopologicalSpace inferInstance e
    rw [choCongruenceTopology_eq_affine L D m hm (NormedDyadicField.integer_isAdic K)]
    exact continuous_choRelativeGramPointEquiv K L m hm
  have hReverse : Continuous e.symm := by
    change @Continuous G X inferInstance (reductionUniformSpace red).toTopologicalSpace e.symm
    rw [choCongruenceTopology_eq_affine L D m hm (NormedDyadicField.integer_isAdic K)]
    exact @Homeomorph.continuous_symm X G affineIntegralPointTopology inferInstance
      (choRelativeGramHomeomorph K L m hm)
  exact
    { toEquiv := e.symm
      measurable_toFun := hReverse.measurable
      measurable_invFun := hForward.measurable }

/-- The inverse of the measurable comparison is the matrix
comparison on each whole Cho point. -/
theorem gramMeasurableEquiv_symm_apply [MeasurableSpace G] [BorelSpace G]
    (m : ℕ) (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) (x : X) :
    (gramMeasurableEquiv K L m hm).symm x = choRelativeGramPointEquiv L D m hm x := rfl

/-- The cylinder of the common positive-depth reduction is Borel in the Cho point space. -/
theorem gramCylinder_measurable (k : ℕ) (p : Q k) :
    MeasurableSet {x : X | red k x = p} := by
  letI : UniformSpace (Q k) := ⊥
  letI : DiscreteTopology (Q k) := discreteTopology_bot _
  have h : UniformContinuous (red k) := by
    rw [uniformContinuous_iff_le_comap]
    exact iInf_le _ k
  exact (IsClosed.preimage h.continuous (t := {p}) isClosed_singleton).measurableSet

end LocalDensityMass.Manuscript.Section08
