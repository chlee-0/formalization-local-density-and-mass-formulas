module

public import LocalDensityMass.Foundations.LatticeTheory.NormedDyadicField
public import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.NumberTheory.Padics.ProperSpace

@[expose] public section

/-! The field and integer-ring structures for every finite extension of Q₂,
using the spectral norm. No ramification or local-field input is supplied. -/

noncomputable section
namespace LocalDensityMass.FiniteExtension
open scoped NNReal

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

variable (F : Type*) [Field F] [Algebra ℚ_[2] F] [FiniteDimensional ℚ_[2] F]

omit [FiniteDimensional ℚ_[2] F] in
theorem charZero : CharZero F :=
  charZero_of_injective_ringHom (algebraMap ℚ_[2] F).injective

local instance : CharZero F := charZero F

@[instance_reducible]
def normedFieldStructure : NontriviallyNormedField F :=
  spectralNorm.nontriviallyNormedField ℚ_[2] F

local instance : NontriviallyNormedField F := normedFieldStructure F

@[instance_reducible]
def normedSpaceStructure : NormedSpace ℚ_[2] F := spectralNorm.normedSpace ℚ_[2] F

local instance : NormedSpace ℚ_[2] F := normedSpaceStructure F

theorem ultrametric : IsUltrametricDist F :=
  IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm isNonarchimedean_spectralNorm

local instance : IsUltrametricDist F := ultrametric F

theorem proper : ProperSpace F := FiniteDimensional.proper ℚ_[2] F

local instance : ProperSpace F := proper F

theorem norm_algebraMap (x : ℚ_[2]) : ‖algebraMap ℚ_[2] F x‖ = ‖x‖ :=
  spectralNorm_extends x

theorem norm_two : ‖(2 : F)‖ = (1 / 2 : ℝ) := by
  have h := norm_algebraMap F (2 : ℚ_[2])
  rw [map_ofNat] at h
  have hp : ‖(2 : ℚ_[2])‖ = (1 / 2 : ℝ) := by
    simpa using (Padic.norm_p (p := 2))
  exact h.trans hp

theorem norm_two_lt_one : ‖(2 : F)‖ < 1 := by rw [norm_two]; norm_num

abbrev Integers := NormedDyadicField.Integers F
abbrev Residue := NormedDyadicField.Residue F

theorem integer_mem_iff (x : F) : x ∈ Integers F ↔ spectralNorm ℚ_[2] F x ≤ 1 :=
  NormedDyadicField.integer_mem_iff F x

theorem integer_facts :
    CompleteSpace (Integers F) ∧ IsDiscreteValuationRing (Integers F) ∧
      Finite (Residue F) := NormedDyadicField.integer_facts F

local instance : IsDiscreteValuationRing (Integers F) := (integer_facts F).2.1

@[instance_reducible]
def residueFintype : Fintype (Residue F) := NormedDyadicField.residueFintype F

theorem residue_charTwo : CharP (Residue F) 2 :=
  NormedDyadicField.residue_charTwo F (norm_two_lt_one F)

def base :
    letI := residueFintype F
    letI := residue_charTwo F
    DyadicBase (Integers F) (Residue F) := by
  letI := residueFintype F
  letI := residue_charTwo F
  exact NormedDyadicField.base F (norm_two_lt_one F)

theorem complete_field : CompleteSpace F := spectralNorm.completeSpace ℚ_[2] F

theorem locallyCompact_field : LocallyCompactSpace F := inferInstance

theorem complete_integer : CompleteSpace (Integers F) := (integer_facts F).1

theorem integer_fractionRing : IsFractionRing (Integers F) F := inferInstance

theorem base_reduction :
    letI := residueFintype F
    letI := residue_charTwo F
    (base F).reduction = IsLocalRing.residue (Integers F) := rfl

theorem congruence_finite (r : ℕ) :
    letI := residueFintype F
    letI := residue_charTwo F
    Finite (CongruenceRing (base F).uniformizer r) := by
  letI := residueFintype F
  letI := residue_charTwo F
  exact (base F).quotient_finite r

theorem ramification_eq_valuation :
    letI := residueFintype F
    letI := residue_charTwo F
    IsDiscreteValuationRing.addVal (Integers F) (2 : Integers F) =
      ((base F).ramificationIndex : ℕ∞) := by
  letI := residueFintype F
  letI := residue_charTwo F
  exact DyadicBase.ramification_eq_valuation (base F)

end LocalDensityMass.FiniteExtension
