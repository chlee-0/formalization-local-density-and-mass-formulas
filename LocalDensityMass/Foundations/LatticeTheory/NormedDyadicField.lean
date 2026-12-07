module

public import LocalDensityMass.Foundations.GroupSchemes.BaseRealization
public import Mathlib.Topology.Algebra.Valued.LocallyCompact
public import Mathlib.Algebra.CharP.Basic

@[expose] public section

/-! Valuation integers and dyadic base of a proper nonarchimedean
normed field. The finite-extension construction supplies all these inputs. -/

noncomputable section
namespace LocalDensityMass.NormedDyadicField
open scoped NNReal

variable (F : Type*) [NontriviallyNormedField F] [IsUltrametricDist F]

abbrev Integers := (NormedField.valuation (K := F)).integer
abbrev Residue := IsLocalRing.ResidueField (Integers F)

local instance : Valued F ℝ≥0 := NormedField.toValued

theorem integer_mem_iff (x : F) : x ∈ Integers F ↔ ‖x‖ ≤ 1 := by
  simp only [Integers, Valuation.mem_integer_iff, NormedField.valuation_apply]
  exact NNReal.coe_le_coe.symm

variable [ProperSpace F]

theorem integer_compact : CompactSpace (Integers F) := by
  have hs : (Integers F : Set F) = Metric.closedBall 0 1 := by
    ext x
    change (x ∈ Integers F) ↔ dist x 0 ≤ 1
    rw [integer_mem_iff, dist_zero_right]
  exact isCompact_iff_compactSpace.mp (hs.symm ▸ isCompact_closedBall (0 : F) 1)

theorem integer_facts :
    CompleteSpace (Integers F) ∧ IsDiscreteValuationRing (Integers F) ∧
      Finite (Residue F) := by
  haveI : (Valued.v : Valuation F ℝ≥0).RankOne := by
    change (NormedField.valuation (K := F)).RankOne
    infer_instance
  exact
    Valued.integer.compactSpace_iff_completeSpace_and_isDiscreteValuationRing_and_finite_residueField.mp
      (integer_compact F)

local instance integerDVR : IsDiscreteValuationRing (Integers F) := (integer_facts F).2.1
local instance residueFinite : Finite (Residue F) := (integer_facts F).2.2

@[instance_reducible]
def residueFintype : Fintype (Residue F) := Fintype.ofFinite _

theorem residue_two_zero (h2 : ‖(2 : F)‖ < 1) : (2 : Residue F) = 0 := by
  have hn : ¬IsUnit (2 : Integers F) :=
    Valuation.Integer.not_isUnit_iff_valuation_lt_one.mpr (by
      change ‖(2 : F)‖₊ < 1
      exact_mod_cast h2)
  have hz := (IsLocalRing.residue_eq_zero_iff (2 : Integers F)).mpr hn
  simpa only [map_ofNat] using hz

theorem residue_charTwo (h2 : ‖(2 : F)‖ < 1) : CharP (Residue F) 2 :=
  (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 2)).mpr (residue_two_zero F h2)

variable [CharZero F]

/-- All arithmetic base data is produced from the norm and its dyadic bound. -/
def base (h2 : ‖(2 : F)‖ < 1) :
    letI := residueFintype F
    letI := residue_charTwo F h2
    DyadicBase (Integers F) (Residue F) := by
  letI := residueFintype F
  letI := residue_charTwo F h2
  exact DyadicBase.ofDVR (Integers F)

end LocalDensityMass.NormedDyadicField
