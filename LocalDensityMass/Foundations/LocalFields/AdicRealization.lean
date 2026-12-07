import LocalDensityMass.Foundations.LocalFields.FiniteExtension
import Mathlib.RingTheory.AdicCompletion.Topology
import Mathlib.RingTheory.Henselian
import Mathlib.Analysis.SpecificLimits.Basic

/-! The norm topology on valuation integers is the maximal-ideal adic
 topology. Uniform completeness is used only after that topology is identified. -/
noncomputable section
namespace LocalDensityMass.NormedDyadicField
open scoped NNReal
open Topology
variable (F : Type*) [NontriviallyNormedField F] [IsUltrametricDist F] [ProperSpace F]
local instance : IsDiscreteValuationRing (Integers F) := (integer_facts F).2.1

omit [ProperSpace F] in
/-- Divisibility in the integer ring is comparison of the field norms. -/
theorem integer_dvd_iff_norm_le (x y : Integers F) :
    x ∣ y ↔ ‖(y : F)‖ ≤ ‖(x : F)‖ := by
  have h := (Valuation.integer.integers (NormedField.valuation (K := F))).dvd_iff_le
    (x := x) (y := y)
  exact h.trans NNReal.coe_le_coe.symm

/-- Every maximal-ideal power is a norm ball, for any irreducible pi. -/
theorem maximalIdeal_pow_eq_closedBall (π : Integers F) (hπ : Irreducible π) (n : ℕ) :
    (((IsLocalRing.maximalIdeal (Integers F))^n : Ideal (Integers F)) : Set (Integers F)) =
      Metric.closedBall 0 (‖(π : F)‖^n) := by
  rw [hπ.maximalIdeal_eq,Ideal.span_singleton_pow]
  ext x
  change x ∈ Ideal.span {π^n} ↔ _
  rw [Ideal.mem_span_singleton,integer_dvd_iff_norm_le]
  simp [Metric.mem_closedBall,dist_zero_right]

/-- The given norm topology is the maximal-ideal adic topology. -/
theorem integer_isAdic : IsAdic (IsLocalRing.maximalIdeal (Integers F)) := by
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible (Integers F)
  have hπ0 : (π : F) ≠ 0 := by exact_mod_cast hπ.ne_zero
  have hn : 0 < ‖(π : F)‖ := norm_pos_iff.mpr hπ0
  have hl : ‖(π : F)‖ < 1 := by
    have ht := Valuation.Integer.not_isUnit_iff_valuation_lt_one.mp hπ.not_isUnit
    exact_mod_cast ht
  rw [isAdic_iff]
  constructor
  · intro n
    rw [maximalIdeal_pow_eq_closedBall F π hπ n]
    exact IsUltrametricDist.isOpen_closedBall _ (ne_of_gt (pow_pos hn n))
  · intro s hs
    obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp hs
    obtain ⟨n,hnε⟩ := exists_pow_lt_of_lt_one hε hl
    refine ⟨n,?_⟩
    rw [maximalIdeal_pow_eq_closedBall F π hπ n]
    intro x hx
    apply hsub
    exact lt_of_le_of_lt hx hnε

/-- Uniform completeness and the proved adic topology derive ideal-adic completeness. -/
theorem integer_isAdicComplete :
    IsAdicComplete (IsLocalRing.maximalIdeal (Integers F)) (Integers F) := by
  letI := (integer_facts F).1
  exact (integer_isAdic F).isAdicComplete_iff.mpr ⟨inferInstance,inferInstance⟩

/-- The integer ring is Henselian, derived from its adic completeness. -/
theorem integer_henselian : HenselianLocalRing (Integers F) := by
  letI := integer_isAdicComplete F
  letI : HenselianRing (Integers F) (IsLocalRing.maximalIdeal (Integers F)) := inferInstance
  refine ⟨fun f hf x hx hd => ?_⟩
  exact HenselianRing.is_henselian f hf x hx (hd.map (Ideal.Quotient.mk _))

end LocalDensityMass.NormedDyadicField

namespace LocalDensityMass.FiniteExtension
variable (F : Type*) [Field F] [Algebra ℚ_[2] F] [FiniteDimensional ℚ_[2] F]
local instance : NontriviallyNormedField F := normedFieldStructure F
local instance : IsUltrametricDist F := ultrametric F
local instance : ProperSpace F := proper F

/-- Finite extensions need no adic completeness certificate. -/
theorem integer_isAdicComplete :
    IsAdicComplete (IsLocalRing.maximalIdeal (Integers F)) (Integers F) :=
  NormedDyadicField.integer_isAdicComplete F

/-- Hensel's ring input constructed for every finite extension of Q_2. -/
theorem integer_henselian : HenselianLocalRing (Integers F) :=
  NormedDyadicField.integer_henselian F

end LocalDensityMass.FiniteExtension
