import LocalDensityMass.Invariants.GlobalCoordinateHaarLeftInvariant
import LocalDensityMass.Invariants.CylinderTranslationLoss

/-! Uniqueness up to scale for the left-invariant Cho Borel measure. -/

noncomputable section

open MeasureTheory Set

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ENNReal

namespace LocalDensityMass.FiniteExtension

open AffineEtaleReduction LocalDensityMass.Manuscript.Section07

attribute [local instance] Over.cartesianMonoidalCategory

universe uC

local instance choInvariantBorel_prime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
variable (F : Type uC) [Field F] [Algebra ℚ_[2] F] [FiniteDimensional ℚ_[2] F]
local instance choInvariantBorel_charZero : CharZero F := charZero F
local instance choInvariantBorel_normedField : NontriviallyNormedField F := normedFieldStructure F
local instance choInvariantBorel_ultrametric : IsUltrametricDist F := ultrametric F
local instance choInvariantBorel_proper : ProperSpace F := proper F
local instance choInvariantBorel_dvr : IsDiscreteValuationRing (Integers F) := (integer_facts F).2.1
local instance choInvariantBorel_residueFintype : Fintype (Residue F) := residueFintype F
local instance choInvariantBorel_residueCharTwo : CharP (Residue F) 2 := residue_charTwo F
local instance choInvariantBorel_adicComplete : IsAdicComplete (IsLocalRing.maximalIdeal (Integers F)) (Integers F) :=
  integer_isAdicComplete F

variable {n : ℕ} (L : BasedLattice (Integers F) F n) (m : ℕ)

set_option maxHeartbeats 1200000 in
/-- A finite Borel measure invariant under the Cho left translations
equals a given scalar multiple of the Cho measure if their total masses agree,
or if their masses agree on any one positive-depth cylinder. -/
theorem finiteExtension_InvariantBorelMeasureUniqueness
    (hm : L.geometricDilatationStage_identityDefect (base F) 0 ≤ m) :
    let A := Integers F
    let D := base F
    let C := L.wholeRhoFibreRing D
    let R := CongruenceRing D.uniformizer
    let red (j : ℕ) : A →ₐ[A] R j := Ideal.Quotient.mkₐ A (Ideal.span {D.uniformizer ^ j})
    let X := C →ₐ[A] A
    let Q (k : ℕ) := C →ₐ[A] R (k + 1)
    let rho (k : ℕ) (x : X) := (red (k + 1)).comp x
    let K (k : ℕ) (p : Q k) := {x : X | rho k x = p}
    let d := n * (n - 1) / 2
    let q := (Nat.card (Residue F) : ℝ)
    letI : UniformSpace X := reductionUniformSpace rho
    letI : MeasurableSpace X := borel X
    let shift := L.densityStageLeftEquiv D m hm A
    let Prescribed (ν : Measure X) := ∀ k p,
      ν (K k p) = ENNReal.ofReal ((q ^ ((k + 1) * d))⁻¹)
    ∃ ν : Measure X, IsFiniteMeasure ν ∧ Prescribed ν ∧
      (∀ τ : Measure X, Prescribed τ → τ = ν) ∧
      (∀ g : X, MeasurePreserving (shift g) ν ν) ∧
      ∀ (physical : Measure X), IsFiniteMeasure physical →
        (∀ g : X, MeasurePreserving (shift g) physical physical) →
        ∀ c : ℝ≥0∞,
          (physical univ = c * ν univ ↔ physical = c • ν) ∧
          ∀ (k : ℕ) (p : Q k), physical (K k p) = c * ν (K k p) ↔ physical = c • ν := by
  classical
  intro A D C R red X Q rho K d q shift Prescribed
  let : UniformSpace X := reductionUniformSpace rho
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  let : ∀ k, Finite (Q k) := fun k => L.density_Point_finite D (k + 1)
  let : ∀ k, Fintype (Q k) := fun _ => Fintype.ofFinite _
  let B := (L.geometricDilatationStage D m).carrier
  let : GrpObj (affine (A := A) B) := (L.geometricDilatationStage D m).group
  let E := L.densityFromStagePointEquiv D m hm A
  let identity : X := E 1
  obtain ⟨ν, hFinite, hMass, hUnique, hLeft⟩ :=
    finiteExtension_GlobalCoordinateHaarLeftInvariant F L m hm
  refine ⟨ν, hFinite, hMass, hUnique, fun g => hLeft (E.symm g), ?_⟩
  intro physical hPhysical hInvariant c
  let : IsFiniteMeasure physical := hPhysical
  let reduction := D.densityQuotientReductionLE
  have nested (j k : ℕ) (h : j ≤ k) (x y : X) (hxy : rho k x = rho k y) :
      rho j x = rho j y :=
    congrArg (fun z => (reduction (j + 1) (k + 1) (Nat.succ_le_succ h)).comp z) hxy
  obtain ⟨basis, hBorel, hPi⟩ := reductionCylinders_borel rho nested
  have measurable (k : ℕ) (p : Q k) : MeasurableSet (K k p) :=
    (basis.isOpen ⟨⟨k, p⟩, rfl⟩).measurableSet
  have constantMass (k : ℕ) (p : Q k) : physical (K k p) = physical (K k (rho k identity)) := by
    obtain ⟨g, hg⟩ := L.density_Point_lift D m hm (k + 1) (Nat.succ_pos k) p
    let eQ := L.densityStageLeftEquiv D m hm (R (k + 1)) (rho k g)
    have commute (x : X) : rho k (shift g x) = eQ (rho k x) :=
      L.densityStageLeftEquiv_comp D m hm (red (k + 1)) g x
    have atIdentity : shift g identity = g := by
      change E (E.symm g * E.symm (E 1)) = g
      rw [E.symm_apply_apply, mul_one, E.apply_symm_apply]
    have hLabel : eQ (rho k identity) = p :=
      (commute identity).symm.trans ((congrArg (rho k) atIdentity).trans hg)
    have hPreimage : shift g ⁻¹' K k p = K k (rho k identity) := by
      ext x
      change rho k (shift g x) = p ↔ rho k x = rho k identity
      rw [commute, ← hLabel, eQ.injective.eq_iff]
    calc
      physical (K k p) = Measure.map (shift g) physical (K k p) :=
        congrArg (fun measure : Measure X => measure (K k p)) (hInvariant g).map_eq.symm
      _ = physical (K k (rho k identity)) := by
        rw [Measure.map_apply (hInvariant g).measurable (measurable k p), hPreimage]
  have partition (measure : Measure X) (k : ℕ) (p : Q k)
      (hConst : ∀ z, measure (K k z) = measure (K k p)) :
      measure univ = (Fintype.card (Q k) : ℝ≥0∞) * measure (K k p) := by
    have cover : (⋃ z : Q k, K k z) = univ :=
      eq_univ_of_forall fun x => mem_iUnion.mpr ⟨rho k x, rfl⟩
    have disjoint : Pairwise (Function.onFun Disjoint (K k)) := by
      intro a b hab
      exact disjoint_left.mpr fun _ hxa hxb => hab (hxa.symm.trans hxb)
    rw [← cover, measure_iUnion disjoint (measurable k), tsum_fintype]
    simp only [hConst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have pTotal (k : ℕ) (p : Q k) :
      physical univ = (Fintype.card (Q k) : ℝ≥0∞) * physical (K k p) :=
    partition physical k p fun z => (constantMass k z).trans (constantMass k p).symm
  have nTotal (k : ℕ) (p : Q k) :
      (c • ν) univ = (Fintype.card (Q k) : ℝ≥0∞) * (c • ν) (K k p) := by
    apply partition
    intro z
    rw [Measure.smul_apply, Measure.smul_apply, hMass k z, hMass k p]
  have fromTotal (h : physical univ = (c • ν) univ) : physical = c • ν := by
    apply ext_of_generate_finite _ hBorel hPi _ h
    rintro _ ⟨⟨k, p⟩, rfl⟩
    let : Nonempty (Q k) := ⟨p⟩
    have hn : (Fintype.card (Q k) : ℝ≥0∞) ≠ 0 := by
      exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Q k)).ne'
    exact (ENNReal.mul_right_inj hn (ENNReal.natCast_ne_top _)).mp
      ((pTotal k p).symm.trans (h.trans (nTotal k p)))
  refine ⟨⟨fun h => fromTotal h, fun h => by rw [h, Measure.smul_apply, smul_eq_mul]⟩,
    fun k p => ⟨fun h => fromTotal ?_, fun h => by rw [h, Measure.smul_apply, smul_eq_mul]⟩⟩
  rw [pTotal k p, nTotal k p, Measure.smul_apply, smul_eq_mul, h]

end LocalDensityMass.FiniteExtension
