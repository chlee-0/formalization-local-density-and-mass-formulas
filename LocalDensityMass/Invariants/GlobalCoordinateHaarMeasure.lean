import LocalDensityMass.Invariants.BranchCoordinateHaarMeasure
import LocalDensityMass.Invariants.CylinderSampleSections

/-! The finite Borel measure on the whole Cho model. -/

noncomputable section

open Filter MeasureTheory MeasureTheory.Measure Set TopologicalSpace
open scoped BigOperators ENNReal Topology

namespace LocalDensityMass.FiniteExtension

open LocalDensityMass.Manuscript.Section07

universe u

local instance choGlobalMeasure_primeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
variable (F : Type u) [Field F] [Algebra ℚ_[2] F] [FiniteDimensional ℚ_[2] F]
local instance choGlobalMeasure_charZero : CharZero F := charZero F
local instance choGlobalMeasure_normedField : NontriviallyNormedField F := normedFieldStructure F
local instance choGlobalMeasure_ultrametric : IsUltrametricDist F := ultrametric F
local instance choGlobalMeasure_proper : ProperSpace F := proper F
local instance choGlobalMeasure_dvr : IsDiscreteValuationRing (Integers F) := (integer_facts F).2.1
local instance choGlobalMeasure_residueFintype : Fintype (Residue F) := residueFintype F
local instance choGlobalMeasure_residueCharTwo : CharP (Residue F) 2 := residue_charTwo F
local instance choGlobalMeasure_compactIntegers : CompactSpace (Integers F) := NormedDyadicField.integer_compact F
local instance choGlobalMeasure_adicComplete : IsAdicComplete (IsLocalRing.maximalIdeal (Integers F)) (Integers F) :=
  integer_isAdicComplete F

variable {n : ℕ} (L : BasedLattice (Integers F) F n) (m : ℕ)

/-- The scaled coordinate Haar measures on the first-residue branches
assemble to the unique Borel measure with the absolute cylinder
masses. The total mass counts all first-residue points. -/
theorem finiteExtension_GlobalCoordinateHaarMeasure
    (hm : L.geometricDilatationStage_identityDefect (base F) 0 ≤ m) :
    let A := Integers F
    let D := base F
    let C := L.wholeRhoFibreRing D
    let R := CongruenceRing D.uniformizer
    let red (k : ℕ) : A →ₐ[A] R k := Ideal.Quotient.mkₐ A (Ideal.span {D.uniformizer ^ k})
    let Q (k : ℕ) := C →ₐ[A] R (k + 1)
    let X := C →ₐ[A] A
    let rho (k : ℕ) (x : X) := (red (k + 1)).comp x
    let Branch (z : Q 0) := {x : X // rho 0 x = z}
    let uBranch (z : Q 0) := reductionUniformSpace (fun k (x : Branch z) => rho k x.val)
    let mBranch (z : Q 0) := @borel (Branch z) (uBranch z).toTopologicalSpace
    let d := n * (n - 1) / 2
    let q := Nat.card (Residue F)
    let V := Fin d → A
    letI : MeasurableSpace V := borel V
    letI : BorelSpace V := ⟨rfl⟩
    let μ := addHaarMeasure (⊤ : PositiveCompacts V)
    letI : UniformSpace X := reductionUniformSpace rho
    letI : MeasurableSpace X := borel X
    letI : Finite (Q 0) := L.density_Point_finite D 1
    letI : Fintype (Q 0) := Fintype.ofFinite _
    ∃ N : ∀ z, V ≃ Branch z,
      (∀ z, @Measurable V (Branch z) inferInstance (mBranch z) (N z)) ∧
      let ν := ∑ z : Q 0,
        letI : MeasurableSpace (Branch z) := mBranch z
        Measure.map Subtype.val (((q : ℝ≥0∞) ^ d)⁻¹ • Measure.map (N z) μ)
      let Prescribed (τ : Measure X) := ∀ (k : ℕ) (p : Q k),
        τ {x | rho k x = p} = ENNReal.ofReal (((q : ℝ) ^ ((k + 1) * d))⁻¹)
      IsFiniteMeasure ν ∧ Prescribed ν ∧
        ν univ = (Nat.card (Q 0) : ℝ≥0∞) * ENNReal.ofReal (((q : ℝ) ^ d)⁻¹) ∧
        ∀ (τ : Measure X), Prescribed τ → τ = ν := by
  classical
  intro A D C R red Q X rho Branch uBranch mBranch d q V μ
  let : MeasurableSpace V := borel V
  let : BorelSpace V := ⟨rfl⟩
  let : UniformSpace X := reductionUniformSpace rho
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  let : ∀ k, Finite (Q k) := fun k => L.density_Point_finite D (k + 1)
  let : Fintype (Q 0) := Fintype.ofFinite _
  have hLift (z : Q 0) : Nonempty (Branch z) := by
    obtain ⟨x, hx⟩ := L.density_Point_lift D m hm 1 Nat.one_pos z
    exact ⟨⟨x, hx⟩⟩
  have hBranch (z : Q 0) :=
    finiteExtension_BranchCoordinateHaarMeasure F L m hm z (hLift z).some
  choose N hZero hMeas hFinite hMass hUnique using hBranch
  refine ⟨N, hMeas, ?_⟩
  let branchMeasure (z : Q 0) : @Measure (Branch z) (mBranch z) := by
    let : MeasurableSpace (Branch z) := mBranch z
    exact ((q : ℝ≥0∞) ^ d)⁻¹ • Measure.map (N z) μ
  let pushed (z : Q 0) : Measure X :=
    @Measure.map (Branch z) X (mBranch z) (borel X) Subtype.val (branchMeasure z)
  let ν := ∑ z : Q 0, pushed z
  let s := D.densityQuotientReductionLE
  let cut (k : ℕ) (p : Q k) : Q 0 := (s 1 (k + 1) (Nat.succ_pos k)).comp p
  let K (k : ℕ) (p : Q k) := {x | rho k x = p}
  have reduce (j k : ℕ) (h : j ≤ k) (x : X) :
      (s (j + 1) (k + 1) (Nat.succ_le_succ h)).comp (rho k x) = rho j x :=
    AlgHom.ext fun _ => rfl
  have nested (j k : ℕ) (h : j ≤ k) (x y : X) (hxy : rho k x = rho k y) :
      rho j x = rho j y := by
    rw [← reduce j k h x, ← reduce j k h y, hxy]
  obtain ⟨hBasis, hBorel, hPi⟩ := reductionCylinders_borel rho nested
  have hK (k : ℕ) (p : Q k) : MeasurableSet (K k p) :=
    (hBasis.isOpen ⟨⟨k, p⟩, rfl⟩).measurableSet
  have hInclusion (z : Q 0) :
      @Measurable (Branch z) X (mBranch z) (borel X) Subtype.val := by
    let : UniformSpace (Branch z) := uBranch z
    have hc : @Continuous (Branch z) X (uBranch z).toTopologicalSpace
        (reductionUniformSpace rho).toTopologicalSpace Subtype.val := by
      apply UniformContinuous.continuous
      rw [uniformContinuous_iff_le_comap]
      change uBranch z ≤ (reductionUniformSpace rho).comap Subtype.val
      dsimp only [uBranch, reductionUniformSpace]
      rw [UniformSpace.comap_iInf]
      apply le_of_eq
      apply congrArg iInf
      funext k
      exact UniformSpace.comap_comap (uγ := (⊥ : UniformSpace (Q k)))
        (f := (Subtype.val : Branch z → X)) (g := rho k)
    exact @Continuous.measurable (Branch z) X (uBranch z).toTopologicalSpace (mBranch z)
      (@OpensMeasurableSpace.mk _ (uBranch z).toTopologicalSpace (mBranch z) le_rfl)
      (reductionUniformSpace rho).toTopologicalSpace (borel X) inferInstance _ hc
  let Prescribed (τ : Measure X) := ∀ (k : ℕ) (p : Q k),
    τ (K k p) = ENNReal.ofReal (((q : ℝ) ^ ((k + 1) * d))⁻¹)
  have hAllMass : Prescribed ν := by
    intro k p
    rw [show ν (K k p) = ∑ z, pushed z (K k p) from Measure.finsetSum_apply _ _ _]
    rw [Fintype.sum_eq_single (cut k p) (fun z hz => by
      let : MeasurableSpace (Branch z) := mBranch z
      have hEmpty : (Subtype.val : Branch z → X) ⁻¹' K k p = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.2
        intro x hx
        change rho k x.val = p at hx
        apply hz
        exact x.property.symm.trans ((reduce 0 k (Nat.zero_le k) x.val).symm.trans
          (congrArg ((s 1 (k + 1) (Nat.succ_pos k)).comp) hx))
      change Measure.map (Subtype.val : Branch z → X) (branchMeasure z) (K k p) = 0
      rw [Measure.map_apply (hInclusion z) (hK k p), hEmpty, measure_empty])]
    let : MeasurableSpace (Branch (cut k p)) := mBranch (cut k p)
    change Measure.map (Subtype.val : Branch (cut k p) → X) (branchMeasure (cut k p))
      (K k p) = _
    rw [Measure.map_apply (hInclusion (cut k p)) (hK k p)]
    exact hMass (cut k p) k p rfl
  have hTotal (τ : Measure X) (hτ : Prescribed τ) :
      τ univ = (Nat.card (Q 0) : ℝ≥0∞) * ENNReal.ofReal (((q : ℝ) ^ d)⁻¹) := by
    have hCover : (⋃ z : Q 0, K 0 z) = univ :=
      Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ⟨rho 0 x, rfl⟩
    have hDisjoint : Pairwise (Function.onFun Disjoint (K 0)) := by
      intro z z' hne
      exact Set.disjoint_left.2 fun x hz hz' => hne (hz.symm.trans hz')
    rw [← hCover, measure_iUnion hDisjoint (hK 0), tsum_fintype]
    simp_rw [hτ 0, Nat.zero_add, one_mul]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul]
  have hν : IsFiniteMeasure ν :=
    ⟨(hTotal ν hAllMass).symm ▸ ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) ENNReal.ofReal_lt_top⟩
  refine ⟨hν, hAllMass, hTotal ν hAllMass, ?_⟩
  intro τ hτ
  let : IsFiniteMeasure ν := hν
  symm
  apply MeasureTheory.ext_of_generate_finite _ hBorel hPi
  · rintro _ ⟨⟨k, p⟩, rfl⟩
    exact (hAllMass k p).trans (hτ k p).symm
  · exact (hTotal ν hAllMass).trans (hTotal τ hτ).symm

end LocalDensityMass.FiniteExtension
