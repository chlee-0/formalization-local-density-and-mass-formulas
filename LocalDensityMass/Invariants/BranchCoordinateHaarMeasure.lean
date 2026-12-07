import LocalDensityMass.Foundations.LocalFields.AdicRealization
import LocalDensityMass.Invariants.CylinderFiniteParameters
import LocalDensityMass.Invariants.CylinderBorelMeasure
import LocalDensityMass.Invariants.FiniteExtensionCoordinateHaar

/-! The coordinate Haar measure on the Cho residue branch. -/

noncomputable section

open Filter MeasureTheory MeasureTheory.Measure Set TopologicalSpace
open scoped BigOperators ENNReal Topology

namespace LocalDensityMass.FiniteExtension

open LocalDensityMass.Manuscript.Section07

universe u

local instance choBranchHaar_primeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
variable (F : Type u) [Field F] [Algebra ℚ_[2] F] [FiniteDimensional ℚ_[2] F]
local instance choBranchHaar_charZero : CharZero F := charZero F
local instance choBranchHaar_normedField : NontriviallyNormedField F := normedFieldStructure F
local instance choBranchHaar_ultrametric : IsUltrametricDist F := ultrametric F
local instance choBranchHaar_proper : ProperSpace F := proper F
local instance choBranchHaar_dvr : IsDiscreteValuationRing (Integers F) := (integer_facts F).2.1
local instance choBranchHaar_residueFintype : Fintype (Residue F) := residueFintype F
local instance choBranchHaar_residueCharTwo : CharP (Residue F) 2 := residue_charTwo F
local instance choBranchHaar_compactIntegers : CompactSpace (Integers F) := NormedDyadicField.integer_compact F
local instance choBranchHaar_adicComplete : IsAdicComplete (IsLocalRing.maximalIdeal (Integers F)) (Integers F) :=
  integer_isAdicComplete F

variable {n : ℕ} (L : BasedLattice (Integers F) F n) (m : ℕ)

/-- The pushforward of normalized coordinate Haar, scaled by the depth-one
weight, is the unique finite Borel measure with the prescribed absolute
cylinder masses on the Cho branch. -/
theorem finiteExtension_BranchCoordinateHaarMeasure
    (hm : L.geometricDilatationStage_identityDefect (base F) 0 ≤ m)
    (z : L.wholeRhoFibreRing (base F) →ₐ[Integers F]
      CongruenceRing (base F).uniformizer 1) :
    let A := Integers F
    let D := base F
    let C := L.wholeRhoFibreRing D
    let R := CongruenceRing D.uniformizer
    let red (k : ℕ) : A →ₐ[A] R k := Ideal.Quotient.mkₐ A (Ideal.span {D.uniformizer ^ k})
    let s := D.densityQuotientReductionLE
    let X := {x : C →ₐ[A] A // (red 1).comp x = z}
    let rho (k : ℕ) (x : X) := (red (k + 1)).comp x.val
    let d := n * (n - 1) / 2
    let V := Fin d → A
    let q := Nat.card (Residue F)
    letI : MeasurableSpace V := borel V
    letI : BorelSpace V := ⟨rfl⟩
    let μ := addHaarMeasure (⊤ : PositiveCompacts V)
    letI : UniformSpace X := reductionUniformSpace rho
    letI : MeasurableSpace X := borel X
    ∀ x₀ : X, ∃ N : V ≃ X,
      N 0 = x₀ ∧ Measurable N ∧
      let ν := ((q : ℝ≥0∞) ^ d)⁻¹ • Measure.map N μ
      let Prescribed (τ : Measure X) := ∀ (k : ℕ) (p : C →ₐ[A] R (k + 1)),
        (s 1 (k + 1) (Nat.succ_pos k)).comp p = z →
          τ {x | rho k x = p} = ENNReal.ofReal (((q : ℝ) ^ ((k + 1) * d))⁻¹)
      IsFiniteMeasure ν ∧ Prescribed ν ∧
        ∀ (τ : Measure X), Prescribed τ → τ = ν := by
  classical
  intro A D C R red s X rho d V q μ x₀
  let : MeasurableSpace V := borel V
  let : BorelSpace V := ⟨rfl⟩
  let : UniformSpace X := reductionUniformSpace rho
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  let I := ULift.{u} (Fin d)
  let lift (T : Type u) : (Fin d → T) ≃ (I → T) :=
    Equiv.arrowCongr (Equiv.ulift : I ≃ Fin d).symm (Equiv.refl T)
  obtain ⟨N, E, hZero, hIntegral, _⟩ :=
    L.density_CylinderFiniteParameters D m hm 1 Nat.one_pos z x₀
  let f : V ≃ X := (lift A).trans N
  let K (j : ℕ) (p : C →ₐ[A] R j) : Set X := {x | (red j).comp x.val = p}
  have reduce (j k : ℕ) (h : j ≤ k) (x : C →ₐ[A] A) :
      (s j k h).comp ((red k).comp x) = (red j).comp x := AlgHom.ext fun _ => rfl
  have hFibre (j : ℕ) (hj : 0 < j) (p : C →ₐ[A] R j) :
      MeasurableSet (f ⁻¹' K j p) ∧
      ((s 1 j hj).comp p = z →
        μ (f ⁻¹' K j p) = ((q : ℝ≥0∞) ^ ((j - 1) * d))⁻¹) := by
    obtain ⟨a, rfl⟩ : ∃ a, j = 1 + a := ⟨j - 1, by omega⟩
    by_cases hp : (s 1 (1 + a) hj).comp p = z
    · let t : Fin d → R a := (lift (R a)).symm ((E a).symm ⟨p, hp⟩)
      have ht : (E a (lift (R a) t)).val = p := by
        dsimp only [t]
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      have hEq : f ⁻¹' K (1 + a) p = {v : V | (fun i => red a (v i)) = t} := by
        ext v
        change (red (1 + a)).comp (N (lift A v)).val = p ↔ (fun i => red a (v i)) = t
        rw [← hIntegral a (lift A v), ← ht]
        change (E a (lift (R a) (fun i => red a (v i)))).val =
          (E a (lift (R a) t)).val ↔ _
        rw [Subtype.val_injective.eq_iff, (E a).injective.eq_iff, (lift (R a)).injective.eq_iff]
      let : Finite (R a) := D.quotient_finite a
      rw [hEq]
      refine ⟨(coordinateQuotient_fibre_isClopen (D.uniformizer ^ a) t).isClosed.measurableSet, ?_⟩
      intro _
      rw [show 1 + a - 1 = a by omega]
      exact finiteExtension_coordinateHaar_cylinder_mass F d a t
    · have hEmpty : f ⁻¹' K (1 + a) p = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.2
        intro v hv
        change (red (1 + a)).comp (f v).val = p at hv
        apply hp
        rw [← hv, reduce]
        exact (f v).property
      exact ⟨hEmpty.symm ▸ MeasurableSet.empty, fun h => (hp h).elim⟩
  let : ∀ k, Finite (C →ₐ[A] R (k + 1)) := fun k => L.density_Point_finite D (k + 1)
  have nested (j k : ℕ) (h : j ≤ k) (x y : X) (hxy : rho k x = rho k y) :
      rho j x = rho j y := by
    change (red (j + 1)).comp x.val = (red (j + 1)).comp y.val
    rw [← reduce (j + 1) (k + 1) (Nat.succ_le_succ h) x.val,
      ← reduce (j + 1) (k + 1) (Nat.succ_le_succ h) y.val]
    exact congrArg ((s (j + 1) (k + 1) (Nat.succ_le_succ h)).comp) hxy
  obtain ⟨hBasis, hBorel, _⟩ := reductionCylinders_borel rho nested
  have hf : Measurable f := by
    change @Measurable V X _ (borel X) f
    rw [hBorel]
    apply measurable_generateFrom
    rintro _ ⟨⟨k, p⟩, rfl⟩
    exact (hFibre (k + 1) (Nat.succ_pos k) p).1
  refine ⟨f, ?_, hf, ?_⟩
  · change N (fun _ => 0) = x₀
    exact hZero
  let ν : Measure X := ((q : ℝ≥0∞) ^ d)⁻¹ • Measure.map f μ
  have hq : 0 < q := Nat.card_pos (α := Residue F)
  have hQ : 0 < (q : ℝ≥0∞) := Nat.cast_pos.mpr hq
  have hqReal : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have hFinite : IsFiniteMeasure ν := by
    have hμ : μ univ = 1 := addHaarMeasure_self
    constructor
    rw [show ν univ = _ from Measure.smul_apply _ _ _, Measure.map_apply hf MeasurableSet.univ,
      Set.preimage_univ, hμ, smul_eq_mul, mul_one]
    exact ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr (pow_ne_zero _ hQ.ne'))
  have hMass (k : ℕ) (p : C →ₐ[A] R (k + 1)) (hp : (s 1 (k + 1) (Nat.succ_pos k)).comp p = z) :
      ν {x | rho k x = p} = ENNReal.ofReal (((q : ℝ) ^ ((k + 1) * d))⁻¹) := by
    rw [show ν {x | rho k x = p} = _ from Measure.smul_apply _ _ _,
      Measure.map_apply hf ((hBasis.isOpen ⟨⟨k, p⟩, rfl⟩).measurableSet)]
    change _ • μ (f ⁻¹' K (k + 1) p) = _
    rw [(hFibre (k + 1) (Nat.succ_pos k) p).2 hp, Nat.add_sub_cancel,
      ENNReal.ofReal_inv_of_pos (pow_pos hqReal _), ENNReal.ofReal_pow hqReal.le, ENNReal.ofReal_natCast,
      smul_eq_mul, Nat.add_mul, one_mul, pow_add,
      ENNReal.mul_inv (Or.inl (pow_ne_zero _ hQ.ne')) (Or.inr (pow_ne_zero _ hQ.ne')), mul_comm]
  refine ⟨hFinite, hMass, ?_⟩
  intro τ hPrescribed
  let : IsFiniteMeasure ν := hFinite
  symm
  apply L.density_Cylinder_borelMeasure_ext D z ν τ
  intro k p hp
  exact (hMass k p hp).trans (hPrescribed k p hp).symm

end LocalDensityMass.FiniteExtension
