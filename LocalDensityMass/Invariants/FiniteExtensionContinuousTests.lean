import LocalDensityMass.Invariants.FiniteExtensionResidueBranchCompact
import LocalDensityMass.Invariants.CylinderUniformContinuity
import Mathlib.Topology.Algebra.Indicator
import Mathlib.Topology.UniformSpace.HeineCantor

/-! Continuous and clopen tests on the compact Cho branch. -/

noncomputable section

open scoped BigOperators Topology
open Filter Set

namespace LocalDensityMass.Manuscript.Section07

/-- A clopen subset of a compact space with nested reduction uniformity
is the inverse image of its image at one depth. -/
theorem clopen_eq_preimage_reductionImage {X : Type*} {R : ℕ → Type*}
    (red : ∀ k, X → R k)
    (nested : ∀ j r, j ≤ r → ∀ x y, red r x = red r y → red j x = red j y) :
    letI : UniformSpace X := reductionUniformSpace red
    [CompactSpace X] → ∀ U : Set X, IsClopen U →
      ∃ k, U = red k ⁻¹' (red k '' U) := by
  let : UniformSpace X := reductionUniformSpace red
  intro hCompact U hU
  let test := U.indicator (fun _ : X => (1 : ℝ))
  have hc : Continuous test := hU.continuous_indicator continuous_const
  have huc := CompactSpace.uniformContinuous_of_continuous hc
  obtain ⟨k, hk⟩ := (uniformContinuous_reduction_iff red nested test).mp huc
    (1 / 2) (by norm_num)
  refine ⟨k, Set.Subset.antisymm (fun x hx => ⟨x, hx, rfl⟩) ?_⟩
  intro x hx
  obtain ⟨y, hy, heq⟩ := hx
  by_contra hnot
  have h := hk y x heq
  norm_num [test, Set.indicator_of_mem hy, Set.indicator_of_notMem hnot] at h

end LocalDensityMass.Manuscript.Section07

namespace LocalDensityMass.FiniteExtension

open LocalDensityMass.Manuscript.Section07

universe uC

local instance finiteExtensionContinuousTestsInst1 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
variable (F : Type uC) [Field F] [Algebra ℚ_[2] F] [FiniteDimensional ℚ_[2] F]
local instance finiteExtensionContinuousTestsInst2 : CharZero F := charZero F
local instance finiteExtensionContinuousTestsInst3 : NontriviallyNormedField F := normedFieldStructure F
local instance finiteExtensionContinuousTestsInst4 : IsUltrametricDist F := ultrametric F
local instance finiteExtensionContinuousTestsInst5 : ProperSpace F := proper F
local instance finiteExtensionContinuousTestsInst6 : IsDiscreteValuationRing (Integers F) := (integer_facts F).2.1
local instance finiteExtensionContinuousTestsInst7 : Fintype (Residue F) := residueFintype F
local instance finiteExtensionContinuousTestsInst8 : CharP (Residue F) 2 := residue_charTwo F
local instance finiteExtensionContinuousTestsInst9 : IsAdicComplete (IsLocalRing.maximalIdeal (Integers F)) (Integers F) :=
  integer_isAdicComplete F

variable {n : ℕ} (L : BasedLattice (Integers F) F n) (m : ℕ)

/-- Continuous real tests have a common weighted sampling limit. For
a clopen indicator the weighted sum is exact at all sufficiently fine
depths, with the value determined by its finite set of labels. -/
theorem finiteExtension_Cylinder_continuousTests :
    let D := base F
    let B := L.wholeRhoFibreRing D
    let A := Integers F
    let R := CongruenceRing D.uniformizer
    let s := D.densityQuotientReductionLE
    let red (r : ℕ) := Ideal.Quotient.mkₐ A (Ideal.span {D.uniformizer ^ r})
    ∀ (_ : L.geometricDilatationStage_identityDefect D 0 ≤ m) (z : B →ₐ[A] R 1),
      let Q (k : ℕ) := B →ₐ[A] R (k + 1)
      let P (k : ℕ) := {p : Q k // (s 1 (k + 1) (Nat.succ_pos k)).comp p = z}
      let X := {x : B →ₐ[A] A // (red 1).comp x = z}
      let rho (k : ℕ) (x : X) := (red (k + 1)).comp x.val
      let Sample (k : ℕ) := {a : P k → X // ∀ p, rho k (a p) = p.val}
      let d := n * (n - 1) / 2
      let q := (Nat.card (Residue F) : ℝ)
      let uX := reductionUniformSpace rho
      let value (f : X → ℝ) (k : ℕ) (a : Sample k) : ℝ :=
        letI : Finite (Q k) := L.density_Point_finite D (k + 1)
        letI : Fintype (P k) := Fintype.ofFinite _
        (∑ p : P k, f (a.val p)) / q ^ ((k + 1) * d)
      Nonempty (∀ k, Sample k) ∧
      (∀ (f : X → ℝ), @Continuous X ℝ uX.toTopologicalSpace inferInstance f →
        ∃ l : ℝ, ∀ a : ∀ k, Sample k,
        Tendsto (fun k => value f k (a k)) atTop (𝓝 l)) ∧
      (∀ U : Set X, @IsClopen X uX.toTopologicalSpace U → ∃ k : ℕ, ∃ S : Finset (Q k),
        U = rho k ⁻¹' (↑S : Set (Q k)) ∧
        (∀ p ∈ S, (s 1 (k + 1) (Nat.succ_pos k)).comp p = z) ∧
        ∀ j, k ≤ j → ∀ a : Sample j,
          value (U.indicator (fun _ => 1)) j a = (S.card : ℝ) / q ^ ((k + 1) * d)) := by
  classical
  intro D B A R s red hm z Q P X rho Sample d q uX value
  let : UniformSpace X := uX
  let : CompactSpace X := finiteExtension_ResidueBranch_compactSpace F L m hm z
  let : ∀ k, Finite (Q k) := fun k => L.density_Point_finite D (k + 1)
  let : ∀ k, Fintype (Q k) := fun _ => Fintype.ofFinite _
  let : ∀ k, Fintype (P k) := fun _ => Fintype.ofFinite _
  obtain ⟨hSamples, hLimit⟩ := L.density_Cylinder_sampleLimit_of_uniformContinuous D m hm z
  refine ⟨hSamples, fun f hf => hLimit f (CompactSpace.uniformContinuous_of_continuous hf), ?_⟩
  have factor (i j : ℕ) (h : i ≤ j) : (s i j h).comp (red j) = red i :=
    AlgHom.ext fun _ => rfl
  have nested (k j : ℕ) (h : k ≤ j) (x y : X) (hxy : rho j x = rho j y) :
      rho k x = rho k y := by
    change (red (k + 1)).comp x.val = (red (k + 1)).comp y.val
    rw [← factor _ _ (Nat.succ_le_succ h), AlgHom.comp_assoc, AlgHom.comp_assoc]
    exact congrArg (fun p => (s (k + 1) (j + 1) (Nat.succ_le_succ h)).comp p) hxy
  intro U hU
  obtain ⟨k, hk⟩ := clopen_eq_preimage_reductionImage rho nested U hU
  have hf := (rho k '' U).toFinite
  let S := hf.toFinset
  have hSet : U = rho k ⁻¹' (↑S : Set (Q k)) := by
    exact hk.trans (congrArg (Set.preimage (rho k)) hf.coe_toFinset.symm)
  have hSupport (p : Q k) (hp : p ∈ S) : (s 1 (k + 1) (Nat.succ_pos k)).comp p = z := by
    obtain ⟨x, _, rfl⟩ := hf.mem_toFinset.mp hp
    change (s 1 (k + 1) (Nat.succ_pos k)).comp ((red (k + 1)).comp x.val) = z
    rw [← AlgHom.comp_assoc, factor]
    exact x.property
  refine ⟨k, S, hSet, hSupport, ?_⟩
  intro j hj a
  let t := s (k + 1) (j + 1) (Nat.succ_le_succ hj)
  let test (p : Q k) : ℝ := if p ∈ S then 1 else 0
  have hcompat : (s 1 (k + 1) (Nat.succ_pos k)).comp t = s 1 (j + 1) (Nat.succ_pos j) := by
    ext x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl
  have hSample (p : P j) : rho k (a.val p) = t.comp p.val := by
    rw [← a.property p]
    change (red (k + 1)).comp (a.val p).val =
      t.comp ((red (j + 1)).comp (a.val p).val)
    rw [← AlgHom.comp_assoc, factor]
  have hIndicator (p : P j) : U.indicator (fun _ => 1) (a.val p) = test (t.comp p.val) := by
    rw [hSet]
    simp only [Set.indicator, mem_preimage, hSample, test, Finset.mem_coe]
  have hSum : (∑ p : P j, test (t.comp p.val)) = ∑ p : Q j, test (t.comp p) := by
    let branch (p : Q j) := (s 1 (j + 1) (Nat.succ_pos j)).comp p = z
    calc
      _ = ∑ p ∈ Finset.univ.filter branch, test (t.comp p) :=
        (Finset.sum_subtype _ (by simp [branch]) (fun p => test (t.comp p))).symm
      _ = _ := by
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro p _ hp
        have hnot (ht : t.comp p ∈ S) : False := by
          apply hp
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have hz := hSupport (t.comp p) ht
          rw [← AlgHom.comp_assoc, hcompat] at hz
          exact hz
        change (if t.comp p ∈ S then (1 : ℝ) else 0) = 0
        simpa using hnot
  change (∑ p : P j, U.indicator (fun _ => 1) (a.val p)) / q ^ ((j + 1) * d) = _
  simp_rw [hIndicator]
  rw [hSum, L.density_Cylinder_sum_refine D
    (k + 1) (j + 1) (Nat.succ_pos k) (Nat.succ_le_succ hj) test]
  congr 1
  rw [show (∑ p : Q k, test p) = ∑ _p ∈ S, (1 : ℝ) from Finset.sum_ite_mem_eq S _]
  simp

end LocalDensityMass.FiniteExtension
