import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.GramTubeVolumeComparison
import LocalDensityMass.LocalDensity.Odd.GramTransverseSeparatedTranslates
import Mathlib.Topology.MetricSpace.Ultra.Pi

/-! The square-root correction gives a uniform displacement bound for
the integral Gram-tube projection in the volume comparison of
`eq:smooth-model-density`. -/

noncomputable section

open Filter Metric Set
open scoped Matrix.Norms.Elementwise Topology

namespace LocalDensityMass.Manuscript.Section08

open FiniteExtension GramTubeSupport
open LocalDensity.Odd.GramTransverseCoordinates (norm_mul_le_of_entries_le_one)

local instance relativeFitPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

variable (K : Type*) [Field K] [Algebra ℚ_[2] K] [FiniteDimensional ℚ_[2] K]

attribute [local instance] LocalDensityMass.FiniteExtension.normedFieldStructure
local instance relativeFitCharZero : CharZero K := FiniteExtension.charZero K
local instance relativeFitComplete : CompleteSpace K := complete_field K
local instance relativeFitUltrametric : IsUltrametricDist K := ultrametric K
local instance relativeFitProper : ProperSpace K := proper K
local instance relativeFitDVR : IsDiscreteValuationRing (Integers K) := (integer_facts K).2.1
local instance relativeFitResidueFintype : Fintype (Residue K) := residueFintype K
local instance relativeFitResidueCharTwo : CharP (Residue K) 2 := residue_charTwo K

variable {n : ℕ} (L : BasedLattice (Integers K) K n)

local notation "A" => Integers K
local notation "π" => DyadicBase.uniformizer (base K)
local notation "p" => (Subring.subtype A π)
local notation "I" => IsLocalRing.maximalIdeal A
local notation "J" => RingHom.mapMatrix (m := Fin n) (Subring.subtype A)
local notation "M" => Matrix (Fin n) (Fin n) K
local notation "S" => J L.gram
local notation "E" => dyadicGramRelativeTubeProduct K L
local notation "Depth" => (dyadicGramRelativeTubeValuation K L + 2 * DyadicBase.ramificationIndex (base K) + 1)
local notation "hna" => (isNonarchimedean_spectralNorm (K := ℚ_[2]) (L := K))

private theorem entry_norm_le_of_ideal_pow {r : ℕ} {a : A} (ha : a ∈ I ^ r) :
    ‖(a : K)‖ ≤ ‖p‖ ^ r := by
  have h : a ∈ ((I ^ r : Ideal A) : Set A) := ha
  rw [NormedDyadicField.maximalIdeal_pow_eq_closedBall K π
    (base K).uniformizer_irreducible r, mem_closedBall, dist_zero_right] at h
  exact h

private theorem completion_norm_le (r : ℕ) (y : RelativeGramErrorPoints K (n := n) r) :
    ‖J (BasedLattice.gramSymmOfUpper y.val)‖ ≤ ‖p‖ ^ r := by
  apply (Matrix.norm_le_iff (pow_nonneg (norm_nonneg p) r)).mpr
  intro i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, BasedLattice.gramSymmOfUpper,
    Matrix.of_apply]
  split
  · exact entry_norm_le_of_ideal_pow K (y.property ⟨(i, j), ‹i ≤ j›⟩)
  · exact entry_norm_le_of_ideal_pow K (y.property ⟨(j, i), (not_le.mp ‹¬ i ≤ j›).le⟩)

private theorem correction_zero :
    gramTubeCorrection hna p (uniformizer_norm_lt_one K) S 0 = 1 := by
  let U := squareStepRoot (n := n) hna p (uniformizer_norm_lt_one K) (0 : M)
  have hball : (0 : M) ∈ closedBall 0 1 := mem_closedBall_self zero_le_one
  obtain ⟨hU, hSq⟩ := squareStepRoot_spec hna p (uniformizer_norm_lt_one K) hball
  change U ∈ closedBall 0 1 at hU
  change squareStep p U = 0 at hSq
  have hEntry : ∀ i j, ‖U i j‖ ≤ 1 := by
    intro i j
    exact (Matrix.norm_entry_le_entrywise_sup_norm U).trans (by
      simpa only [mem_closedBall, dist_zero_right] using hU)
  have hEq : U = -(p • (U * U)) := eq_neg_of_add_eq_zero_left hSq
  have hLe : ‖U‖ ≤ ‖p‖ * ‖U‖ := by
    calc
      ‖U‖ = ‖p‖ * ‖U * U‖ := by
        conv_lhs => rw [hEq, norm_neg, norm_smul]
      _ ≤ ‖p‖ * ‖U‖ := mul_le_mul_of_nonneg_left
        (norm_mul_le_of_entries_le_one hna hEntry) (norm_nonneg _)
  have hZero : U = 0 := by
    by_contra hne
    have hlt := mul_lt_mul_of_pos_right (uniformizer_norm_lt_one K) (norm_pos_iff.mpr hne)
    exact (not_lt_of_ge hLe) (by simpa only [one_mul] using hlt)
  unfold gramTubeCorrection
  rw [map_zero]
  change 1 + ((2 : K) * p) • U = 1
  rw [hZero, smul_zero, add_zero]

private theorem continuousAt_norm_pow_bound {F : Type*} [NormedAddCommGroup F]
    (f : F → F) (hf : ContinuousAt f 0) {q t : ℝ}
    (hqn : 0 ≤ q) (hql : q < 1) (ht : 0 < t) :
    ∃ depth : ℕ, ∀ r ≥ depth, ∀ x : F, ‖x‖ ≤ q ^ r → ‖f x - f 0‖ ≤ t := by
  obtain ⟨ε, hε, hSmall⟩ := Metric.continuousAt_iff.mp hf t ht
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hqn hql
  obtain ⟨d, hd⟩ := eventually_atTop.mp (hpow.eventually (gt_mem_nhds hε))
  refine ⟨d, fun r hr x hx => ?_⟩
  have hNear : dist x 0 < ε := by
    rw [dist_zero_right]
    exact hx.trans_lt (hd r hr)
  have hDist : dist (f x) (f 0) < t := hSmall hNear
  rw [dist_eq_norm] at hDist
  exact hDist.le

private theorem correction_norm_eventually {t : ℝ} (ht : 0 < t) :
    ∃ depth : ℕ, ∀ r ≥ depth, ∀ y : RelativeGramErrorPoints K (n := n) r,
      ‖J (correctionBall K L y) - 1‖ ≤ t := by
  let R : M → M := gramTubeCorrection hna p (uniformizer_norm_lt_one K) S
  have hR : Continuous R := gramTubeCorrection_continuous hna p (uniformizer_norm_lt_one K) S
  have hR0 : R 0 = 1 := correction_zero K L
  obtain ⟨d, hd⟩ := continuousAt_norm_pow_bound R hR.continuousAt
    (norm_nonneg p) (uniformizer_norm_lt_one K) ht
  refine ⟨d, fun r hr y => ?_⟩
  let Y := BasedLattice.gramSymmOfUpper y.val
  have hY : ‖J Y‖ ≤ ‖p‖ ^ r := completion_norm_le K r y
  have hMap : J (correctionBall K L y) = R (J Y) := integralCorrection_map K L Y
  rw [hMap, ← hR0]
  exact hd r hr (J Y) hY

/-- Every point of a sufficiently deep tube is uniformly close to its
isometry factor under the Gram-tube product homeomorphism. -/
theorem relativeGramTubeProduct_distance_eventually {t : ℝ} (ht : 0 < t) :
    ∃ depth : ℕ, ∀ r ≥ depth, ∀ (hr : Depth ≤ r) (x : RelativeGramTubePoints K L r),
      dist (J x.val) (J (E r hr x).1.val) ≤ t := by
  obtain ⟨d, hd⟩ := correction_norm_eventually K L ht
  refine ⟨d, fun r hr hDepth x => ?_⟩
  let g := (E r hDepth x).1
  let y := (E r hDepth x).2
  have hProd : g.val * correctionBall K L y = x.val :=
    congrArg (fun z : RelativeGramTubePoints K L r => z.val) ((E r hDepth).symm_apply_apply x)
  have hEntry : ∀ i j, ‖(J g.val) i j‖ ≤ 1 := fun i j =>
    (NormedDyadicField.integer_mem_iff K _).mp (g.val i j).property
  change dist (J x.val) (J g.val) ≤ t
  rw [dist_eq_norm]
  have hDiff : J x.val - J g.val = J g.val * (J (correctionBall K L y) - 1) := by
    rw [mul_sub, mul_one, ← map_mul, hProd]
  rw [hDiff]
  exact (norm_mul_le_of_entries_le_one hna hEntry).trans (hd r hr y)

end LocalDensityMass.Manuscript.Section08
