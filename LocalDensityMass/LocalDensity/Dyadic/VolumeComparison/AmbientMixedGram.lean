import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.DyadicGramTubeIntegral
import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.DyadicGramTubeMatrixAnalytic
import LocalDensityMass.LocalDensity.Basic.GramMapDifferential
import LocalDensityMass.LocalDensity.Dyadic.Density

/-! The mixed map uses the square-step correction and the unscaled upper
entries of the Gram error. Its first jet uses the strict derivative of the
tangent coordinate at the chosen centre. -/

noncomputable section

open Metric Set
open scoped Matrix.Norms.Elementwise

namespace LocalDensityMass.Manuscript.Section08

open FiniteExtension GramTubeSupport LocalDensity.GramMapDifferential

local instance choMixedPrime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
variable (K : Type*) [Field K] [Algebra ℚ_[2] K] [FiniteDimensional ℚ_[2] K]
attribute [local instance] LocalDensityMass.FiniteExtension.normedFieldStructure
local instance choMixedCharZero : CharZero K := charZero K
local instance choMixedComplete : CompleteSpace K := complete_field K
local instance choMixedDVR : IsDiscreteValuationRing (Integers K) := (integer_facts K).2.1
local instance choMixedResidueFintype : Fintype (Residue K) := residueFintype K
local instance choMixedResidueCharTwo : CharP (Residue K) 2 := residue_charTwo K

private abbrev mixedUniformizer : Integers K := (base K).uniformizer

variable {n : ℕ}
local notation "M" => Matrix (Fin n) (Fin n) K
local notation "U" => BasedLattice.GramUpperIndex n
local notation "V" => U → K
local notation "W" => Fin (orthogonalDimension n) → K
local notation "p" => Subring.subtype (Integers K) (mixedUniformizer K)
local notation "hna" => (isNonarchimedean_spectralNorm (K := ℚ_[2]) (L := K))

private abbrev correction (S : M) : M → M :=
  gramTubeCorrection hna p (uniformizer_norm_lt_one K) S

private theorem correction_zero (S : M) : correction K S 0 = 1 := by
  let R := squareStepRoot hna p (uniformizer_norm_lt_one K) (0 : M)
  have hspec : R ∈ closedBall 0 1 ∧ squareStep p R = 0 :=
    squareStepRoot_spec hna p (uniformizer_norm_lt_one K) (mem_closedBall_self zero_le_one)
  have hR : ‖R‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hspec.1
  have hRR : ‖R * R‖ ≤ ‖R‖ * ‖R‖ := by
    refine (Matrix.norm_le_iff (mul_nonneg (norm_nonneg _) (norm_nonneg _))).2 fun i j => ?_
    rw [Matrix.mul_apply]
    refine Finset.sum_induction _ (fun z : K => ‖z‖ ≤ ‖R‖ * ‖R‖)
      (fun a b ha hb => (hna a b).trans (max_le ha hb))
      (by simpa using mul_nonneg (norm_nonneg R) (norm_nonneg R)) fun k _ => ?_
    rw [norm_mul]
    exact mul_le_mul (Matrix.norm_entry_le_entrywise_sup_norm R)
      (Matrix.norm_entry_le_entrywise_sup_norm R) (norm_nonneg _) (norm_nonneg _)
  have hneg : R = -(p • (R * R)) := eq_neg_of_add_eq_zero_left hspec.2
  have hnorm : ‖R‖ = ‖p‖ * ‖R * R‖ := by
    simpa only [norm_neg, norm_smul] using congrArg norm hneg
  have hR0 : R = 0 := by
    by_contra hnonzero
    have hbound := (mul_le_mul_of_nonneg_left
      (hRR.trans (mul_le_of_le_one_right (norm_nonneg R) hR)) (norm_nonneg p))
    have hlt := mul_lt_mul_of_pos_right (uniformizer_norm_lt_one K) (norm_pos_iff.mpr hnonzero)
    rw [one_mul] at hlt
    exact (not_lt_of_ge (hnorm.le.trans hbound)) hlt
  change 1 + ((2 : K) * p) •
    squareStepRoot hna p (uniformizer_norm_lt_one K) (gramTubeNormalizedError p S 0) = 1
  rw [map_zero, show squareStepRoot hna p (uniformizer_norm_lt_one K) (0 : M) = 0 from hR0,
    smul_zero, add_zero]

/-- The isometry projection in the matrix embedding. -/
def choGramProjection (S X : M) : M :=
  X * (correction K S (gramError S X))⁻¹

@[simp] theorem choGramProjection_at_centre (S a : M) (ha : gramError S a = 0) :
    choGramProjection K S a = a := by
  rw [choGramProjection, ha, correction_zero]
  simp

private theorem gramError_analyticAt (S a : M) : AnalyticAt K (gramError S) a := by
  have hT : AnalyticAt K (Matrix.transpose : M → M) a :=
    analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mpr fun j =>
      matrixEntry_analyticAt K j i a
  exact (analyticAt_matrixProduct hna (analyticAt_matrixProduct hna hT analyticAt_const)
    analyticAt_id).sub analyticAt_const

private theorem inverseCorrection_analyticAt (S a : M) (ha : gramError S a = 0) :
    AnalyticAt K (fun X : M => (correction K S (gramError S X))⁻¹) a := by
  let R := correction K S
  let B := gramError S
  have hR : AnalyticAt K R (B a) := by
    change AnalyticAt K R (gramError S a)
    rw [ha]
    apply gramTubeCorrection_analyticAt
    rw [map_zero]
    exact mem_closedBall_self zero_le_one
  have hd : (R (B a)).det ≠ 0 := by
    change (correction K S (gramError S a)).det ≠ 0
    rw [ha, correction_zero, Matrix.det_one]
    exact one_ne_zero
  have hRB : AnalyticAt K (R ∘ B) a :=
    AnalyticAt.comp (f := B) (g := R) (x := a) hR (gramError_analyticAt K S a)
  exact AnalyticAt.comp (f := R ∘ B) (g := (Inv.inv : M → M)) (x := a)
    (matrixInverse_analyticAt K _ hd) hRB

theorem choGramProjection_analyticAt (S a : M) (ha : gramError S a = 0) :
    AnalyticAt K (choGramProjection K S) a := by
  change AnalyticAt K (fun X : M => X * (correction K S (gramError S X))⁻¹) a
  exact analyticAt_matrixProduct (f := fun X : M => X) hna analyticAt_id
    (inverseCorrection_analyticAt K S a ha)

/-- The upper Gram error used as the normal coordinate. -/
def choGramNormal (S X : M) : V :=
  fun q => gramError S X q.val.1 q.val.2

private def upperEntries : M →L[K] V :=
  ContinuousLinearMap.pi fun q =>
    (ContinuousLinearMap.proj q.val.2 : (Fin n → K) →L[K] K).comp
      (ContinuousLinearMap.proj q.val.1 : M →L[K] (Fin n → K))

/-- The centred tangent coordinate is applied after correction of the
Gram error. The second coordinate is the upper error. -/
def choGramMixed (S a : M) (t : M → W) (X : M) : W × V :=
  (t (choGramProjection K S X) - t a, choGramNormal K S X)

theorem choGramMixed_centred (S a : M) (t : M → W) (ha : gramError S a = 0) :
    choGramMixed K S a t a = 0 := by
  apply Prod.ext
  · change t (choGramProjection K S a) - t a = 0
    rw [choGramProjection_at_centre K S a ha, sub_self]
  · funext q
    change gramError S a q.val.1 q.val.2 = 0
    simp only [ha, Matrix.zero_apply]

theorem choGramMixed_normal (S a : M) (t : M → W) (X : M) :
    (choGramMixed K S a t X).2 = fun q =>
      (X.transpose * S * X - S) q.val.1 q.val.2 := rfl

/-- The first jet of the mixed chart on the matrices. -/
def choGramMixedJet (S a : M) (t' : M →L[K] W) : M →L[K] W × V :=
  (t'.comp (fderiv K (choGramProjection K S) a)).prod
    ((upperEntries K).comp (gramDerivative S a))

theorem choGramMixed_strictDerivative (S a : M) (t : M → W) (t' : M →L[K] W)
    (ha : gramError S a = 0) (ht : HasStrictFDerivAt t t' a) :
    HasStrictFDerivAt (choGramMixed K S a t) (choGramMixedJet K S a t') a := by
  have ht' : HasStrictFDerivAt t t' (choGramProjection K S a) := by
    rwa [choGramProjection_at_centre K S a ha]
  exact ((ht'.comp a (choGramProjection_analyticAt K S a ha).hasStrictFDerivAt).sub_const
    (t a)).prodMk ((upperEntries K).hasStrictFDerivAt.comp a (hasStrictFDerivAt_gramError S a))

section IntegralTube

local notation "A" => Integers K
local notation "J" => RingHom.mapMatrix (m := Fin n) (Subring.subtype (Integers K))

/-- The analytic projection agrees with the first component of the tube product on the integral matrices. -/
theorem choGramProjection_eq_tubeProduct (L : BasedLattice A K n) {b r : ℕ}
    (hDepth : b + 2 * (base K).ramificationIndex + 1 ≤ r)
    (hInv : gramInverseBound K L b) (X : DyadicGramTube K L r) :
    choGramProjection K (J L.gram) (J X.val) =
      J (dyadicGramTubeProduct K L hDepth hInv X).1.val := by
  have hm : gramError (J L.gram) (J X.val) = J (gramError L.gram X.val) := by
    change _ = J (X.val.transpose * L.gram * X.val - L.gram)
    rw [map_sub, map_mul, map_mul] <;> rfl
  let R := correctionBall K L (errorInTube K L X)
  have hR : J R = correction K (J L.gram) (gramError (J L.gram) (J X.val)) := by
    rw [hm]
    change J (integralCorrection K L (BasedLattice.gramSymmOfUpper
      (upperError K L X.val))) = _
    rw [completion_upperError, integralCorrection_map]
  change J X.val * (correction K (J L.gram) (gramError (J L.gram) (J X.val)))⁻¹ =
    J (X.val * R⁻¹)
  rw [← hR, map_mul, mapMatrix_inverse K _ (correctionBall_unit K L _)]

end IntegralTube

end LocalDensityMass.Manuscript.Section08
