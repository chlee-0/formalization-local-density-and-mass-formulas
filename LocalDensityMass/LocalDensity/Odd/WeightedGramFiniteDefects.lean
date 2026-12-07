import LocalDensityMass.LocalDensity.Odd.WeightedGramCorrection

/-! The right correction restricted to the ordinary Gram congruence. -/

noncomputable section

open LocalDensityMass
open scoped Matrix

namespace LocalDensity.Odd.JordanBasis

variable {A F : Type*} [CommRing A] [IsDomain A] [Field F]
  [Algebra A F] [IsFractionRing A F] {n : ℕ}
  {L : BasedLattice A F n} {π : A} (J : JordanBasis L π)
  {R : Type*} [CommRing R] [Algebra A R]

local notation "B" => J.WeightedEndCoordinates R
local notation "t" => algebraMap A R π

/-- The exact kernel of restoring the Gram weights, applied to normalized rows. -/
def AdmissibleWeightedGramDefect (E : B) : Prop :=
  ∀ (i j : J.ScaleIndex) (a : J.ScaleFiber i) (b : J.ScaleFiber j),
    t ^ max i.val j.val * J.weightedEndEntries E i j a b = 0

/-- The condition on the independent coordinates is exactly the ordinary Gram
equation on the weighted matrix in the grouped basis. -/
theorem admissibleWeightedGramDefect_iff (X : B) :
    J.AdmissibleWeightedGramDefect (J.weightedGramDefect X) ↔
      (J.weightedEnd (J.weightedEndEntries X))ᵀ * J.groupedGram R *
        J.weightedEnd (J.weightedEndEntries X) = J.groupedGram R := by
  let U := J.weightedEndEntries X
  have hOriginal :
      J.weightedGram (J.originalDividedGram : J.BlockCoordinates R) = J.groupedGram R := by
    rw [originalDividedGram, J.weightedGram_dividedGram, J.weightedEnd_blockIdentity,
      Matrix.transpose_one, one_mul, mul_one]
  change J.AdmissibleWeightedGramDefect (J.weightedGramDefect X) ↔
    (J.weightedEnd U)ᵀ * J.groupedGram R * J.weightedEnd U = J.groupedGram R
  rw [← J.weightedGram_dividedGram]
  have entry (i j : J.ScaleIndex) (a : J.ScaleFiber i) (b : J.ScaleFiber j) :
      J.weightedGram (J.dividedGram U) ⟨i, a⟩ ⟨j, b⟩ - J.groupedGram R ⟨i, a⟩ ⟨j, b⟩ =
        algebraMap A R (J.unit a.val : A) *
          (t ^ max i.val j.val * J.weightedEndEntries (J.weightedGramDefect X) i j a b) := by
    rw [← hOriginal, J.weightedGramDefect_apply]
    change t ^ max i.val j.val * J.dividedGram U i j a b -
      t ^ max i.val j.val * J.originalDividedGram i j a b = _
    have hunit : algebraMap A R (J.unit a.val : A) *
        algebraMap A R (↑(J.unit a.val)⁻¹ : A) = 1 := by
      rw [← map_mul]
      simp only [Units.mul_inv, map_one]
    rw [← mul_sub]
    change t ^ max i.val j.val * (J.dividedGram U i j a b - J.originalDividedGram i j a b) =
      algebraMap A R (J.unit a.val : A) *
        (t ^ max i.val j.val * (algebraMap A R (↑(J.unit a.val)⁻¹ : A) *
          (J.dividedGram U i j a b - J.originalDividedGram i j a b)))
    rw [mul_left_comm (algebraMap A R (J.unit a.val : A)), ← mul_assoc
      (algebraMap A R (J.unit a.val : A)), hunit, one_mul]
  constructor
  · intro h
    funext ⟨i, a⟩ ⟨j, b⟩
    exact sub_eq_zero.mp (by rw [entry, h i j a b, mul_zero])
  · intro h i j a b
    have hz := congrArg (fun M : Matrix J.GroupedIndex J.GroupedIndex R => M ⟨i, a⟩ ⟨j, b⟩) h
    have hp := (entry i j a b).symm.trans (sub_eq_zero.mpr hz)
    have hc := congrArg (fun x : R => algebraMap A R (↑(J.unit a.val)⁻¹ : A) * x) hp
    change algebraMap A R (↑(J.unit a.val)⁻¹ : A) *
      (algebraMap A R (J.unit a.val : A) *
        (t ^ max i.val j.val * J.weightedEndEntries (J.weightedGramDefect X) i j a b)) =
      algebraMap A R (↑(J.unit a.val)⁻¹ : A) * 0 at hc
    rw [mul_zero, ← mul_assoc, ← map_mul] at hc
    simpa only [Units.inv_mul, map_one, one_mul] using hc

/-- A common scalar depth for all admissible entries gives the polynomial bound
by central scalar multiplication in the weighted algebra. -/
theorem admissibleWeightedGramDefect_pow_eq_zero (depth k : ℕ)
    (hdepth : ∀ i j : J.ScaleIndex, ∀ x : R,
      t ^ max i.val j.val * x = 0 → ∃ y : R, x = t ^ depth * y)
    (hpower : t ^ (depth * (k + 1)) = 0)
    (E : B) (hE : J.AdmissibleWeightedGramDefect E) :
    E ^ (k + 1) = 0 := by
  choose y hy using fun i j a b => hdepth i j _ (hE i j a b)
  let Y : B := fun i j a b => y i j a b
  have hEY : E = t ^ depth • Y := by
    change J.weightedEndEntries E = J.weightedEndEntries (t ^ depth • Y)
    funext i j a b
    exact hy i j a b
  rw [hEY, J.weightedEndCoordinates_smul_pow, ← pow_mul, hpower, zero_smul]

/-- On the weighted determinant open, the right correction identifies
the ordinary Gram congruence with a stabilizer and its full admissible defect. -/
def weightedGramOrdinaryCorrectionEquiv {half : R} (hhalf : half + half = 1)
    (depth k : ℕ)
    (hdepth : ∀ i j : J.ScaleIndex, ∀ x : R,
      t ^ max i.val j.val * x = 0 → ∃ y : R, x = t ^ depth * y)
    (hpower : t ^ (depth * (k + 1)) = 0) :
    {X : B // IsUnit (J.weightedUnitDet (J.weightedEndEntries X)) ∧
      (J.weightedEnd (J.weightedEndEntries X))ᵀ * J.groupedGram R *
        J.weightedEnd (J.weightedEndEntries X) = J.groupedGram R} ≃
    {U : J.BlockCoordinates R // J.IsGramStabilizer U} ×
      {E : B // J.weightedAdjoint (J.weightedEndEntries E) = J.weightedEndEntries E ∧
        J.AdmissibleWeightedGramDefect E} := by
  let e := J.weightedGramCorrectionEquiv hhalf k
  let input (X : {X : B // IsUnit (J.weightedUnitDet (J.weightedEndEntries X)) ∧
      (J.weightedEnd (J.weightedEndEntries X))ᵀ * J.groupedGram R *
        J.weightedEnd (J.weightedEndEntries X) = J.groupedGram R}) :
      J.WeightedGramCorrectionInputs R k :=
    ⟨X.val, X.property.1, J.admissibleWeightedGramDefect_pow_eq_zero depth k hdepth hpower _
      ((J.admissibleWeightedGramDefect_iff X.val).mpr X.property.2)⟩
  let defect (E : {E : B // J.weightedAdjoint (J.weightedEndEntries E) =
      J.weightedEndEntries E ∧ J.AdmissibleWeightedGramDefect E}) :
      J.WeightedGramCorrectionDefects R k :=
    ⟨E.val, E.property.1, J.admissibleWeightedGramDefect_pow_eq_zero depth k hdepth hpower
      E.val E.property.2⟩
  refine
    { toFun := fun X =>
        let Y := e (input X)
        (Y.1, ⟨Y.2.val, Y.2.property.1, ?_⟩)
      invFun := fun Y =>
        let X := e.symm (Y.1, defect Y.2)
        ⟨X.val, X.property.1, (J.admissibleWeightedGramDefect_iff X.val).mp ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · exact (J.admissibleWeightedGramDefect_iff X.val).mpr X.property.2
  · have h := congrArg (fun w => w.2.val) (e.apply_symm_apply (Y.1, defect Y.2))
    change J.weightedGramDefect (e.symm (Y.1, defect Y.2)).val = Y.2.val at h
    rw [h]
    exact Y.2.property.2
  · intro X
    apply Subtype.ext
    change (e.symm (e (input X))).val = X.val
    exact congrArg Subtype.val (e.symm_apply_apply (input X))
  · intro Y
    have h := e.apply_symm_apply (Y.1, defect Y.2)
    apply Prod.ext
    · change (e (e.symm (Y.1, defect Y.2))).1 = Y.1
      exact congrArg Prod.fst h
    · apply Subtype.ext
      change (e (e.symm (Y.1, defect Y.2))).2.val = Y.2.val
      exact congrArg (fun w => w.2.val) h

end LocalDensity.Odd.JordanBasis
