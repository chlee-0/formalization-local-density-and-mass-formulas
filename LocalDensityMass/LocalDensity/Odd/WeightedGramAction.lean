import LocalDensityMass.LocalDensity.Odd.WeightedEndUnits

/-! Right pullback on the independent divided Gram coordinates and the
stabilizer of the Gram on test points. -/

noncomputable section

open LocalDensityMass
open scoped BigOperators Matrix

namespace LocalDensity.Odd.JordanBasis

variable {A F : Type*} [CommRing A] [IsDomain A] [Field F]
  [Algebra A F] [IsFractionRing A F] {n : ℕ}
  {L : BasedLattice A F n} {π : A} (J : JordanBasis L π)
  {R : Type*} [CommRing R]

private def pullbackExponent (a b i j : ℕ) : ℕ :=
  max a b + (i - a) + (j - b) - max i j

private theorem pullbackExponent_restore (a b i j : ℕ) :
    max i j + pullbackExponent a b i j = (i - a) + max a b + (j - b) := by
  unfold pullbackExponent
  omega

private theorem pullbackExponent_swap (a b i j : ℕ) :
    pullbackExponent b a j i = pullbackExponent a b i j := by
  simp only [pullbackExponent, max_comm b a, max_comm j i]
  omega

private theorem pullbackExponent_diagonal (a i j : ℕ) :
    pullbackExponent a a i j = (min i j - a) + (a - max i j) := by
  unfold pullbackExponent
  omega

private def gramAt (q : R) (S : J.BlockCoordinates R) :
    Matrix J.GroupedIndex J.GroupedIndex R :=
  fun i j => q ^ max i.1.val j.1.val * J.blockEntries S (i, j)

private def endAt (q : R) (X : J.BlockCoordinates R) :
    Matrix J.GroupedIndex J.GroupedIndex R :=
  fun i j => q ^ (j.1.val - i.1.val) * J.blockEntries X (i, j)

private def pullbackAt (q : R) (S X : J.BlockCoordinates R) : J.BlockCoordinates R :=
  fun i j c d => ∑ b : J.GroupedIndex, ∑ a : J.GroupedIndex,
    q ^ pullbackExponent a.1.val b.1.val i.val j.val *
      (X a.1 i a.2 c * S a.1 b.1 a.2 b.2 * X b.1 j b.2 d)

private theorem pullbackAt_blocks (q : R) (S X : J.BlockCoordinates R) (i j : J.ScaleIndex) :
    J.pullbackAt q S X i j = ∑ b : J.ScaleIndex, ∑ a : J.ScaleIndex,
      q ^ pullbackExponent a.val b.val i.val j.val • ((X a i)ᵀ * S a b * X b j) := by
  ext c d
  simp only [pullbackAt, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.transpose_apply, Fintype.sum_sigma, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_comm]

private theorem gramAt_pullbackAt (q : R) (S X : J.BlockCoordinates R) :
    J.gramAt q (J.pullbackAt q S X) = (J.endAt q X)ᵀ * J.gramAt q S * J.endAt q X := by
  ext i j
  simp only [gramAt, endAt, blockEntries, pullbackAt, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  have e := congrArg (fun k : ℕ => q ^ k)
    (pullbackExponent_restore a.1.val b.1.val i.1.val j.1.val)
  simp only [pow_add] at e
  rw [← mul_assoc, e]
  ring

private theorem endAt_blockIdentity (q : R) :
    J.endAt q (J.blockIdentity : J.BlockCoordinates R) = 1 := by
  ext i j
  change q ^ (j.1.val - i.1.val) * (1 : Matrix J.GroupedIndex J.GroupedIndex R) i j = _
  by_cases h : i = j
  · subst j
    simp
  · rw [Matrix.one_apply_ne h, mul_zero]

private def mulAt (q : R) (X Y : J.BlockCoordinates R) : J.BlockCoordinates R :=
  fun i j c d => ∑ a : J.GroupedIndex,
    q ^ ((a.1.val - i.val) + (j.val - a.1.val) - (j.val - i.val)) * (X i a.1 c a.2 * Y a.1 j a.2 d)

private theorem endAt_mulAt (q : R) (X Y : J.BlockCoordinates R) :
    J.endAt q (J.mulAt q X Y) = J.endAt q X * J.endAt q Y := by
  ext i j
  simp only [endAt, blockEntries, mulAt, Matrix.mul_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  have e : j.1.val - i.1.val +
      ((a.1.val - i.1.val) + (j.1.val - a.1.val) - (j.1.val - i.1.val)) =
      (a.1.val - i.1.val) + (j.1.val - a.1.val) := by omega
  have h := congrArg (fun k : ℕ => q ^ k) e
  simp only [pow_add] at h
  rw [← mul_assoc, h]
  ring

private def mapCoordinates {T : Type*} (f : R → T) (X : J.BlockCoordinates R) :
    J.BlockCoordinates T :=
  fun i j => (X i j).map f

private theorem mapCoordinates_pullbackAt {T : Type*} [CommRing T]
    (f : R →+* T) (q : R) (S X : J.BlockCoordinates R) :
    J.mapCoordinates f (J.pullbackAt q S X) =
      J.pullbackAt (f q) (J.mapCoordinates f S) (J.mapCoordinates f X) := by
  funext i j
  ext c d
  simp only [mapCoordinates, Matrix.map_apply, pullbackAt, map_sum, map_mul, map_pow]

private theorem mapCoordinates_mulAt {T : Type*} [CommRing T]
    (f : R →+* T) (q : R) (X Y : J.BlockCoordinates R) :
    J.mapCoordinates f (J.mulAt q X Y) =
      J.mulAt (f q) (J.mapCoordinates f X) (J.mapCoordinates f Y) := by
  funext i j
  ext c d
  simp only [mapCoordinates, Matrix.map_apply, mulAt, map_sum, map_mul, map_pow]

-- The formal weight is cancellable by reading a shifted polynomial coefficient.
-- Specialization of that variable will give the identities for every weight.
private theorem gramAt_X_injective :
    Function.Injective (J.gramAt (Polynomial.X : Polynomial R)) := by
  intro S T h
  funext i j
  apply Matrix.ext
  intro c d
  apply Polynomial.ext
  intro k
  let m := max i.val j.val
  have hentry := congrArg (fun M => M ⟨i, c⟩ ⟨j, d⟩) h
  change Polynomial.X ^ m * S i j c d = Polynomial.X ^ m * T i j c d at hentry
  have hc := congrArg (fun p : Polynomial R => p.coeff (k + m)) hentry
  simpa only [Polynomial.coeff_X_pow_mul] using hc

private theorem eval_C_coordinates (q : R) (X : J.BlockCoordinates R) :
    J.mapCoordinates (Polynomial.evalRingHom q) (J.mapCoordinates Polynomial.C X) = X := by
  funext i j
  ext c d
  simp [mapCoordinates, Polynomial.coe_evalRingHom]

private theorem eval_blockIdentity (q : R) :
    J.mapCoordinates (Polynomial.evalRingHom q) (J.blockIdentity : J.BlockCoordinates (Polynomial R)) =
      J.blockIdentity := by
  funext i j
  ext c d
  change Polynomial.evalRingHom q ((1 : Matrix J.GroupedIndex J.GroupedIndex (Polynomial R))
      ⟨i, c⟩ ⟨j, d⟩) = (1 : Matrix J.GroupedIndex J.GroupedIndex R) ⟨i, c⟩ ⟨j, d⟩
  by_cases h : (⟨i, c⟩ : J.GroupedIndex) = ⟨j, d⟩ <;> simp [Matrix.one_apply, h]

private theorem eval_weight (q : R) : Polynomial.evalRingHom q Polynomial.X = q :=
  Polynomial.eval_X

private theorem pullbackAt_identity (q : R) (S : J.BlockCoordinates R) :
    J.pullbackAt q S J.blockIdentity = S := by
  let S' := J.mapCoordinates Polynomial.C S
  have h : J.pullbackAt Polynomial.X S' J.blockIdentity = S' := by
    apply J.gramAt_X_injective
    rw [J.gramAt_pullbackAt, J.endAt_blockIdentity, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  have h' := congrArg (J.mapCoordinates (Polynomial.evalRingHom q)) h
  rw [J.mapCoordinates_pullbackAt, J.eval_blockIdentity] at h'
  simpa only [S', eval_weight, J.eval_C_coordinates] using h'

private theorem pullbackAt_comp (q : R) (S X Y : J.BlockCoordinates R) :
    J.pullbackAt q (J.pullbackAt q S X) Y = J.pullbackAt q S (J.mulAt q X Y) := by
  let S' := J.mapCoordinates Polynomial.C S
  let X' := J.mapCoordinates Polynomial.C X
  let Y' := J.mapCoordinates Polynomial.C Y
  have h : J.pullbackAt Polynomial.X (J.pullbackAt Polynomial.X S' X') Y' =
      J.pullbackAt Polynomial.X S' (J.mulAt Polynomial.X X' Y') := by
    apply J.gramAt_X_injective
    simp only [J.gramAt_pullbackAt, J.endAt_mulAt, Matrix.transpose_mul, Matrix.mul_assoc]
  have h' := congrArg (J.mapCoordinates (Polynomial.evalRingHom q)) h
  simp only [J.mapCoordinates_pullbackAt, J.mapCoordinates_mulAt] at h'
  simpa only [S', X', Y', eval_weight, J.eval_C_coordinates] using h'

variable [Algebra A R]

/-- Pullback of a divided Gram family by a weighted endomorphism. -/
def gramPullback (S X : J.BlockCoordinates R) : J.BlockCoordinates R :=
  J.pullbackAt (algebraMap A R π) S X

theorem gramPullback_apply (S X : J.BlockCoordinates R) (i j : J.ScaleIndex) :
    J.gramPullback S X i j = ∑ b : J.ScaleIndex, ∑ a : J.ScaleIndex,
      algebraMap A R π ^ (max a.val b.val + (i.val - a.val) + (j.val - b.val) - max i.val j.val) •
        ((X a i)ᵀ * S a b * X b j) :=
  J.pullbackAt_blocks _ S X i j

theorem weightedGram_gramPullback (S X : J.BlockCoordinates R) :
    J.weightedGram (J.gramPullback S X) = (J.weightedEnd X)ᵀ * J.weightedGram S * J.weightedEnd X :=
  J.gramAt_pullbackAt _ S X

theorem gramPullback_symmetric (S X : J.BlockCoordinates R) (hS : J.BlockSymmetric S) :
    J.BlockSymmetric (J.gramPullback S X) := by
  intro i j
  simp only [gramPullback, J.pullbackAt_blocks, Matrix.transpose_sum, Matrix.transpose_smul,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  rw [pullbackExponent_swap, hS a b]

theorem gramPullback_blockIdentity (S : J.BlockCoordinates R) :
    J.gramPullback S J.blockIdentity = S :=
  J.pullbackAt_identity _ S

private theorem mulAt_eq_weightedMul (X Y : J.BlockCoordinates R) :
    J.mulAt (algebraMap A R π) X Y = J.weightedMul X Y := by
  funext i j
  rw [J.weightedMul_apply]
  ext c d
  simp only [mulAt, Fintype.sum_sigma, Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply,
    smul_eq_mul, Finset.mul_sum]

theorem gramPullback_comp (S X Y : J.BlockCoordinates R) :
    J.gramPullback (J.gramPullback S X) Y = J.gramPullback S (J.weightedMul X Y) := by
  unfold gramPullback
  rw [J.pullbackAt_comp, J.mulAt_eq_weightedMul]

variable {T : Type*} [CommRing T] [Algebra A T]

theorem map_gramPullback (f : R →ₐ[A] T) (S X : J.BlockCoordinates R) :
    J.mapBlocks f (J.gramPullback S X) = J.gramPullback (J.mapBlocks f S) (J.mapBlocks f X) := by
  change J.mapCoordinates f.toRingHom (J.pullbackAt (algebraMap A R π) S X) = _
  rw [J.mapCoordinates_pullbackAt]
  change J.pullbackAt (f (algebraMap A R π)) (J.mapBlocks f S) (J.mapBlocks f X) = _
  rw [f.commutes]
  rfl

/-- The divided Gram, read at the accepted identity. -/
def originalDividedGram : J.BlockCoordinates R :=
  J.dividedGram J.blockIdentity

omit [Algebra A R] in
private theorem blockIdentity_diag (i : J.ScaleIndex) :
    (J.blockIdentity : J.BlockCoordinates R) i i = 1 := by
  ext a b
  simp [blockIdentity, Matrix.one_apply]

omit [Algebra A R] in
private theorem blockIdentity_off {i j : J.ScaleIndex} (h : i ≠ j) :
    (J.blockIdentity : J.BlockCoordinates R) i j = 0 := by
  ext a b
  change (1 : Matrix J.GroupedIndex J.GroupedIndex R) ⟨i, a⟩ ⟨j, b⟩ = 0
  exact Matrix.one_apply_ne (fun e => h (congrArg Sigma.fst e))

private theorem originalDividedGram_diag (i : J.ScaleIndex) :
    (J.originalDividedGram : J.BlockCoordinates R) i i = J.normalizedGramOver R i := by
  unfold originalDividedGram
  rw [J.dividedGram_apply, Finset.sum_eq_single i]
  · simp [J.blockIdentity_diag]
  · intro k _ hk
    simp [J.blockIdentity_off hk]
  · simp

private theorem originalDividedGram_off {i j : J.ScaleIndex} (h : i ≠ j) :
    (J.originalDividedGram : J.BlockCoordinates R) i j = 0 := by
  unfold originalDividedGram
  rw [J.dividedGram_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : k = i
  · subst k
    simp [J.blockIdentity_off h]
  · simp [J.blockIdentity_off hk]

theorem gramPullback_originalDividedGram (X : J.BlockCoordinates R) :
    J.gramPullback J.originalDividedGram X = J.dividedGram X := by
  funext i j
  rw [gramPullback, J.pullbackAt_blocks, J.dividedGram_apply]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_eq_single b]
  · rw [J.originalDividedGram_diag, pullbackExponent_diagonal]
  · intro a _ hab
    simp [J.originalDividedGram_off hab]
  · simp

/-- The stabilizer of the divided Gram among the accepted GY3c units. -/
def IsGramStabilizer (X : J.BlockCoordinates R) : Prop :=
  IsUnit (J.weightedUnitDet X) ∧ J.dividedGram X = J.originalDividedGram

theorem isGramStabilizer_iff (X : J.BlockCoordinates R) :
    J.IsGramStabilizer X ↔
      IsUnit ((MvPolynomial.aeval (J.blockEntries X)) J.weightedUnitPolynomial) ∧
        J.gramPullback J.originalDividedGram X = J.originalDividedGram := by
  rw [IsGramStabilizer, J.aeval_weightedUnitPolynomial, J.gramPullback_originalDividedGram]

theorem isGramStabilizer_blockIdentity :
    J.IsGramStabilizer (J.blockIdentity : J.BlockCoordinates R) := by
  refine ⟨(J.weightedUnitDet_isUnit_iff _).2 ⟨J.blockIdentity, ?_, ?_⟩, rfl⟩ <;>
    exact J.blockIdentity_weightedMul _

theorem isGramStabilizer_mul {X Y : J.BlockCoordinates R}
    (hX : J.IsGramStabilizer X) (hY : J.IsGramStabilizer Y) :
    J.IsGramStabilizer (J.weightedMul X Y) := by
  obtain ⟨U, hXU, hUX⟩ := (J.weightedUnitDet_isUnit_iff X).1 hX.1
  obtain ⟨V, hYV, hVY⟩ := (J.weightedUnitDet_isUnit_iff Y).1 hY.1
  refine ⟨(J.weightedUnitDet_isUnit_iff _).2 ⟨J.weightedMul V U, ?_, ?_⟩, ?_⟩
  · rw [J.weightedMul_assoc, ← J.weightedMul_assoc Y V U, hYV, J.blockIdentity_weightedMul, hXU]
  · rw [J.weightedMul_assoc, ← J.weightedMul_assoc U X Y, hUX, J.blockIdentity_weightedMul, hVY]
  · rw [← J.gramPullback_originalDividedGram, ← J.gramPullback_comp,
      J.gramPullback_originalDividedGram, hX.2, J.gramPullback_originalDividedGram, hY.2]

theorem isGramStabilizer_inverse {X Y : J.BlockCoordinates R} (hX : J.IsGramStabilizer X)
    (hXY : J.weightedMul X Y = J.blockIdentity) (hYX : J.weightedMul Y X = J.blockIdentity) :
    J.IsGramStabilizer Y := by
  refine ⟨(J.weightedUnitDet_isUnit_iff _).2 ⟨X, hYX, hXY⟩, ?_⟩
  have h := J.gramPullback_comp (J.originalDividedGram : J.BlockCoordinates R) X Y
  rw [J.gramPullback_originalDividedGram, hX.2, hXY, J.gramPullback_blockIdentity,
    J.gramPullback_originalDividedGram] at h
  exact h

theorem isGramStabilizer_exists_inverse {X : J.BlockCoordinates R} (hX : J.IsGramStabilizer X) :
    ∃ Y : J.BlockCoordinates R,
      J.IsGramStabilizer Y ∧ J.weightedMul X Y = J.blockIdentity ∧ J.weightedMul Y X = J.blockIdentity := by
  obtain ⟨Y, hXY, hYX⟩ := (J.weightedUnitDet_isUnit_iff X).1 hX.1
  exact ⟨Y, J.isGramStabilizer_inverse hX hXY hYX, hXY, hYX⟩

end LocalDensity.Odd.JordanBasis
