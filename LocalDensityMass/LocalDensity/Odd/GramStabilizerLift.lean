import LocalDensityMass.LocalDensity.Odd.WeightedGramAction
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent

/-! Square-zero lifting for the divided Gram stabilizer. -/

noncomputable section

open LocalDensityMass
open scoped BigOperators Matrix

namespace LocalDensity.Odd.JordanBasis

variable {A F : Type*} [CommRing A] [IsDomain A] [Field F]
  [Algebra A F] [IsFractionRing A F] {n : ℕ}
  {L : BasedLattice A F n} {π : A} (J : JordanBasis L π)
  {R : Type*} [CommRing R] [Algebra A R]

/-- The independent entries of a block family all belong to the given ideal. -/
def BlockEntriesIn (I : Ideal R) (X : J.BlockCoordinates R) : Prop :=
  ∀ i j a b, X i j a b ∈ I

private theorem matrix_mul_mem_ideal {I : Ideal R} {a b c : Type*} [Fintype b]
    (U : Matrix a b R) (V : Matrix b c R) (hV : ∀ i j, V i j ∈ I) (i : a) (j : c) :
    (U * V) i j ∈ I := by
  rw [Matrix.mul_apply]
  exact I.sum_mem fun k _ => I.mul_mem_left _ (hV k j)

private theorem matrix_mul_eq_zero {I : Ideal R} (hI : I ^ 2 = 0)
    {a b c : Type*} [Fintype b] (U : Matrix a b R) (V : Matrix b c R)
    (hU : ∀ i j, U i j ∈ I) (hV : ∀ i j, V i j ∈ I) : U * V = 0 := by
  ext i j
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  have h := Ideal.mul_mem_mul (hU i k) (hV k j)
  rwa [← pow_two, hI, Ideal.zero_eq_bot, Ideal.mem_bot] at h

theorem gramSection_entries_mem {I : Ideal R} (htwo : IsUnit (2 : A)) (S : J.BlockCoordinates R)
    (hS : J.BlockEntriesIn I S) : J.BlockEntriesIn I (J.gramSection htwo S) := by
  intro i j a b
  rw [J.gramSection_apply, Matrix.smul_apply, smul_eq_mul]
  exact I.mul_mem_left _ (matrix_mul_mem_ideal _ _ (hS i j) a b)

omit [Algebra A R] in
private theorem identity_diagonal (i : J.ScaleIndex) :
    (J.blockIdentity : J.BlockCoordinates R) i i = 1 := by
  ext a b
  simp [blockIdentity, Matrix.one_apply]

omit [Algebra A R] in
private theorem identity_off_diagonal {i j : J.ScaleIndex} (h : i ≠ j) :
    (J.blockIdentity : J.BlockCoordinates R) i j = 0 := by
  ext a b
  change (1 : Matrix J.GroupedIndex J.GroupedIndex R) ⟨i, a⟩ ⟨j, b⟩ = 0
  exact Matrix.one_apply_ne (fun e => h (congrArg Sigma.fst e))

private def orbitWeight (i j k : J.ScaleIndex) : R :=
  algebraMap A R π ^ ((min i.val j.val - k.val) + (k.val - max i.val j.val))

private theorem orbitWeight_left (i j : J.ScaleIndex) : (J.orbitWeight i j i : R) = 1 := by
  have h : min i.val j.val - i.val + (i.val - max i.val j.val) = 0 := by omega
  simp [orbitWeight, h]

private theorem orbitWeight_right (i j : J.ScaleIndex) : (J.orbitWeight i j j : R) = 1 := by
  have h : min i.val j.val - j.val + (j.val - max i.val j.val) = 0 := by omega
  simp [orbitWeight, h]

private theorem dividedGram_add_of_squareZero {I : Ideal R} (hI : I ^ 2 = 0)
    (Z : J.BlockCoordinates R) (hZ : J.BlockEntriesIn I Z) :
    J.dividedGram (J.blockIdentity + Z) = J.originalDividedGram + J.dividedDifferential Z := by
  funext i j
  let B : J.BlockCoordinates R := J.blockIdentity
  change J.dividedGram (B + Z) i j =
    J.dividedGram B i j + J.dividedDifferential Z i j
  rw [J.dividedGram_apply, J.dividedGram_apply, J.dividedDifferential_apply]
  change (∑ k : J.ScaleIndex, (J.orbitWeight i j k : R) •
      (((B + Z) k i)ᵀ * J.normalizedGramOver R k * (B + Z) k j)) =
    (∑ k : J.ScaleIndex, (J.orbitWeight i j k : R) •
      ((B k i)ᵀ * J.normalizedGramOver R k * B k j)) +
      (J.normalizedGramOver R i * Z i j + (Z j i)ᵀ * J.normalizedGramOver R j)
  have hquad (k : J.ScaleIndex) : (Z k i)ᵀ * J.normalizedGramOver R k * Z k j = 0 := by
    rw [Matrix.mul_assoc]
    exact matrix_mul_eq_zero hI _ _
      (fun a b => hZ k i b a) (matrix_mul_mem_ideal _ _ (hZ k j))
  have hterm (k : J.ScaleIndex) :
      ((B + Z) k i)ᵀ * J.normalizedGramOver R k * (B + Z) k j =
        (B k i)ᵀ * J.normalizedGramOver R k * B k j +
        ((B k i)ᵀ * J.normalizedGramOver R k * Z k j +
          (Z k i)ᵀ * J.normalizedGramOver R k * B k j) := by
    simp only [Pi.add_apply, Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, hquad, add_zero]
    abel
  have hleft : (∑ k : J.ScaleIndex, (J.orbitWeight i j k : R) •
      ((B k i)ᵀ * J.normalizedGramOver R k * Z k j)) = J.normalizedGramOver R i * Z i j := by
    rw [Finset.sum_eq_single i]
    · simp [B, J.orbitWeight_left, J.identity_diagonal]
    · intro k _ hk
      simp [B, J.identity_off_diagonal hk]
    · simp
  have hright : (∑ k : J.ScaleIndex, (J.orbitWeight i j k : R) •
      ((Z k i)ᵀ * J.normalizedGramOver R k * B k j)) = (Z j i)ᵀ * J.normalizedGramOver R j := by
    rw [Finset.sum_eq_single j]
    · simp [B, J.orbitWeight_right, J.identity_diagonal]
    · intro k _ hk
      simp [B, J.identity_off_diagonal hk]
    · simp
  simp only [hterm, smul_add, Finset.sum_add_distrib]
  rw [hleft, hright]

private theorem gramPullback_add (S E X : J.BlockCoordinates R) :
    J.gramPullback (S + E) X = J.gramPullback S X + J.gramPullback E X := by
  funext i j
  change J.gramPullback (S + E) X i j = J.gramPullback S X i j + J.gramPullback E X i j
  simp only [J.gramPullback_apply, Pi.add_apply, Matrix.mul_add, Matrix.add_mul,
    smul_add, Finset.sum_add_distrib]

private theorem gramPullback_defect_of_squareZero {I : Ideal R} (hI : I ^ 2 = 0)
    (E Z : J.BlockCoordinates R) (hE : J.BlockEntriesIn I E) (hZ : J.BlockEntriesIn I Z) :
    J.gramPullback E (J.blockIdentity + Z) = E := by
  conv_rhs => rw [← J.gramPullback_blockIdentity E]
  funext i j
  rw [J.gramPullback_apply, J.gramPullback_apply]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  let B : J.BlockCoordinates R := J.blockIdentity
  have hleft : (Z a i)ᵀ * E a b = 0 :=
    matrix_mul_eq_zero hI _ _ (fun c d => hZ a i d c) (hE a b)
  have hright : E a b * Z b j = 0 :=
    matrix_mul_eq_zero hI _ _ (hE a b) (hZ b j)
  change (_ : R) • (((B + Z) a i)ᵀ * E a b * (B + Z) b j) =
    (_ : R) • ((B a i)ᵀ * E a b * B b j)
  simp only [Pi.add_apply, Matrix.transpose_add, Matrix.add_mul, hleft, add_zero,
    Matrix.mul_assoc, Matrix.mul_add, hright, Matrix.mul_zero]

/-- Square-zero expansion with ideal-valued entries. The ideal may be arbitrary. -/
theorem gramPullback_squareZeroIdeal {I : Ideal R} (hI : I ^ 2 = 0)
    (E Z : J.BlockCoordinates R) (hE : J.BlockEntriesIn I E) (hZ : J.BlockEntriesIn I Z) :
    J.gramPullback (J.originalDividedGram + E) (J.blockIdentity + Z) =
      J.originalDividedGram + E + J.dividedDifferential Z := by
  rw [J.gramPullback_add, J.gramPullback_originalDividedGram,
    J.dividedGram_add_of_squareZero hI Z hZ, J.gramPullback_defect_of_squareZero hI E Z hE hZ]
  abel

private theorem quotient_blocks_surjective (I : Ideal R) :
    Function.Surjective (J.mapBlocks (Ideal.Quotient.mkₐ A I)) := by
  intro X
  let Y : J.BlockCoordinates R := fun i j a b =>
    Classical.choose (Ideal.Quotient.mk_surjective (X i j a b))
  refine ⟨Y, ?_⟩
  funext i j
  ext a b
  exact Classical.choose_spec (Ideal.Quotient.mk_surjective (X i j a b))

private theorem map_originalDividedGram {T : Type*} [CommRing T] [Algebra A T] (f : R →ₐ[A] T) :
    J.mapBlocks f (J.originalDividedGram : J.BlockCoordinates R) = J.originalDividedGram := by
  simp only [originalDividedGram, J.map_dividedGram, J.map_blockIdentity]

/-- Correct a chosen lift by right multiplication by the identity minus the
section of its divided Gram defect. -/
theorem isGramStabilizer_correct (I : Ideal R) (hI : I ^ 2 = 0) (htwo : IsUnit (2 : A))
    (X : J.BlockCoordinates R) (hX : J.IsGramStabilizer (J.mapBlocks (Ideal.Quotient.mkₐ A I) X)) :
    let E := J.dividedGram X - J.originalDividedGram
    let Y := J.weightedMul X (J.blockIdentity + (-J.gramSection htwo E))
    J.IsGramStabilizer Y ∧ J.mapBlocks (Ideal.Quotient.mkₐ A I) Y =
      J.mapBlocks (Ideal.Quotient.mkₐ A I) X := by
  let f := Ideal.Quotient.mkₐ A I
  let E := J.dividedGram X - J.originalDividedGram
  let Z := -J.gramSection htwo E
  let Y := J.weightedMul X (J.blockIdentity + Z)
  change J.IsGramStabilizer Y ∧ J.mapBlocks f Y = J.mapBlocks f X
  have hE : J.BlockEntriesIn I E := by
    intro i j a b
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change f (J.dividedGram X i j a b - J.originalDividedGram i j a b) = 0
    rw [map_sub]
    change J.mapBlocks f (J.dividedGram X) i j a b -
      J.mapBlocks f J.originalDividedGram i j a b = 0
    rw [J.map_dividedGram, J.map_originalDividedGram, hX.2, sub_self]
  have hEs : J.BlockSymmetric E := by
    intro i j
    change (J.dividedGram X j i - J.originalDividedGram j i)ᵀ =
      J.dividedGram X i j - J.originalDividedGram i j
    rw [Matrix.transpose_sub, J.dividedGram_symmetric X i j]
    exact congrArg (J.dividedGram X i j - ·) (J.dividedGram_symmetric J.blockIdentity i j)
  have hZ : J.BlockEntriesIn I Z := by
    intro i j a b
    exact I.neg_mem (J.gramSection_entries_mem htwo E hE i j a b)
  have hlinear : J.dividedDifferential Z = -E := by
    change J.dividedDifferential (-J.gramSection htwo E) = -E
    rw [map_neg, J.dividedDifferential_gramSection htwo E hEs]
  have hred : J.mapBlocks f Y = J.mapBlocks f X := by
    change J.mapBlocks f (J.weightedMul X (J.blockIdentity + Z)) = _
    rw [J.map_weightedMul]
    have h : J.mapBlocks f (J.blockIdentity + Z) = J.blockIdentity := by
      funext i j
      ext a b
      change f ((J.blockIdentity : J.BlockCoordinates R) i j a b + Z i j a b) = _
      rw [map_add, show f (Z i j a b) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr (hZ i j a b), add_zero]
      exact congrArg (fun S : J.BlockCoordinates (R ⧸ I) => S i j a b) (J.map_blockIdentity f)
    rw [h, J.weightedMul_blockIdentity]
  refine ⟨⟨?_, ?_⟩, hred⟩
  · apply (IsNilpotent.isUnit_quotient_mk_iff (I := I) ⟨2, hI⟩).mp
    change IsUnit (f (J.weightedUnitDet Y))
    rw [J.map_weightedUnitDet, hred]
    exact hX.1
  · change J.dividedGram (J.weightedMul X (J.blockIdentity + Z)) = J.originalDividedGram
    rw [← J.gramPullback_originalDividedGram, ← J.gramPullback_comp,
      J.gramPullback_originalDividedGram]
    have hbase : J.dividedGram X = J.originalDividedGram + E := by
      dsimp only [E]
      abel
    rw [hbase, J.gramPullback_squareZeroIdeal hI E Z hE hZ, hlinear]
    abel

/-- Every stabilizer point over a square-zero quotient admits a stabilizing
lift with exactly the prescribed entrywise reduction. -/
theorem isGramStabilizer_lift (I : Ideal R) (hI : I ^ 2 = 0) (htwo : IsUnit (2 : A))
    (X : J.BlockCoordinates (R ⧸ I)) (hX : J.IsGramStabilizer X) :
    ∃ Y : J.BlockCoordinates R,
      J.IsGramStabilizer Y ∧ J.mapBlocks (Ideal.Quotient.mkₐ A I) Y = X := by
  obtain ⟨Z, hZ⟩ := J.quotient_blocks_surjective I X
  obtain ⟨hY, hred⟩ := J.isGramStabilizer_correct I hI htwo Z (by rwa [hZ])
  exact ⟨_, hY, hred.trans hZ⟩

end LocalDensity.Odd.JordanBasis
