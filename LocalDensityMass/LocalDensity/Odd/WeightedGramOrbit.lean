import LocalDensityMass.LocalDensity.Odd.WeightedGramDifferential

/-! The full divided Gram polynomial in Gan–Yu's independent weighted coordinates. -/

noncomputable section

open LocalDensityMass
open scoped BigOperators Matrix

namespace LocalDensity.Odd.JordanBasis

variable {A F : Type*} [CommRing A] [IsDomain A] [Field F]
  [Algebra A F] [IsFractionRing A F] {n : ℕ}
  {L : BasedLattice A F n} {π : A} (J : JordanBasis L π)
  {R : Type*} [CommRing R] [Algebra A R]

/-- The identity in the independent block coordinates of the Jordan basis. -/
def blockIdentity : J.BlockCoordinates R :=
  fun i j a b => (1 : Matrix J.GroupedIndex J.GroupedIndex R) ⟨i, a⟩ ⟨j, b⟩

omit [Algebra A R] in
private theorem blockIdentity_diag (i : J.ScaleIndex) :
    (J.blockIdentity : J.BlockCoordinates R) i i = 1 := by
  ext a b
  simp [blockIdentity, Matrix.one_apply]

omit [Algebra A R] in
private theorem blockIdentity_off {i j : J.ScaleIndex} (h : i ≠ j) :
    (J.blockIdentity : J.BlockCoordinates R) i j = 0 := by
  ext a b
  rw [blockIdentity, Matrix.one_apply_ne]
  · rfl
  · exact fun e => h (congrArg Sigma.fst e)

theorem weightedEnd_blockIdentity :
    J.weightedEnd (J.blockIdentity : J.BlockCoordinates R) = 1 := by
  ext a b
  by_cases h : a = b
  · subst b
    simp [weightedEnd, blockIdentity]
  · simp [weightedEnd, blockIdentity, h]

private theorem normalizedGramOver_diagonal (i : J.ScaleIndex) :
    J.normalizedGramOver R i = Matrix.diagonal (fun a => algebraMap A R (J.unit a.val : A)) := by
  ext a b
  by_cases h : a = b <;> simp [normalizedGramOver, normalizedGram, h]

private def intervalDistance (i j k : ℕ) : ℕ :=
  (min i j - k) + (k - max i j)

private theorem restore_exponent (i j k : ℕ) :
    max i j + intervalDistance i j k = (i - k) + k + (j - k) := by
  unfold intervalDistance
  omega

/-- The symmetric Gram polynomial with the target block weights divided out
at the level of its coefficients. -/
def dividedGram (X : J.BlockCoordinates R) : J.BlockCoordinates R :=
  fun i j => ∑ k : J.ScaleIndex,
    algebraMap A R π ^ intervalDistance i.val j.val k.val •
      ((X k i)ᵀ * J.normalizedGramOver R k * X k j)

theorem dividedGram_apply (X : J.BlockCoordinates R) (i j : J.ScaleIndex) :
    J.dividedGram X i j = ∑ k : J.ScaleIndex,
      algebraMap A R π ^ ((min i.val j.val - k.val) + (k.val - max i.val j.val)) •
        ((X k i)ᵀ * J.normalizedGramOver R k * X k j) :=
  rfl

theorem dividedGram_symmetric (X : J.BlockCoordinates R) :
    J.BlockSymmetric (J.dividedGram X) := by
  intro i j
  rw [dividedGram_apply, Matrix.transpose_sum, dividedGram_apply]
  apply Finset.sum_congr rfl
  intro k _
  simp only [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose,
    normalizedGramOver_diagonal, Matrix.diagonal_transpose, Matrix.mul_assoc]
  rw [min_comm j.val i.val, max_comm j.val i.val]

/-- Restoring the target weights recovers the ordinary Gram matrix in the
grouped basis over the same test algebra. -/
theorem weightedGram_dividedGram (X : J.BlockCoordinates R) :
    J.weightedGram (J.dividedGram X) = (J.weightedEnd X)ᵀ * J.groupedGram R * J.weightedEnd X := by
  ext a b
  rw [Matrix.mul_apply, Fintype.sum_sigma]
  simp only [weightedGram, dividedGram, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Matrix.mul_apply]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  simp only [groupedGram, normalizedGramOver_diagonal, Matrix.mul_diagonal,
    Matrix.transpose_apply, weightedEnd]
  calc
    _ = algebraMap A R π ^ (max a.1.val b.1.val + intervalDistance a.1.val b.1.val k.val) *
        (X k a.1 c a.2 * algebraMap A R (J.unit c.val : A) * X k b.1 c b.2) := by
      rw [pow_add _ (max a.1.val b.1.val) (intervalDistance a.1.val b.1.val k.val)]
      ring
    _ = _ := by
      rw [restore_exponent, pow_add, pow_add]
      ring

private theorem dividedGram_left_identity (X : J.BlockCoordinates R) (i j : J.ScaleIndex) :
    (∑ k : J.ScaleIndex, algebraMap A R π ^ intervalDistance i.val j.val k.val •
      (((J.blockIdentity : J.BlockCoordinates R) k i)ᵀ * J.normalizedGramOver R k * X k j)) =
      J.normalizedGramOver R i * X i j := by
  rw [Finset.sum_eq_single i]
  · have hd : intervalDistance i.val j.val i.val = 0 := by unfold intervalDistance; omega
    simp [hd, J.blockIdentity_diag]
  · intro k _ hk
    simp [J.blockIdentity_off hk]
  · simp

private theorem dividedGram_right_identity (X : J.BlockCoordinates R) (i j : J.ScaleIndex) :
    (∑ k : J.ScaleIndex, algebraMap A R π ^ intervalDistance i.val j.val k.val •
      ((X k i)ᵀ * J.normalizedGramOver R k * (J.blockIdentity : J.BlockCoordinates R) k j)) =
      (X j i)ᵀ * J.normalizedGramOver R j := by
  rw [Finset.sum_eq_single j]
  · have hd : intervalDistance i.val j.val j.val = 0 := by unfold intervalDistance; omega
    simp [hd, J.blockIdentity_diag]
  · intro k _ hk
    simp [J.blockIdentity_off hk]
  · simp

/-- The divided square-zero expansion retains the independent coefficients
over every test algebra, including where the uniformizer vanishes. -/
theorem dividedGram_square_zero (X : J.BlockCoordinates R) (ε : R) (hε : ε * ε = 0) :
    J.dividedGram (J.blockIdentity + ε • X) =
      J.dividedGram J.blockIdentity + ε • J.dividedDifferential X := by
  funext i j
  change J.dividedGram (J.blockIdentity + ε • X) i j =
    J.dividedGram J.blockIdentity i j + ε • J.dividedDifferential X i j
  simp only [dividedGram, dividedDifferential_apply, Pi.add_apply, Pi.smul_apply,
    Matrix.transpose_add, Matrix.transpose_smul, Matrix.add_mul, Matrix.mul_add,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul ε ε, hε, zero_smul, add_zero, smul_add,
    Finset.sum_add_distrib]
  simp only [smul_comm (algebraMap A R π ^ _) ε, ← Finset.smul_sum]
  rw [J.dividedGram_left_identity X i j, J.dividedGram_right_identity X i j]
  abel

variable {T : Type*} [CommRing T] [Algebra A T]

theorem map_dividedGram (f : R →ₐ[A] T) (X : J.BlockCoordinates R) :
    J.mapBlocks f (J.dividedGram X) = J.dividedGram (J.mapBlocks f X) := by
  funext i j
  ext a b
  simp only [mapBlocks, Matrix.map_apply, dividedGram_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, map_sum, map_mul, map_pow, f.commutes]
  apply Finset.sum_congr rfl
  intro k _
  have hδ : (J.normalizedGramOver R k).map f = J.normalizedGramOver T k := by
    ext c d
    exact f.commutes ((J.normalizedGram k) c d)
  have hproduct : ((X k i)ᵀ * J.normalizedGramOver R k * X k j).map f =
      ((X k i).map f)ᵀ * J.normalizedGramOver T k * (X k j).map f := by
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map, hδ]
  congr 1
  exact congrArg (fun M => M a b) hproduct

end LocalDensity.Odd.JordanBasis
