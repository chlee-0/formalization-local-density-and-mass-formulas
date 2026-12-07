import LocalDensityMass.LocalDensity.Odd.WeightedGramOrbit

/-! The algebra of independent weighted endomorphism coordinates and the
principal open of its units. -/

noncomputable section

open LocalDensityMass
open scoped BigOperators Matrix

namespace LocalDensity.Odd.JordanBasis

variable {A F : Type*} [CommRing A] [IsDomain A] [Field F]
  [Algebra A F] [IsFractionRing A F] {n : ℕ}
  {L : BasedLattice A F n} {π : A} (J : JordanBasis L π)
  {R : Type*}

/-- One variable for each entry in the independent block coordinates. -/
abbrev EntryIndex := J.GroupedIndex × J.GroupedIndex

/-- Read a family of blocks as the vector in the independent entry basis. -/
def blockEntries (X : J.BlockCoordinates R) (p : J.EntryIndex) : R :=
  X p.1.1 p.2.1 p.1.2 p.2.2

private def ofEntries (v : J.EntryIndex → R) : J.BlockCoordinates R :=
  fun i j a b => v (⟨i, a⟩, ⟨j, b⟩)

private theorem entries_ofEntries (v : J.EntryIndex → R) : J.blockEntries (J.ofEntries v) = v := by
  funext ⟨⟨i, a⟩, ⟨j, b⟩⟩
  rfl

private theorem entries_injective : Function.Injective (J.blockEntries (R := R)) := by
  intro X Y h
  funext i j
  ext a b
  exact congrFun h (⟨i, a⟩, ⟨j, b⟩)

private def excess (i k j : ℕ) : ℕ :=
  ((k - i) + (j - k)) - (j - i)

private theorem restore_exponent (i k j : ℕ) :
    (j - i) + excess i k j = (k - i) + (j - k) := by
  unfold excess
  omega

private theorem excess_assoc (i l k j : ℕ) :
    excess i k j + excess i l k = excess i l j + excess l k j := by
  have h₁ := restore_exponent i k j
  have h₂ := restore_exponent i l k
  have h₃ := restore_exponent i l j
  have h₄ := restore_exponent l k j
  omega

variable [CommRing R] [Algebra A R]

private def factor (a k b : J.GroupedIndex) : R :=
  algebraMap A R π ^ excess a.1.val k.1.val b.1.val

/-- Multiplication with the target weight divided out at the level of its
coefficients, so the entries stay independent over every test algebra. -/
def weightedMul (X Y : J.BlockCoordinates R) : J.BlockCoordinates R :=
  J.ofEntries fun p => ∑ k : J.GroupedIndex,
    J.factor p.1 k p.2 * (J.blockEntries X (p.1, k) * J.blockEntries Y (k, p.2))

private theorem entries_weightedMul (X Y : J.BlockCoordinates R) (a b : J.GroupedIndex) :
    J.blockEntries (J.weightedMul X Y) (a, b) = ∑ k : J.GroupedIndex,
      J.factor a k b * (J.blockEntries X (a, k) * J.blockEntries Y (k, b)) := by
  exact congrFun (J.entries_ofEntries _) (a, b)

theorem weightedMul_apply (X Y : J.BlockCoordinates R) (i j : J.ScaleIndex) :
    J.weightedMul X Y i j = ∑ k : J.ScaleIndex,
      algebraMap A R π ^ (((k.val - i.val) + (j.val - k.val)) - (j.val - i.val)) •
        (X i k * Y k j) := by
  ext a b
  simp only [weightedMul, ofEntries, Fintype.sum_sigma, blockEntries, factor, excess,
    Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, Finset.mul_sum]

theorem weightedMul_assoc (X Y Z : J.BlockCoordinates R) :
    J.weightedMul (J.weightedMul X Y) Z = J.weightedMul X (J.weightedMul Y Z) := by
  apply J.entries_injective
  funext ⟨a, b⟩
  simp only [entries_weightedMul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro k _
  have h : (J.factor a k b : R) * J.factor a l k = J.factor a l b * J.factor l k b := by
    simp only [factor, ← pow_add]
    rw [excess_assoc a.1.val l.1.val k.1.val b.1.val]
  calc
    _ = ((J.factor a k b : R) * J.factor a l k) *
        (J.blockEntries X (a, l) * J.blockEntries Y (l, k) * J.blockEntries Z (k, b)) := by ring
    _ = _ := by rw [h]; ring

theorem blockIdentity_weightedMul (X : J.BlockCoordinates R) :
    J.weightedMul J.blockIdentity X = X := by
  apply J.entries_injective
  funext ⟨a, b⟩
  rw [entries_weightedMul, Finset.sum_eq_single a]
  · simp [blockEntries, blockIdentity, factor, excess]
  · intro k _ hk
    change J.factor a k b * ((1 : Matrix J.GroupedIndex J.GroupedIndex R) a k * _) = 0
    rw [Matrix.one_apply_ne (Ne.symm hk), zero_mul, mul_zero]
  · simp

theorem weightedMul_blockIdentity (X : J.BlockCoordinates R) :
    J.weightedMul X J.blockIdentity = X := by
  apply J.entries_injective
  funext ⟨a, b⟩
  rw [entries_weightedMul, Finset.sum_eq_single b]
  · simp [blockEntries, blockIdentity, factor, excess]
  · intro k _ hk
    simp [blockEntries, blockIdentity, hk]
  · simp

/-- Evaluation in the grouped basis preserves multiplication. -/
theorem weightedEnd_weightedMul (X Y : J.BlockCoordinates R) :
    J.weightedEnd (J.weightedMul X Y) = J.weightedEnd X * J.weightedEnd Y := by
  ext a b
  let q := algebraMap A R π
  change q ^ (b.1.val - a.1.val) * J.blockEntries (J.weightedMul X Y) (a, b) =
    (J.weightedEnd X * J.weightedEnd Y) a b
  rw [entries_weightedMul, Matrix.mul_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  have h : q ^ (b.1.val - a.1.val) * q ^ excess a.1.val k.1.val b.1.val =
      q ^ (k.1.val - a.1.val) * q ^ (b.1.val - k.1.val) := by
    rw [← pow_add, ← pow_add, restore_exponent]
  change q ^ (b.1.val - a.1.val) *
      (q ^ excess a.1.val k.1.val b.1.val * (J.blockEntries X (a, k) * J.blockEntries Y (k, b))) =
      (q ^ (k.1.val - a.1.val) * J.blockEntries X (a, k)) *
        (q ^ (b.1.val - k.1.val) * J.blockEntries Y (k, b))
  rw [← mul_assoc, h]
  ring

variable {T : Type*} [CommRing T] [Algebra A T]

theorem map_weightedMul (f : R →ₐ[A] T) (X Y : J.BlockCoordinates R) :
    J.mapBlocks f (J.weightedMul X Y) = J.weightedMul (J.mapBlocks f X) (J.mapBlocks f Y) := by
  funext i j
  ext a b
  simp only [mapBlocks, Matrix.map_apply, weightedMul, ofEntries, factor, blockEntries,
    map_sum, map_mul, map_pow, f.commutes]

theorem map_blockIdentity (f : R →ₐ[A] T) :
    J.mapBlocks f (J.blockIdentity : J.BlockCoordinates R) = J.blockIdentity := by
  funext i j
  ext a b
  by_cases h : (⟨i, a⟩ : J.GroupedIndex) = ⟨j, b⟩ <;>
    simp [mapBlocks, blockIdentity, Matrix.one_apply, h]

/-- Matrix of left multiplication on the independent coordinate module,
in the basis indexed by its blockEntries. -/
def leftMulMatrix (X : J.BlockCoordinates R) : Matrix J.EntryIndex J.EntryIndex R :=
  fun p q => if p.2 = q.2 then J.factor p.1 q.1 p.2 * J.blockEntries X (p.1, q.1) else 0

private theorem leftMulMatrix_mulVec (X Y : J.BlockCoordinates R) :
    J.leftMulMatrix X *ᵥ J.blockEntries Y = J.blockEntries (J.weightedMul X Y) := by
  funext ⟨a, b⟩
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, entries_weightedMul]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_eq_single b]
  · change (if b = b then J.factor a k b * J.blockEntries X (a, k) else 0) *
      J.blockEntries Y (k, b) = _
    simp [mul_assoc]
  · intro c _ hc
    simp [leftMulMatrix, Ne.symm hc]
  · simp

private theorem leftMulMatrix_one :
    J.leftMulMatrix (J.blockIdentity : J.BlockCoordinates R) = 1 := by
  apply Matrix.mulVec_injective
  funext v
  rw [Matrix.one_mulVec, ← J.entries_ofEntries v, J.leftMulMatrix_mulVec,
    J.blockIdentity_weightedMul]

private theorem leftMulMatrix_mul (X Y : J.BlockCoordinates R) :
    J.leftMulMatrix (J.weightedMul X Y) = J.leftMulMatrix X * J.leftMulMatrix Y := by
  apply Matrix.mulVec_injective
  funext v
  conv_lhs => rw [← J.entries_ofEntries v]
  conv_rhs => rw [← J.entries_ofEntries v]
  simp only [← Matrix.mulVec_mulVec, J.leftMulMatrix_mulVec, J.weightedMul_assoc]

private theorem map_leftMulMatrix (f : R →ₐ[A] T) (X : J.BlockCoordinates R) :
    (J.leftMulMatrix X).map f = J.leftMulMatrix (J.mapBlocks f X) := by
  ext p q
  by_cases h : p.2 = q.2 <;> simp [leftMulMatrix, factor, blockEntries, mapBlocks, h, f.commutes]

/-- Determinant of left multiplication evaluated on a block family. -/
def weightedUnitDet (X : J.BlockCoordinates R) : R :=
  (J.leftMulMatrix X).det

theorem map_weightedUnitDet (f : R →ₐ[A] T) (X : J.BlockCoordinates R) :
    f (J.weightedUnitDet X) = J.weightedUnitDet (J.mapBlocks f X) := by
  rw [weightedUnitDet, AlgHom.map_det, weightedUnitDet]
  change ((J.leftMulMatrix X).map f).det = _
  rw [J.map_leftMulMatrix]

theorem weightedUnitDet_isUnit_iff (X : J.BlockCoordinates R) :
    IsUnit (J.weightedUnitDet X) ↔
      ∃ Y : J.BlockCoordinates R,
        J.weightedMul X Y = J.blockIdentity ∧ J.weightedMul Y X = J.blockIdentity := by
  constructor
  · intro h
    have hL := (Matrix.isUnit_iff_isUnit_det (J.leftMulMatrix X)).mpr h
    let v := (J.leftMulMatrix X)⁻¹ *ᵥ J.blockEntries (J.blockIdentity : J.BlockCoordinates R)
    let Y := J.ofEntries v
    have hY : J.weightedMul X Y = J.blockIdentity := by
      apply J.entries_injective
      rw [← J.leftMulMatrix_mulVec, J.entries_ofEntries]
      change J.leftMulMatrix X *ᵥ ((J.leftMulMatrix X)⁻¹ *ᵥ _) = _
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ h, Matrix.one_mulVec]
    refine ⟨Y, hY, ?_⟩
    apply J.entries_injective
    apply Matrix.mulVec_injective_of_isUnit hL
    rw [J.leftMulMatrix_mulVec, J.leftMulMatrix_mulVec, ← J.weightedMul_assoc, hY,
      J.blockIdentity_weightedMul, J.weightedMul_blockIdentity]
  · rintro ⟨Y, hXY, _⟩
    have hprod : J.leftMulMatrix X * J.leftMulMatrix Y = 1 := by
      rw [← J.leftMulMatrix_mul, hXY, J.leftMulMatrix_one]
    have hdet := congrArg Matrix.det hprod
    rw [Matrix.det_mul, Matrix.det_one] at hdet
    exact IsUnit.of_mul_eq_one _ hdet

/-- The polynomial defining the principal open of units, in the independent coordinate variables. -/
def weightedUnitPolynomial : MvPolynomial J.EntryIndex A :=
  J.weightedUnitDet (J.ofEntries MvPolynomial.X)

theorem aeval_weightedUnitPolynomial (X : J.BlockCoordinates R) :
    MvPolynomial.aeval (J.blockEntries X) J.weightedUnitPolynomial = J.weightedUnitDet X := by
  rw [weightedUnitPolynomial, J.map_weightedUnitDet]
  congr 1
  funext i j
  ext a b
  exact MvPolynomial.aeval_X _ _

theorem aeval_weightedUnitPolynomial_isUnit_iff (X : J.BlockCoordinates R) :
    IsUnit (MvPolynomial.aeval (J.blockEntries X) J.weightedUnitPolynomial) ↔
      ∃ Y : J.BlockCoordinates R,
        J.weightedMul X Y = J.blockIdentity ∧ J.weightedMul Y X = J.blockIdentity := by
  rw [J.aeval_weightedUnitPolynomial, J.weightedUnitDet_isUnit_iff]

end LocalDensity.Odd.JordanBasis
