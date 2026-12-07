import LocalDensityMass.LocalDensity.Odd.GramStabilizerPresentation

/-! The diagonal projection of the divided Gram stabilizer when the uniformizer maps to zero. -/

noncomputable section

open LocalDensityMass
open scoped BigOperators Matrix

namespace LocalDensity.Odd.JordanBasis

variable {A F : Type*} [CommRing A] [IsDomain A] [Field F]
  [Algebra A F] [IsFractionRing A F] {n : ℕ}
  {L : BasedLattice A F n} {π : A} (J : JordanBasis L π)
  {R : Type*} [CommRing R] [Algebra A R]

/-- After specialization, the divided term at `k` survives precisely on the
attained scales between the two ordered endpoints. -/
theorem dividedGram_residue_interval (hπ : algebraMap A R π = 0)
    (X : J.BlockCoordinates R) {i j : J.ScaleIndex} (hij : i.val ≤ j.val) :
    J.dividedGram X i j =
      ∑ k ∈ Finset.univ.filter (fun k : J.ScaleIndex => i.val ≤ k.val ∧ k.val ≤ j.val),
        (X k i)ᵀ * J.normalizedGramOver R k * X k j := by
  rw [J.dividedGram_apply, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro k _
  rw [min_eq_left hij, max_eq_right hij]
  by_cases hk : i.val ≤ k.val ∧ k.val ≤ j.val
  · simp [hk, Nat.sub_eq_zero_of_le hk.1, Nat.sub_eq_zero_of_le hk.2]
  · have he : (i.val - k.val) + (k.val - j.val) ≠ 0 := by omega
    rw [ite_eq_right hk, hπ, zero_pow he, zero_smul]

theorem dividedGram_residue_diag (hπ : algebraMap A R π = 0)
    (X : J.BlockCoordinates R) (i : J.ScaleIndex) :
    J.dividedGram X i i = (X i i)ᵀ * J.normalizedGramOver R i * X i i := by
  rw [J.dividedGram_residue_interval hπ X (i := i) (j := i) le_rfl]
  have hs : Finset.univ.filter (fun k : J.ScaleIndex => i.val ≤ k.val ∧ k.val ≤ i.val) =
      {i} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hk => Subtype.ext (le_antisymm hk.2 hk.1), by rintro rfl; exact ⟨le_rfl, le_rfl⟩⟩
  rw [hs, Finset.sum_singleton]

/-- The diagonal blocks of the specialized weighted product multiply in the usual way. -/
theorem weightedMul_residue_diag (hπ : algebraMap A R π = 0)
    (X Y : J.BlockCoordinates R) (i : J.ScaleIndex) :
    J.weightedMul X Y i i = X i i * Y i i := by
  rw [J.weightedMul_apply, Finset.sum_eq_single i]
  · simp
  · intro k _ hk
    have hk' : k.val ≠ i.val := fun h => hk (Subtype.ext h)
    have he : ((k.val - i.val) + (i.val - k.val)) - (i.val - i.val) ≠ 0 := by omega
    rw [hπ, zero_pow he, zero_smul]
  · simp

omit [Algebra A R] in
private theorem blockIdentity_diagonal (i : J.ScaleIndex) :
    (J.blockIdentity : J.BlockCoordinates R) i i = 1 := by
  ext a b
  simp [blockIdentity, Matrix.one_apply]

omit [Algebra A R] in
private def residueBlockDiagonal (D : (i : J.ScaleIndex) → Matrix (J.ScaleFiber i) (J.ScaleFiber i) R) :
    J.BlockCoordinates R :=
  fun i j => if h : j = i then by subst j; exact D i else 0

omit [Algebra A R] in
@[simp] private theorem residueBlockDiagonal_diag
    (D : (i : J.ScaleIndex) → Matrix (J.ScaleFiber i) (J.ScaleFiber i) R) (i : J.ScaleIndex) :
    J.residueBlockDiagonal D i i = D i := by
  simp [residueBlockDiagonal]

omit [Algebra A R] in
@[simp] private theorem residueBlockDiagonal_off
    (D : (i : J.ScaleIndex) → Matrix (J.ScaleFiber i) (J.ScaleFiber i) R)
    {i j : J.ScaleIndex} (h : i ≠ j) : J.residueBlockDiagonal D i j = 0 := by
  simp [residueBlockDiagonal, Ne.symm h]

omit [Algebra A R] in
private theorem residueBlockDiagonal_one :
    J.residueBlockDiagonal (fun i => (1 : Matrix (J.ScaleFiber i) (J.ScaleFiber i) R)) =
      J.blockIdentity := by
  funext i j
  by_cases h : i = j
  · subst j
    simp [J.blockIdentity_diagonal]
  · rw [J.residueBlockDiagonal_off _ h]
    ext a b
    exact (Matrix.one_apply_ne (fun e => h (congrArg Sigma.fst e))).symm

private theorem dividedGram_residueBlockDiagonal (hπ : algebraMap A R π = 0)
    (D : (i : J.ScaleIndex) → Matrix (J.ScaleFiber i) (J.ScaleFiber i) R) :
    J.dividedGram (J.residueBlockDiagonal D) =
      J.residueBlockDiagonal (fun i => (D i)ᵀ * J.normalizedGramOver R i * D i) := by
  funext i j
  by_cases h : i = j
  · subst j
    simp [J.dividedGram_residue_diag hπ]
  · rw [J.residueBlockDiagonal_off _ h, J.dividedGram_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : k = i
    · subst k
      simp [h]
    · simp [hk]

private theorem weightedMul_residueBlockDiagonal (hπ : algebraMap A R π = 0)
    (D E : (i : J.ScaleIndex) → Matrix (J.ScaleFiber i) (J.ScaleFiber i) R) :
    J.weightedMul (J.residueBlockDiagonal D) (J.residueBlockDiagonal E) =
      J.residueBlockDiagonal (fun i => D i * E i) := by
  funext i j
  by_cases h : i = j
  · subst j
    simp [J.weightedMul_residue_diag hπ]
  · rw [J.residueBlockDiagonal_off _ h, J.weightedMul_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : i = k
    · subst k
      simp [h]
    · simp [hk]

/-- The orthogonal factors on the normalized blocks of the Jordan basis. -/
abbrev ResidueBlockIsometries (R : Type*) [CommRing R] [Algebra A R] :=
  (i : J.ScaleIndex) → {U : Matrix (J.ScaleFiber i) (J.ScaleFiber i) R //
    IsUnit U ∧ Uᵀ * J.normalizedGramOver R i * U = J.normalizedGramOver R i}

/-- Project a point of the divided Gram stabilizer to its diagonal isometries. -/
def residueDiagonalProjection (hπ : algebraMap A R π = 0)
    (X : {X : J.BlockCoordinates R // J.IsGramStabilizer X}) :
    J.ResidueBlockIsometries R := by
  intro i
  refine ⟨X.val i i, ?_, ?_⟩
  · obtain ⟨Y, hXY, hYX⟩ := (J.weightedUnitDet_isUnit_iff X.val).mp X.property.1
    refine ⟨⟨X.val i i, Y i i, ?_, ?_⟩, rfl⟩
    · simpa only [J.weightedMul_residue_diag hπ, J.blockIdentity_diagonal] using
        congrFun (congrFun hXY i) i
    · simpa only [J.weightedMul_residue_diag hπ, J.blockIdentity_diagonal] using
        congrFun (congrFun hYX i) i
  · have h := congrFun (congrFun X.property.2 i) i
    simpa only [originalDividedGram, J.dividedGram_residue_diag hπ, J.blockIdentity_diagonal,
      Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one] using h

/-- The block-diagonal section inside the same divided stabilizer. -/
def residueDiagonalSection (hπ : algebraMap A R π = 0) (D : J.ResidueBlockIsometries R) :
    {X : J.BlockCoordinates R // J.IsGramStabilizer X} := by
  let V := J.residueBlockDiagonal fun i => (D i).val
  let W := J.residueBlockDiagonal fun i => ((D i).property.1.unit⁻¹).val
  refine ⟨V, (J.weightedUnitDet_isUnit_iff V).mpr ⟨W, ?_, ?_⟩, ?_⟩
  · dsimp only [V, W]
    rw [J.weightedMul_residueBlockDiagonal hπ, ← J.residueBlockDiagonal_one]
    congr 1
    funext i
    exact (D i).property.1.mul_val_inv
  · dsimp only [V, W]
    rw [J.weightedMul_residueBlockDiagonal hπ, ← J.residueBlockDiagonal_one]
    congr 1
    funext i
    exact (D i).property.1.val_inv_mul
  · dsimp only [V]
    rw [J.dividedGram_residueBlockDiagonal hπ, originalDividedGram,
      ← J.residueBlockDiagonal_one, J.dividedGram_residueBlockDiagonal hπ]
    congr 1
    funext i
    simpa only [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one] using (D i).property.2

theorem residueDiagonalProjection_section (hπ : algebraMap A R π = 0)
    (D : J.ResidueBlockIsometries R) :
    J.residueDiagonalProjection hπ (J.residueDiagonalSection hπ D) = D := by
  funext i
  apply Subtype.ext
  exact J.residueBlockDiagonal_diag (fun i => (D i).val) i

theorem residueDiagonalProjection_mul (hπ : algebraMap A R π = 0)
    (X Y : {X : J.BlockCoordinates R // J.IsGramStabilizer X}) (i : J.ScaleIndex) :
    (J.residueDiagonalProjection hπ
      ⟨J.weightedMul X.val Y.val, J.isGramStabilizer_mul X.property Y.property⟩ i).val =
      (J.residueDiagonalProjection hπ X i).val * (J.residueDiagonalProjection hπ Y i).val :=
  J.weightedMul_residue_diag hπ X.val Y.val i

variable {T : Type*} [CommRing T] [Algebra A T]

/-- Entrywise base change in the diagonal orthogonal factors. -/
def mapResidueBlockIsometries (f : R →ₐ[A] T) (D : J.ResidueBlockIsometries R) :
    J.ResidueBlockIsometries T := by
  intro i
  refine ⟨(D i).val.map f, (D i).property.1.map f.toRingHom.mapMatrix, ?_⟩
  have hG : (J.normalizedGramOver R i).map f = J.normalizedGramOver T i := by
    ext a b
    simp only [normalizedGramOver, Matrix.map_apply, f.commutes]
  simpa only [Matrix.map_mul, Matrix.transpose_map, hG] using
    congrArg (fun M : Matrix (J.ScaleFiber i) (J.ScaleFiber i) R => M.map f) (D i).property.2

theorem residueDiagonalProjection_naturality (hπ : algebraMap A R π = 0)
    (hπT : algebraMap A T π = 0) (f : R →ₐ[A] T)
    (X : {X : J.BlockCoordinates R // J.IsGramStabilizer X}) :
    J.residueDiagonalProjection hπT (J.mapGramStabilizer f X) =
      J.mapResidueBlockIsometries f (J.residueDiagonalProjection hπ X) :=
  rfl

theorem residueDiagonalSection_naturality (hπ : algebraMap A R π = 0)
    (hπT : algebraMap A T π = 0) (f : R →ₐ[A] T) (D : J.ResidueBlockIsometries R) :
    J.mapGramStabilizer f (J.residueDiagonalSection hπ D) =
      J.residueDiagonalSection hπT (J.mapResidueBlockIsometries f D) := by
  apply Subtype.ext
  change J.mapBlocks f (J.residueBlockDiagonal fun i => (D i).val) =
    J.residueBlockDiagonal (fun i => (D i).val.map f)
  funext i j
  by_cases h : i = j
  · subst j
    simp [mapBlocks]
  · simp [mapBlocks, h]

end LocalDensity.Odd.JordanBasis
