import LocalDensityMass.LocalDensity.Odd.GramStabilizerResidueDiagonal
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-! Fibres of the diagonal projection in Gan–Yu §§6.1–6.2. -/

noncomputable section

open LocalDensityMass
open scoped Matrix BigOperators

namespace LocalDensity.Odd.JordanBasis

variable {A F : Type*} [CommRing A] [IsDomain A] [Field F]
  [Algebra A F] [IsFractionRing A F] {n : ℕ}
  {L : BasedLattice A F n} {π : A} (J : JordanBasis L π)
  {R : Type*} [CommRing R] [Algebra A R]

private abbrev GroupedMatrix (R : Type*) := Matrix J.GroupedIndex J.GroupedIndex R

private def atBlock (M : J.GroupedMatrix R) (i j : J.ScaleIndex) :
    Matrix (J.ScaleFiber i) (J.ScaleFiber j) R :=
  fun a b => M ⟨i, a⟩ ⟨j, b⟩

omit [Algebra A R] in
private theorem atBlock_injective : Function.Injective (J.atBlock (R := R)) := by
  intro M N h
  ext ⟨i, a⟩ ⟨j, b⟩
  exact congrFun (congrFun (congrFun (congrFun h i) j) a) b

omit [Algebra A R] in
@[simp] private theorem atBlock_one (i : J.ScaleIndex) :
    J.atBlock (1 : J.GroupedMatrix R) i i = 1 := by
  ext a b
  simp [atBlock, Matrix.one_apply]

private def triangle {β : Type*} [LinearOrder β] (s : J.ScaleIndex → β)
    (X : J.BlockCoordinates R) : J.GroupedMatrix R :=
  fun a b => if s a.1 ≤ s b.1 then X a.1 b.1 a.2 b.2 else 0

private abbrev upper := J.triangle (R := R) id
private abbrev lower := J.triangle (R := R) OrderDual.toDual

omit [Algebra A R] in
private theorem triangle_triangular {β : Type*} [LinearOrder β] (s : J.ScaleIndex → β)
    (X : J.BlockCoordinates R) :
    (J.triangle s X).BlockTriangular (s ∘ Sigma.fst) := by
  intro a b h
  change s b.1 < s a.1 at h
  simp [triangle, not_le_of_gt h]

omit [Algebra A R] in
private theorem atBlock_triangle {β : Type*} [LinearOrder β] (s : J.ScaleIndex → β)
    (X : J.BlockCoordinates R) {i j : J.ScaleIndex} (h : s i ≤ s j) :
    J.atBlock (J.triangle s X) i j = X i j := by
  ext a b
  simp [atBlock, triangle, h]

omit [Algebra A R] in
private theorem atBlock_triangular_zero {β : Type*} [LinearOrder β] {s : J.ScaleIndex → β}
    {M : J.GroupedMatrix R} (hM : M.BlockTriangular (s ∘ Sigma.fst))
    {i j : J.ScaleIndex} (h : s j < s i) :
    J.atBlock M i j = 0 := by
  ext a b
  exact hM (i := ⟨i, a⟩) (j := ⟨j, b⟩) h

omit [Algebra A R] in
private theorem triangle_one {β : Type*} [LinearOrder β] (s : J.ScaleIndex → β) :
    J.triangle s (J.blockIdentity : J.BlockCoordinates R) = 1 := by
  ext a b
  by_cases h : a = b
  · subst b
    simp [triangle, blockIdentity]
  · simp [triangle, blockIdentity, Matrix.one_apply_ne h]

omit [Algebra A R] in
private theorem upper_one : J.upper (J.blockIdentity : J.BlockCoordinates R) = 1 :=
  J.triangle_one id

omit [Algebra A R] in
private theorem lower_one : J.lower (J.blockIdentity : J.BlockCoordinates R) = 1 :=
  J.triangle_one OrderDual.toDual

omit [Algebra A R] in
private theorem atBlock_mul {β : Type*} [LinearOrder β] {s : J.ScaleIndex → β}
    {M N : J.GroupedMatrix R} (hM : M.BlockTriangular (s ∘ Sigma.fst))
    (hN : N.BlockTriangular (s ∘ Sigma.fst)) (i j : J.ScaleIndex) :
    J.atBlock (M * N) i j =
      ∑ k ∈ Finset.univ.filter (fun k => s i ≤ s k ∧ s k ≤ s j),
        J.atBlock M i k * J.atBlock N k j := by
  ext a b
  change (M * N) ⟨i, a⟩ ⟨j, b⟩ = _
  rw [Matrix.sum_apply, Finset.sum_filter, Matrix.mul_apply, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hik : s i ≤ s k
  · by_cases hkj : s k ≤ s j
    · simp [hik, hkj, atBlock, Matrix.mul_apply]
    · simp only [hik, true_and, ite_eq_right hkj]
      apply Finset.sum_eq_zero
      intro c _
      rw [hN (i := ⟨k, c⟩) (j := ⟨j, b⟩) (lt_of_not_ge hkj), mul_zero]
  · simp only [hik, false_and, ite_false]
    apply Finset.sum_eq_zero
    intro c _
    rw [hM (i := ⟨i, a⟩) (j := ⟨k, c⟩) (lt_of_not_ge hik), zero_mul]

omit [Algebra A R] in
private theorem atBlock_mul_diag {β : Type*} [LinearOrder β] {s : J.ScaleIndex → β}
    (hs : Function.Injective s)
    {M N : J.GroupedMatrix R} (hM : M.BlockTriangular (s ∘ Sigma.fst))
    (hN : N.BlockTriangular (s ∘ Sigma.fst)) (i : J.ScaleIndex) :
    J.atBlock (M * N) i i = J.atBlock M i i * J.atBlock N i i := by
  rw [J.atBlock_mul hM hN]
  have hset : Finset.univ.filter (fun k => s i ≤ s k ∧ s k ≤ s i) = {i} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h => hs (le_antisymm h.2 h.1), by rintro rfl; exact ⟨le_rfl, le_rfl⟩⟩
  rw [hset, Finset.sum_singleton]

private theorem weightedMul_residue_interval (hπ : algebraMap A R π = 0)
    (X Y : J.BlockCoordinates R) (i j : J.ScaleIndex) :
    J.weightedMul X Y i j =
      ∑ k ∈ Finset.univ.filter (fun k : J.ScaleIndex =>
        min i.val j.val ≤ k.val ∧ k.val ≤ max i.val j.val), X i k * Y k j := by
  rw [J.weightedMul_apply, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : min i.val j.val ≤ k.val ∧ k.val ≤ max i.val j.val
  · have he : ((k.val - i.val) + (j.val - k.val)) - (j.val - i.val) = 0 := by omega
    rw [ite_eq_left hk, he, pow_zero, one_smul]
  · have he : ((k.val - i.val) + (j.val - k.val)) - (j.val - i.val) ≠ 0 := by omega
    rw [ite_eq_right hk, hπ, zero_pow he, zero_smul]

private theorem triangle_mul {β : Type*} [LinearOrder β] (s : J.ScaleIndex → β)
    (hs : ∀ {i j k}, s i ≤ s j →
      (s i ≤ s k ∧ s k ≤ s j ↔ min i.val j.val ≤ k.val ∧ k.val ≤ max i.val j.val))
    (hπ : algebraMap A R π = 0) (X Y : J.BlockCoordinates R) :
    J.triangle s (J.weightedMul X Y) = J.triangle s X * J.triangle s Y := by
  apply J.atBlock_injective
  funext i j
  have hX := J.triangle_triangular s X
  have hY := J.triangle_triangular s Y
  by_cases hij : s i ≤ s j
  · rw [J.atBlock_triangle s _ hij, J.weightedMul_residue_interval hπ, J.atBlock_mul hX hY]
    have hset : Finset.univ.filter (fun k : J.ScaleIndex =>
        min i.val j.val ≤ k.val ∧ k.val ≤ max i.val j.val) =
        Finset.univ.filter (fun k => s i ≤ s k ∧ s k ≤ s j) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (hs hij).symm
    rw [hset]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' := (Finset.mem_filter.mp hk).2
    rw [J.atBlock_triangle s X hk'.1, J.atBlock_triangle s Y hk'.2]
  · rw [J.atBlock_triangular_zero (J.triangle_triangular s _) (lt_of_not_ge hij),
      J.atBlock_triangular_zero (hX.mul hY) (lt_of_not_ge hij)]

private theorem upper_mul (hπ : algebraMap A R π = 0) (X Y : J.BlockCoordinates R) :
    J.upper (J.weightedMul X Y) = J.upper X * J.upper Y := by
  apply J.triangle_mul id _ hπ
  intro i j k hij
  change i.val ≤ j.val at hij
  change (i.val ≤ k.val ∧ k.val ≤ j.val) ↔ _
  rw [min_eq_left hij, max_eq_right hij]

private theorem lower_mul (hπ : algebraMap A R π = 0) (X Y : J.BlockCoordinates R) :
    J.lower (J.weightedMul X Y) = J.lower X * J.lower Y := by
  apply J.triangle_mul OrderDual.toDual _ hπ
  intro i j k hij
  change j.val ≤ i.val at hij
  change (k.val ≤ i.val ∧ j.val ≤ k.val) ↔ _
  rw [min_eq_right hij, max_eq_left hij, and_comm]

omit [Algebra A R] in
private theorem triangles_injective {X Y : J.BlockCoordinates R}
    (hU : J.upper X = J.upper Y) (hL : J.lower X = J.lower Y) : X = Y := by
  funext i j
  rcases le_total i j with hij | hji
  · simpa only [J.atBlock_triangle id _ hij] using congrArg (fun M => J.atBlock M i j) hU
  · have hji' : OrderDual.toDual i ≤ OrderDual.toDual j := hji
    simpa only [J.atBlock_triangle OrderDual.toDual _ hji'] using
      congrArg (fun M => J.atBlock M i j) hL

omit [Algebra A R] in
private theorem isUnit_of_triangular {β : Type*} [LinearOrder β] [Fintype β]
    (s : J.ScaleIndex ≃ β) {M : J.GroupedMatrix R}
    (hM : M.BlockTriangular (s ∘ Sigma.fst)) (h : ∀ i, IsUnit (J.atBlock M i i)) :
    IsUnit M := by
  apply (Matrix.isUnit_iff_isUnit_det M).mpr
  rw [hM.det_fintype]
  apply IsUnit.prod_univ_iff.mpr
  intro k
  let e : J.ScaleFiber (s.symm k) ≃ {a : J.GroupedIndex // (s ∘ Sigma.fst) a = k} :=
    Equiv.ofBijective (fun a => ⟨⟨s.symm k, a⟩, s.apply_symm_apply k⟩) (by
      constructor
      · intro a b hab
        cases hab
        rfl
      · rintro ⟨⟨i, a⟩, hi⟩
        have hi' : i = s.symm k := s.eq_symm_apply.mpr hi
        subst i
        exact ⟨a, rfl⟩)
  rw [← Matrix.det_submatrix_equiv_self e]
  exact (Matrix.isUnit_iff_isUnit_det _).mp (h (s.symm k))

omit [Algebra A R] in
private theorem triangular_inverse {β : Type*} [LinearOrder β] {s : J.ScaleIndex → β}
    {M : J.GroupedMatrix R} (hM : M.BlockTriangular (s ∘ Sigma.fst)) (h : IsUnit M) :
    M⁻¹.BlockTriangular (s ∘ Sigma.fst) := by
  let _ := Matrix.invertibleOfIsUnitDet M ((Matrix.isUnit_iff_isUnit_det M).mp h)
  exact Matrix.blockTriangular_inv_of_blockTriangular hM

private def joinTriangles (U L : J.GroupedMatrix R) : J.BlockCoordinates R :=
  fun i j => if i ≤ j then J.atBlock U i j else J.atBlock L i j

omit [Algebra A R] in
private theorem upper_join {U L : J.GroupedMatrix R}
    (hU : U.BlockTriangular (id ∘ Sigma.fst)) : J.upper (J.joinTriangles U L) = U := by
  ext ⟨i, a⟩ ⟨j, b⟩
  by_cases hij : i ≤ j
  · simp [triangle, joinTriangles, atBlock, hij]
  · simp [triangle, hij, hU (i := ⟨i, a⟩) (j := ⟨j, b⟩) (lt_of_not_ge hij)]

omit [Algebra A R] in
private theorem lower_join {U L : J.GroupedMatrix R}
    (hL : L.BlockTriangular (OrderDual.toDual ∘ Sigma.fst))
    (hdiag : ∀ i, J.atBlock U i i = J.atBlock L i i) :
    J.lower (J.joinTriangles U L) = L := by
  ext ⟨i, a⟩ ⟨j, b⟩
  by_cases hji : j ≤ i
  · by_cases hij : i ≤ j
    · have h : i = j := le_antisymm hij hji
      subst j
      simpa [triangle, joinTriangles, atBlock] using congrFun (congrFun (hdiag i) a) b
    · simp [triangle, joinTriangles, atBlock, hji, hij]
  · have hz := hL (i := ⟨i, a⟩) (j := ⟨j, b⟩) (lt_of_not_ge hji)
    simp [triangle, hji, hz]

private theorem residue_weightedUnit_of_diagonal (hπ : algebraMap A R π = 0)
    (X : J.BlockCoordinates R) (hX : ∀ i, IsUnit (X i i)) :
    IsUnit (J.weightedUnitDet X) := by
  let U := J.upper X
  let L := J.lower X
  have hUt := J.triangle_triangular id X
  have hLt := J.triangle_triangular OrderDual.toDual X
  have hU : IsUnit U :=
    J.isUnit_of_triangular (Equiv.refl _) hUt fun i => by
      rw [J.atBlock_triangle id X (le_refl i)]
      exact hX i
  have hL : IsUnit L :=
    J.isUnit_of_triangular OrderDual.toDual hLt fun i => by
      rw [J.atBlock_triangle OrderDual.toDual X (le_refl (OrderDual.toDual i))]
      exact hX i
  have hUd := (Matrix.isUnit_iff_isUnit_det U).mp hU
  have hLd := (Matrix.isUnit_iff_isUnit_det L).mp hL
  have hUit := J.triangular_inverse hUt hU
  have hLit := J.triangular_inverse hLt hL
  have hdiag (i : J.ScaleIndex) : J.atBlock U⁻¹ i i = J.atBlock L⁻¹ i i := by
    have h₁ : X i i * J.atBlock U⁻¹ i i = 1 := by
      rw [← J.atBlock_triangle id X (le_refl i), ← J.atBlock_mul_diag (s := id)
        Function.injective_id hUt hUit i, U.mul_nonsing_inv hUd, J.atBlock_one]
    have h₂ : X i i * J.atBlock L⁻¹ i i = 1 := by
      rw [← J.atBlock_triangle OrderDual.toDual X (le_refl (OrderDual.toDual i)),
        ← J.atBlock_mul_diag OrderDual.toDual.injective hLt hLit i, L.mul_nonsing_inv hLd,
        J.atBlock_one]
    exact (hX i).mul_left_cancel (h₁.trans h₂.symm)
  let Y := J.joinTriangles U⁻¹ L⁻¹
  have hYu : J.upper Y = U⁻¹ := J.upper_join hUit
  have hYl : J.lower Y = L⁻¹ := J.lower_join hLit hdiag
  apply (J.weightedUnitDet_isUnit_iff X).mpr
  refine ⟨Y, ?_, ?_⟩
  · apply J.triangles_injective
    · rw [J.upper_mul hπ, hYu, J.upper_one, U.mul_nonsing_inv hUd]
    · rw [J.lower_mul hπ, hYl, J.lower_one, L.mul_nonsing_inv hLd]
  · apply J.triangles_injective
    · rw [J.upper_mul hπ, hYu, J.upper_one, U.nonsing_inv_mul hUd]
    · rw [J.lower_mul hπ, hYl, J.lower_one, L.nonsing_inv_mul hLd]

private def residueForm : J.GroupedMatrix R :=
  Matrix.diagonal fun a => algebraMap A R (J.unit a.2.val : A)

private theorem isUnit_transpose {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι R} (h : IsUnit M) : IsUnit Mᵀ := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  rw [Matrix.det_transpose]
  exact (Matrix.isUnit_iff_isUnit_det M).mp h

private theorem residueForm_unit : IsUnit (J.residueForm (R := R)) :=
  Matrix.isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun a => (J.unit a.2.val).isUnit.map (algebraMap A R))

private theorem residueForm_triangular :
    (J.residueForm (R := R)).BlockTriangular (id ∘ Sigma.fst) :=
  Matrix.blockTriangular_diagonal _

private theorem atBlock_residueForm (i : J.ScaleIndex) :
    J.atBlock (J.residueForm (R := R)) i i = J.normalizedGramOver R i := by
  ext a b
  by_cases h : a = b <;> simp [atBlock, residueForm, normalizedGramOver, normalizedGram, h]

private theorem atBlock_residueForm_unit (i : J.ScaleIndex) :
    IsUnit (J.normalizedGramOver R i) :=
  (J.normalizedGram_isUnit i).map (RingHom.mapMatrix (algebraMap A R))

private abbrev gramCoefficient (B : J.GroupedMatrix R) := Bᵀ * J.residueForm (R := R)

private theorem gramCoefficient_triangular {B : J.GroupedMatrix R}
    (hB : B.BlockTriangular (OrderDual.toDual ∘ Sigma.fst)) :
    (J.gramCoefficient B).BlockTriangular (id ∘ Sigma.fst) := by
  have ht : Bᵀ.BlockTriangular (id ∘ Sigma.fst) := fun _ _ hab => hB hab
  exact ht.mul J.residueForm_triangular

private theorem atBlock_gramCoefficient (B : J.GroupedMatrix R) (i k : J.ScaleIndex) :
    J.atBlock (J.gramCoefficient B) i k =
      (J.atBlock B k i)ᵀ * J.normalizedGramOver R k := by
  have hG : J.normalizedGramOver R k =
      Matrix.diagonal fun a => algebraMap A R (J.unit a.val : A) := by
    ext a b
    by_cases h : a = b <;> simp [normalizedGramOver, normalizedGram, h]
  rw [hG]
  ext a b
  simp [atBlock, gramCoefficient, residueForm]

private abbrev gramUpper (X : J.BlockCoordinates R) :=
  J.gramCoefficient (J.lower X) * J.upper X

private theorem gramUpper_triangular (X : J.BlockCoordinates R) :
    (J.gramUpper X).BlockTriangular (id ∘ Sigma.fst) :=
  (J.gramCoefficient_triangular (J.triangle_triangular OrderDual.toDual X)).mul
    (J.triangle_triangular id X)

private theorem atBlock_gramUpper (hπ : algebraMap A R π = 0)
    (X : J.BlockCoordinates R) {i j : J.ScaleIndex} (hij : i ≤ j) :
    J.atBlock (J.gramUpper X) i j = J.dividedGram X i j := by
  rw [J.atBlock_mul (J.gramCoefficient_triangular (J.triangle_triangular OrderDual.toDual X))
    (J.triangle_triangular id X), J.dividedGram_residue_interval hπ X hij]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' := (Finset.mem_filter.mp hk).2
  rw [J.atBlock_gramCoefficient, J.atBlock_triangle OrderDual.toDual X hk'.1,
    J.atBlock_triangle id X hk'.2]

private theorem gramUpper_identity :
    J.gramUpper (J.blockIdentity : J.BlockCoordinates R) = J.residueForm := by
  change (J.lower J.blockIdentity)ᵀ * J.residueForm * J.upper J.blockIdentity = _
  rw [J.lower_one, J.upper_one, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]

private theorem gramUpper_eq_form_iff (hπ : algebraMap A R π = 0) (X : J.BlockCoordinates R) :
    J.gramUpper X = J.residueForm ↔ J.dividedGram X = J.originalDividedGram := by
  rw [← J.gramUpper_identity]
  constructor
  · intro h
    have hupper (i j : J.ScaleIndex) (hij : i ≤ j) :
        J.dividedGram X i j = J.dividedGram J.blockIdentity i j := by
      rw [← J.atBlock_gramUpper hπ X hij, h, J.atBlock_gramUpper hπ J.blockIdentity hij]
    funext i j
    rcases le_total i j with hij | hji
    · exact hupper i j hij
    · rw [originalDividedGram, ← J.dividedGram_symmetric X i j,
        ← J.dividedGram_symmetric J.blockIdentity i j, hupper j i hji]
  · intro h
    apply J.atBlock_injective
    funext i j
    by_cases hij : i ≤ j
    · rw [J.atBlock_gramUpper hπ X hij, J.atBlock_gramUpper hπ J.blockIdentity hij, h]
      rfl
    · rw [J.atBlock_triangular_zero (J.gramUpper_triangular X) (lt_of_not_ge hij),
        J.atBlock_triangular_zero (J.gramUpper_triangular J.blockIdentity) (lt_of_not_ge hij)]

/-- The freely prescribed block at position `(j,i)` for each strict scale pair `i<j`. -/
abbrev ResidueLowerBlocks (R : Type*) :=
  (p : {p : J.ScaleIndex × J.ScaleIndex // p.1 < p.2}) →
    Matrix (J.ScaleFiber p.val.2) (J.ScaleFiber p.val.1) R

/-- The fibre over the given family in the divided stabilizer. -/
abbrev ResidueDiagonalFiber (hπ : algebraMap A R π = 0) (D : J.ResidueBlockIsometries R) :=
  {X : {X : J.BlockCoordinates R // J.IsGramStabilizer X} //
    J.residueDiagonalProjection hπ X = D}

private def readLower (X : J.BlockCoordinates R) : J.ResidueLowerBlocks R :=
  fun p => X p.val.2 p.val.1

private def prescribedBlocks (D : J.ResidueBlockIsometries R) (B : J.ResidueLowerBlocks R) :
    J.BlockCoordinates R :=
  fun i j => if h : j < i then B ⟨(j, i), h⟩ else if h' : j = i then by subst j; exact (D i).val
    else 0

private theorem prescribedBlocks_diag (D : J.ResidueBlockIsometries R) (B : J.ResidueLowerBlocks R)
    (i : J.ScaleIndex) : J.prescribedBlocks D B i i = (D i).val := by
  simp [prescribedBlocks]

omit [Algebra A R] in
private theorem lower_eq_of_diagonal_and_lower {X Y : J.BlockCoordinates R}
    (hdiag : ∀ i, X i i = Y i i) (hlo : J.readLower X = J.readLower Y) : J.lower X = J.lower Y := by
  ext ⟨i, a⟩ ⟨j, b⟩
  change (if j ≤ i then X i j a b else 0) = (if j ≤ i then Y i j a b else 0)
  rcases lt_trichotomy j i with h | h | h
  · simp only [h.le, ite_true]
    exact congrFun (congrFun (congrFun hlo ⟨(j, i), h⟩) a) b
  · subst j
    simp [hdiag]
  · simp [not_le_of_gt h]

/-- Solve the triangular system for a whole upper column at once. Its
entries in decreasing row order are the descending divided Gram solve. -/
private def liftResidueLower (hπ : algebraMap A R π = 0)
    (D : J.ResidueBlockIsometries R) (B : J.ResidueLowerBlocks R) :
    {X : J.ResidueDiagonalFiber hπ D // J.readLower X.val.val = B} := by
  let P := J.prescribedBlocks D B
  let Bmat := J.lower P
  have hBt := J.triangle_triangular OrderDual.toDual P
  have hBdiag (i : J.ScaleIndex) : J.atBlock Bmat i i = (D i).val := by
    change J.atBlock (J.lower P) i i = _
    rw [J.atBlock_triangle OrderDual.toDual P (le_refl (OrderDual.toDual i))]
    exact J.prescribedBlocks_diag D B i
  have hBu : IsUnit Bmat :=
    J.isUnit_of_triangular OrderDual.toDual hBt fun i => (hBdiag i).symm ▸ (D i).property.1
  let C := J.gramCoefficient Bmat
  have hCt := J.gramCoefficient_triangular hBt
  have hCu : IsUnit C := (isUnit_transpose hBu).mul J.residueForm_unit
  let U := C⁻¹ * J.residueForm
  have hUt := (J.triangular_inverse hCt hCu).mul J.residueForm_triangular
  have hSolve : C * U = J.residueForm :=
    C.mul_nonsing_inv_cancel_left _ ((Matrix.isUnit_iff_isUnit_det C).mp hCu)
  have hCdiag (i : J.ScaleIndex) :
      J.atBlock C i i = (D i).valᵀ * J.normalizedGramOver R i := by
    change J.atBlock (J.gramCoefficient Bmat) i i = _
    rw [J.atBlock_gramCoefficient, hBdiag]
  have hUdiag (i : J.ScaleIndex) : J.atBlock U i i = (D i).val := by
    have hprod : J.atBlock C i i * J.atBlock U i i = J.normalizedGramOver R i := by
      rw [← J.atBlock_mul_diag Function.injective_id hCt hUt i, hSolve, J.atBlock_residueForm]
    rw [hCdiag] at hprod
    exact ((isUnit_transpose (D i).property.1).mul
      (J.atBlock_residueForm_unit i)).mul_left_cancel (hprod.trans (D i).property.2.symm)
  let X := J.joinTriangles U Bmat
  have hXu : J.upper X = U := J.upper_join hUt
  have hXl : J.lower X = Bmat := J.lower_join hBt fun i => (hUdiag i).trans (hBdiag i).symm
  have hXdiag (i : J.ScaleIndex) : X i i = (D i).val := by
    rw [← J.atBlock_triangle id X (le_refl i)]
    change J.atBlock (J.upper X) i i = _
    rw [hXu, hUdiag]
  have hX : J.IsGramStabilizer X := by
    refine ⟨J.residue_weightedUnit_of_diagonal hπ X (fun i => (hXdiag i).symm ▸ (D i).property.1), ?_⟩
    apply (J.gramUpper_eq_form_iff hπ X).mp
    change J.gramCoefficient (J.lower X) * J.upper X = _
    rw [hXl, hXu]
    exact hSolve
  refine ⟨⟨⟨X, hX⟩, ?_⟩, ?_⟩
  · funext i
    exact Subtype.ext (hXdiag i)
  · funext ⟨⟨i, j⟩, hij⟩
    change (if j ≤ i then J.atBlock U j i else J.atBlock Bmat j i) = B ⟨(i, j), hij⟩
    rw [ite_eq_right (not_le_of_gt hij)]
    change J.atBlock (J.lower P) j i = _
    rw [J.atBlock_triangle OrderDual.toDual P (show OrderDual.toDual j ≤ OrderDual.toDual i from hij.le)]
    simp [P, prescribedBlocks, hij]

private theorem residueFiber_readLower_injective (hπ : algebraMap A R π = 0)
    (D : J.ResidueBlockIsometries R) :
    Function.Injective (fun X : J.ResidueDiagonalFiber hπ D => J.readLower X.val.val) := by
  intro X Y hlo
  apply Subtype.ext
  apply Subtype.ext
  have hdiag (Z : J.ResidueDiagonalFiber hπ D) (i : J.ScaleIndex) :
      Z.val.val i i = (D i).val :=
    congrArg Subtype.val (congrFun Z.property i)
  have hL := J.lower_eq_of_diagonal_and_lower (fun i => (hdiag X i).trans (hdiag Y i).symm) hlo
  apply J.triangles_injective _ hL
  have hX := (J.gramUpper_eq_form_iff hπ X.val.val).mpr X.val.property.2
  have hY := (J.gramUpper_eq_form_iff hπ Y.val.val).mpr Y.val.property.2
  have hBt := J.triangle_triangular OrderDual.toDual Y.val.val
  have hBu := J.isUnit_of_triangular OrderDual.toDual hBt fun i => by
    rw [J.atBlock_triangle OrderDual.toDual Y.val.val (le_refl (OrderDual.toDual i)), hdiag]
    exact (D i).property.1
  have hCu : IsUnit (J.gramCoefficient (J.lower Y.val.val)) :=
    (isUnit_transpose hBu).mul J.residueForm_unit
  apply hCu.mul_left_cancel
  change J.gramCoefficient (J.lower Y.val.val) * J.upper X.val.val =
    J.gramCoefficient (J.lower Y.val.val) * J.upper Y.val.val
  change J.gramCoefficient (J.lower X.val.val) * J.upper X.val.val = _ at hX
  rw [hL] at hX
  exact hX.trans hY.symm

/-- Reading the strict lower blocks identifies each fibre with its free arrays. -/
def residueDiagonalFiberEquiv (hπ : algebraMap A R π = 0) (D : J.ResidueBlockIsometries R) :
    J.ResidueDiagonalFiber hπ D ≃ J.ResidueLowerBlocks R where
  toFun X := J.readLower X.val.val
  invFun B := (J.liftResidueLower hπ D B).val
  left_inv X := J.residueFiber_readLower_injective hπ D
    (J.liftResidueLower hπ D (J.readLower X.val.val)).property
  right_inv B := (J.liftResidueLower hπ D B).property

theorem residueDiagonalFiberEquiv_apply (hπ : algebraMap A R π = 0)
    (D : J.ResidueBlockIsometries R) (X : J.ResidueDiagonalFiber hπ D)
    (p : {p : J.ScaleIndex × J.ScaleIndex // p.1 < p.2}) :
    J.residueDiagonalFiberEquiv hπ D X p = X.val.val p.val.2 p.val.1 := rfl

variable {T : Type*} [CommRing T] [Algebra A T]

/-- Base change of the prescribed diagonal fibre uses the point map. -/
def mapResidueDiagonalFiber (hπ : algebraMap A R π = 0) (hπT : algebraMap A T π = 0)
    (f : R →ₐ[A] T) (D : J.ResidueBlockIsometries R) (X : J.ResidueDiagonalFiber hπ D) :
    J.ResidueDiagonalFiber hπT (J.mapResidueBlockIsometries f D) :=
  ⟨J.mapGramStabilizer f X.val, (J.residueDiagonalProjection_naturality hπ hπT f X.val).trans
    (congrArg (J.mapResidueBlockIsometries f) X.property)⟩

theorem residueDiagonalFiberEquiv_naturality (hπ : algebraMap A R π = 0)
    (hπT : algebraMap A T π = 0) (f : R →ₐ[A] T)
    (D : J.ResidueBlockIsometries R) (X : J.ResidueDiagonalFiber hπ D) :
    J.residueDiagonalFiberEquiv hπT (J.mapResidueBlockIsometries f D)
      (J.mapResidueDiagonalFiber hπ hπT f D X) =
      fun p => (J.residueDiagonalFiberEquiv hπ D X p).map f := rfl

/-- Over a finite residue algebra the fibre has one free entry for each
ordered pair of basis elements from two distinct scale blocks. -/
theorem card_residueDiagonalFiber [Finite R] (hπ : algebraMap A R π = 0)
    (D : J.ResidueBlockIsometries R) :
    Nat.card (J.ResidueDiagonalFiber hπ D) = Nat.card R ^
      ∑ p : {p : J.ScaleIndex × J.ScaleIndex // p.1 < p.2},
        Fintype.card (J.ScaleFiber p.val.1) * Fintype.card (J.ScaleFiber p.val.2) := by
  classical
  rw [Nat.card_congr (J.residueDiagonalFiberEquiv hπ D)]
  unfold ResidueLowerBlocks
  rw [Nat.card_pi]
  simp only [Matrix.card_matrix, Nat.card_eq_fintype_card]
  rw [Finset.prod_pow_eq_pow_sum]

end LocalDensity.Odd.JordanBasis
