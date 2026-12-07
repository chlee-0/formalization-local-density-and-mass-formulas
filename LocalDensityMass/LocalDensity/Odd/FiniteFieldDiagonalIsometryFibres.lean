import LocalDensityMass.LocalDensity.Odd.FiniteFieldDiagonalReflection
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! First-column fibres for the supplied diagonal Gram. -/

open Matrix
open scoped BigOperators Matrix

namespace LocalDensity.Odd

variable {F : Type*} [Field F] {n : ℕ}

/-- Unit matrices preserving the Gram of the given diagonal coefficients. -/
abbrev DiagonalGramIsometries (a : Fin n → F) :=
  {U : Matrix (Fin n) (Fin n) F // IsUnit U ∧ Uᵀ * diagonal a * U = diagonal a}

private def firstBasisVector : Fin (n + 1) → F := Pi.single 0 1

private theorem one_col_zero :
    (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) F).col 0 = firstBasisVector := by
  ext i
  simp [Matrix.col, Matrix.one_apply, firstBasisVector, Pi.single_apply]

private theorem gram_entry (a : Fin n → F) (U : Matrix (Fin n) (Fin n) F) (i j : Fin n) :
    (Uᵀ * diagonal a * U) i j = ∑ k, U k i * a k * U k j := by
  rw [Matrix.mul_apply]
  simp only [mul_diagonal, transpose_apply]

/-- The first column of an isometry has norm given by the first Gram entry. -/
def diagonalIsometryFirstColumn (a : Fin (n + 1) → F) (U : DiagonalGramIsometries a) :
    {v : Fin (n + 1) → F // diagonalNorm a v = a 0} := by
  refine ⟨U.val.col 0, ?_⟩
  have h := congrFun (congrFun U.property.2 0) 0
  rw [gram_entry, diagonal_apply_eq] at h
  simpa only [diagonalNorm, Matrix.col, transpose_apply, pow_two, mul_left_comm, mul_comm, mul_assoc] using h

/-- Extend an isometry of the tail by the identity on the first basis vector. -/
private def extendIdentity (T : Matrix (Fin n) (Fin n) F) : Matrix (Fin (n + 1)) (Fin (n + 1)) F :=
  Matrix.of fun i j => Fin.cases (Fin.cases 1 (fun _ => 0) j)
    (fun k => Fin.cases 0 (T k) j) i

@[simp] private theorem extend_zero_zero (T : Matrix (Fin n) (Fin n) F) :
    extendIdentity T 0 0 = 1 := by simp [extendIdentity]

@[simp] private theorem extend_zero_succ (T : Matrix (Fin n) (Fin n) F) (i : Fin n) :
    extendIdentity T 0 i.succ = 0 := by simp [extendIdentity]

@[simp] private theorem extend_succ_zero (T : Matrix (Fin n) (Fin n) F) (i : Fin n) :
    extendIdentity T i.succ 0 = 0 := by simp [extendIdentity]

@[simp] private theorem extend_succ_succ (T : Matrix (Fin n) (Fin n) F) (i j : Fin n) :
    extendIdentity T i.succ j.succ = T i j := by simp [extendIdentity]

private theorem extend_tail (T : Matrix (Fin n) (Fin n) F) :
    (extendIdentity T).submatrix Fin.succ Fin.succ = T := by
  ext i j
  exact extend_succ_succ T i j

private theorem extend_first_col (T : Matrix (Fin n) (Fin n) F) :
    (extendIdentity T).col 0 = firstBasisVector := by
  ext i
  cases i using Fin.cases <;> simp [Matrix.col, firstBasisVector]

private theorem diagonal_succ_succ (a : Fin (n + 1) → F) (i j : Fin n) :
    diagonal a i.succ j.succ = diagonal (Fin.tail a) i j := by
  exact congrFun (congrFun (submatrix_diagonal a Fin.succ (Fin.succ_injective n)) i) j

private theorem extend_det (T : Matrix (Fin n) (Fin n) F) :
    (extendIdentity T).det = T.det := by
  rw [det_succ_column_zero, Fin.sum_univ_succ]
  simp [extend_tail]

private theorem extend_gram_iff (a : Fin (n + 1) → F) (T : Matrix (Fin n) (Fin n) F) :
    (extendIdentity T)ᵀ * diagonal a * extendIdentity T = diagonal a ↔
      Tᵀ * diagonal (Fin.tail a) * T = diagonal (Fin.tail a) := by
  constructor
  · intro h
    ext i j
    have h' := congrFun (congrFun h i.succ) j.succ
    simpa only [gram_entry, Fin.sum_univ_succ, extend_zero_succ, extend_succ_succ,
      zero_mul, zero_add, diagonal_succ_succ, Fin.tail] using h'
  · intro h
    ext i j
    cases i using Fin.cases <;> cases j using Fin.cases
    · simp [gram_entry, Fin.sum_univ_succ]
    · rename_i j
      rw [diagonal_apply_ne a (Ne.symm (Fin.succ_ne_zero j))]
      simp [gram_entry, Fin.sum_univ_succ]
    · simp [gram_entry, Fin.sum_univ_succ, diagonal_apply_ne, Fin.succ_ne_zero]
    · rename_i i j
      have h' := congrFun (congrFun h i) j
      simpa only [gram_entry, Fin.sum_univ_succ, extend_zero_succ, extend_succ_succ,
        zero_mul, zero_add, diagonal_succ_succ, Fin.tail] using h'

private theorem fixed_first_column_is_block_diagonal (a : Fin (n + 1) → F)
    (ha : a 0 ≠ 0) (U : DiagonalGramIsometries a)
    (hcol : U.val.col 0 = firstBasisVector) :
    extendIdentity (U.val.submatrix Fin.succ Fin.succ) = U.val := by
  have h00 : U.val 0 0 = 1 := by
    simpa [Matrix.col, firstBasisVector] using congrFun hcol 0
  have hs0 (i : Fin n) : U.val i.succ 0 = 0 := by
    simpa [Matrix.col, firstBasisVector] using congrFun hcol i.succ
  have h0s (i : Fin n) : U.val 0 i.succ = 0 := by
    have h := congrFun (congrFun U.property.2 0) i.succ
    rw [gram_entry, Fin.sum_univ_succ] at h
    rw [diagonal_apply_ne a (Ne.symm (Fin.succ_ne_zero i))] at h
    simp only [h00, one_mul, hs0, zero_mul, Finset.sum_const_zero, add_zero] at h
    exact (mul_eq_zero.mp h).resolve_left ha
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [h00, hs0, h0s]

/-- Deleting the first row and column identifies the stabilizer of the first basis
vector with the unit isometries of the tail Gram. -/
def diagonalIsometryFixedFirstColumnEquiv (a : Fin (n + 1) → F) (ha : a 0 ≠ 0) :
    {U : DiagonalGramIsometries a // U.val.col 0 = Pi.single 0 1} ≃
      DiagonalGramIsometries (Fin.tail a) where
  toFun U := by
    let T := U.val.val.submatrix Fin.succ Fin.succ
    have hT : extendIdentity T = U.val.val :=
      fixed_first_column_is_block_diagonal a ha U.val U.property
    refine ⟨T, ?_, (extend_gram_iff a T).mp ?_⟩
    · rw [isUnit_iff_isUnit_det, ← extend_det T, hT, ← isUnit_iff_isUnit_det]
      exact U.val.property.1
    · rw [hT]
      exact U.val.property.2
  invFun T :=
    ⟨⟨extendIdentity T.val, by
        rw [isUnit_iff_isUnit_det, extend_det, ← isUnit_iff_isUnit_det]
        exact T.property.1,
      (extend_gram_iff a T.val).mpr T.property.2⟩, extend_first_col T.val⟩
  left_inv U := by
    apply Subtype.ext
    apply Subtype.ext
    exact fixed_first_column_is_block_diagonal a ha U.val U.property
  right_inv T := Subtype.ext (extend_tail T.val)

private theorem gram_mul {a : Fin n → F} {U V : Matrix (Fin n) (Fin n) F}
    (hU : Uᵀ * diagonal a * U = diagonal a) (hV : Vᵀ * diagonal a * V = diagonal a) :
    (U * V)ᵀ * diagonal a * (U * V) = diagonal a := by
  calc
    (U * V)ᵀ * diagonal a * (U * V) = Vᵀ * (Uᵀ * diagonal a * U) * V := by
      rw [transpose_mul]
      simp only [Matrix.mul_assoc]
    _ = diagonal a := by rw [hU, hV]

private theorem gram_inv {a : Fin n → F} (g : (Matrix (Fin n) (Fin n) F)ˣ)
    (hg : g.valᵀ * diagonal a * g.val = diagonal a) :
    (g⁻¹).valᵀ * diagonal a * (g⁻¹).val = diagonal a := by
  let G : Matrix (Fin n) (Fin n) F := g.val
  let V : Matrix (Fin n) (Fin n) F := (g⁻¹).val
  have hGV : G * V = 1 := g.mul_inv
  change Vᵀ * diagonal a * V = diagonal a
  calc
    Vᵀ * diagonal a * V = Vᵀ * (Gᵀ * diagonal a * G) * V := by rw [hg]
    _ = (G * V)ᵀ * diagonal a * (G * V) := by
      rw [transpose_mul]
      simp only [Matrix.mul_assoc]
    _ = diagonal a := by rw [hGV, transpose_one, one_mul, mul_one]

private def translateFirstColumnFibre (a : Fin (n + 1) → F)
    (v : {v : Fin (n + 1) → F // diagonalNorm a v = a 0})
    (g : (Matrix (Fin (n + 1)) (Fin (n + 1)) F)ˣ)
    (hg : g.valᵀ * diagonal a * g.val = diagonal a)
    (hcol : g.val.col 0 = v.val) :
    {U : DiagonalGramIsometries a // diagonalIsometryFirstColumn a U = v} ≃
      {U : DiagonalGramIsometries a // U.val.col 0 = Pi.single 0 1} where
  toFun U := by
    refine ⟨⟨(g⁻¹).val * U.val.val, (g⁻¹).isUnit.mul U.val.property.1,
      gram_mul (gram_inv g hg) U.val.property.2⟩, ?_⟩
    change ((g⁻¹).val * U.val.val).col 0 = firstBasisVector
    have hv : U.val.val.col 0 = v.val := congrArg Subtype.val U.property
    rw [col_mul_eq_mulVec_col, hv, ← hcol, ← col_mul_eq_mulVec_col, g.inv_mul, one_col_zero]
  invFun T := by
    refine ⟨⟨g.val * T.val.val, g.isUnit.mul T.val.property.1, gram_mul hg T.val.property.2⟩, ?_⟩
    apply Subtype.ext
    change (g.val * T.val.val).col 0 = v.val
    rw [col_mul_eq_mulVec_col, T.property, mulVec_single_one, hcol]
  left_inv U := by
    apply Subtype.ext
    apply Subtype.ext
    exact g.mul_inv_cancel_left U.val.val
  right_inv T := by
    apply Subtype.ext
    apply Subtype.ext
    exact g.inv_mul_cancel_left T.val.val

/-- The entire fibre over a first column identifies with the tail isometries. -/
noncomputable def diagonalIsometryFirstColumnFibreEquiv (hF : ringChar F ≠ 2)
    (a : Fin (n + 1) → F) (ha : a 0 ≠ 0)
    (v : {v : Fin (n + 1) → F // diagonalNorm a v = a 0}) :
    {U : DiagonalGramIsometries a // diagonalIsometryFirstColumn a U = v} ≃
      DiagonalGramIsometries (Fin.tail a) := by
  classical
  let h := exists_diagonalIsometry_firstCol hF a v.val ha v.property
  let U := Classical.choose h
  have hU := Classical.choose_spec h
  let g := hU.1.unit
  have hg : g.val = U := hU.1.unit_spec
  have hGram : g.valᵀ * diagonal a * g.val =
      diagonal a := by rw [hg]; exact hU.2.1
  have hcol : g.val.col 0 = v.val := by rw [hg]; exact hU.2.2
  exact (translateFirstColumnFibre a v g hGram hcol).trans
    (diagonalIsometryFixedFirstColumnEquiv a ha)

theorem card_diagonalGramIsometries_zero (a : Fin 0 → F) :
    Nat.card (DiagonalGramIsometries a) = 1 := by
  let : Nonempty (DiagonalGramIsometries a) :=
    ⟨⟨1, isUnit_one, by simp⟩⟩
  exact Nat.card_unique

/-- The orthogonal order recurrence using the norm fibre and the tail Gram. -/
theorem card_diagonalGramIsometries_succ [Fintype F] (hF : ringChar F ≠ 2)
    (a : Fin (n + 1) → F) (ha : a 0 ≠ 0) :
    Nat.card (DiagonalGramIsometries a) =
      diagonalNormCount a (a 0) * Nat.card (DiagonalGramIsometries (Fin.tail a)) := by
  let e := (Equiv.sigmaFiberEquiv (diagonalIsometryFirstColumn a)).symm.trans
    (Equiv.sigmaEquivProdOfEquiv (diagonalIsometryFirstColumnFibreEquiv hF a ha))
  exact (Nat.card_congr e).trans (Nat.card_prod _ _)

end LocalDensity.Odd
