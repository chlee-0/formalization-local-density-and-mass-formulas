import LocalDensityMass.LocalDensity.Odd.GramStabilizerResidueCardinality
import LocalDensityMass.LocalDensity.Odd.FiniteFieldDiagonalIsometryOrder
import Mathlib.LinearAlgebra.Matrix.Reindex

/-! The signed residue stabilizer order on the attained Jordan blocks. -/

noncomputable section

open LocalDensityMass Matrix
open scoped BigOperators Classical Matrix

namespace LocalDensity.Odd.JordanBasis

variable {A F : Type*} [CommRing A] [IsDomain A] [Field F]
  [Algebra A F] [IsFractionRing A F] {n : ℕ}
  {L : BasedLattice A F n} {π : A} (J : JordanBasis L π)
  {R : Type*} [Field R] [Fintype R] [Algebra A R]

private def orthogonalOrder (R : Type*) [Field R] [Fintype R] (rank : ℕ) (d : R) : ℤ :=
  let q : ℤ := Fintype.card R
  let m := rank / 2
  if rank = 0 then 1
  else if rank % 2 = 0 then
    2 * q ^ (m * (m - 1)) * (q ^ m - quadraticChar R ((-1) ^ m * d)) *
      ∏ j ∈ Finset.range (m - 1), (q ^ (2 * (j + 1)) - 1)
  else
    2 * q ^ (m * m) * ∏ j ∈ Finset.range m, (q ^ (2 * (j + 1)) - 1)

private theorem card_diagonal_eq_order (hR : ringChar R ≠ 2) {rank : ℕ}
    (a : Fin rank → R) (ha : ∀ k, a k ≠ 0) :
    (Nat.card (DiagonalGramIsometries a) : ℤ) =
      orthogonalOrder R rank (∏ k, a k) := by
  by_cases hz : rank = 0
  · subst rank
    rw [card_diagonalGramIsometries_zero]
    simp [orthogonalOrder]
  by_cases he : rank % 2 = 0
  · let r := rank / 2 - 1
    have hr : rank = 2 * r + 2 := by dsimp [r]; omega
    clear_value r
    subst rank
    rw [card_diagonalGramIsometries_even hR r a ha]
    have hhalf : (2 * r + 2) / 2 = r + 1 := by omega
    have hpar : (2 * r + 2) % 2 = 0 := by omega
    simp [orthogonalOrder, hhalf, hpar, Nat.mul_comm r (r + 1)]
  · let r := rank / 2
    have hr : rank = 2 * r + 1 := by dsimp [r]; omega
    clear_value r
    subst rank
    rw [card_diagonalGramIsometries_odd hR r a ha]
    have hhalf : (2 * r + 1) / 2 = r := by omega
    simp [orthogonalOrder, hhalf]

/-- The closed orthogonal order using the block rank and determinant. -/
def residueBlockOrder (R : Type*) [Field R] [Fintype R] [Algebra A R]
    (i : J.ScaleIndex) : ℤ :=
  orthogonalOrder R (Fintype.card (J.ScaleFiber i)) (J.normalizedGramOver R i).det

/-- The unit isometries of a normalized Jordan block have its signed order. -/
theorem card_residueBlockIsometries_eq_order (hR : ringChar R ≠ 2)
    (i : J.ScaleIndex) :
    (Nat.card {U : Matrix (J.ScaleFiber i) (J.ScaleFiber i) R //
      IsUnit U ∧ Uᵀ * J.normalizedGramOver R i * U = J.normalizedGramOver R i} : ℤ) =
      J.residueBlockOrder R i := by
  let e := Fintype.equivFin (J.ScaleFiber i)
  let E := Matrix.reindexAlgEquiv R R e
  let a := fun k => algebraMap A R (J.unit (e.symm k).val : A)
  have ha (k) : a k ≠ 0 :=
    ((J.unit (e.symm k).val).isUnit.map (algebraMap A R)).ne_zero
  have hdiag : E (J.normalizedGramOver R i) = Matrix.diagonal a := by
    ext k l
    change (J.normalizedGramOver R i) (e.symm k) (e.symm l) = _
    by_cases h : k = l
    · subst l
      simp [normalizedGramOver, normalizedGram, a]
    · have h' : e.symm k ≠ e.symm l := fun hkl => h (e.symm.injective hkl)
      simp [normalizedGramOver, normalizedGram, h, h']
  have hd : (∏ k, a k) = (J.normalizedGramOver R i).det := by
    rw [← Matrix.det_diagonal, ← hdiag]
    exact Matrix.det_reindex_self e _
  let iso : {U : Matrix (J.ScaleFiber i) (J.ScaleFiber i) R //
        IsUnit U ∧ Uᵀ * J.normalizedGramOver R i * U = J.normalizedGramOver R i} ≃
      DiagonalGramIsometries a :=
    E.toEquiv.subtypeEquiv fun U => by
      change (IsUnit U ∧ _) ↔ (IsUnit (E U) ∧ _)
      apply and_congr
      · exact ⟨fun h => h.map E.toMonoidHom, fun h => by simpa using h.map E.symm.toMonoidHom⟩
      · have htranspose : E Uᵀ = (E U)ᵀ := rfl
        have hmul : E (Uᵀ * J.normalizedGramOver R i * U) =
            (E U)ᵀ * Matrix.diagonal a * E U := by
          simp only [map_mul, htranspose, hdiag]
        change _ = _ ↔ (E U)ᵀ * Matrix.diagonal a * E U = Matrix.diagonal a
        rw [← hmul, ← hdiag, E.injective.eq_iff]
  rw [Nat.card_congr iso, card_diagonal_eq_order hR a ha, hd]
  rfl

/-- The total residue point count with the free lower blocks and signed factors. -/
theorem card_residueStabilizer_eq_signedOrder (hπ : algebraMap A R π = 0)
    (hR : ringChar R ≠ 2) :
    (Nat.card {X : J.BlockCoordinates R // J.IsGramStabilizer X} : ℤ) =
      (Fintype.card R : ℤ) ^ (∑ p : {p : J.ScaleIndex × J.ScaleIndex // p.1 < p.2},
        Fintype.card (J.ScaleFiber p.val.1) * Fintype.card (J.ScaleFiber p.val.2)) *
        ∏ i : J.ScaleIndex, J.residueBlockOrder R i := by
  rw [J.card_residueStabilizer hπ, Nat.cast_mul, Nat.cast_pow, Nat.card_eq_fintype_card,
    Nat.cast_prod]
  congr 1
  exact Finset.prod_congr rfl (fun i _ => J.card_residueBlockIsometries_eq_order hR i)

end LocalDensity.Odd.JordanBasis
