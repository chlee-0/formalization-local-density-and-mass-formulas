import LocalDensityMass.LocalDensity.Basic.CongruenceCount
import LocalDensityMass.LocalDensity.Odd.GroupedGramExponents

/-! Transport the odd Jordan Gram count to the lattice basis. -/

noncomputable section

open LocalDensityMass

namespace LocalDensity.Odd.JordanBasis

variable {A F : Type*} [CommRing A] [IsDomain A] [Field F]
  [Algebra A F] [IsFractionRing A F] {n : ℕ}
  {L : BasedLattice A F n} {π : A} (J : JordanBasis L π)

private def groupedBasisCoordinates : (J.GroupedIndex → A) ≃ₗ[A] (Fin n → A) :=
  (LinearEquiv.piCurry A (fun (s : J.ScaleIndex) (_ : J.ScaleFiber s) => A)).trans
    J.groupedCoordinates

omit [IsDomain A] in
private theorem coordinate_mul_inverse {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (e : (ι → A) ≃ₗ[A] (κ → A)) :
    e.toLinearMap.toMatrix' * e.symm.toLinearMap.toMatrix' = 1 := by
  have h : e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id := by
    apply LinearMap.ext
    intro x
    exact e.apply_symm_apply x
  rw [← LinearMap.toMatrix'_comp, h, LinearMap.toMatrix'_id]

private def groupedBasisMatrix : Matrix (Fin n) J.GroupedIndex A :=
  (groupedBasisCoordinates J).toLinearMap.toMatrix'

private def inverseGroupedBasisMatrix : Matrix J.GroupedIndex (Fin n) A :=
  (groupedBasisCoordinates J).symm.toLinearMap.toMatrix'

private theorem coordinate_gram :
    (groupedBasisMatrix J).transpose * L.gram * groupedBasisMatrix J = J.groupedGram A := by
  let e := groupedBasisCoordinates J
  have hPair : L.h.comp e.toLinearMap e.toLinearMap = (J.groupedGram A).toBilin' := by
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    exact (J.groupedGram_pairing (fun i a => x ⟨i, a⟩) (fun i a => y ⟨i, a⟩)).symm
  have hMatrix := congrArg LinearMap.BilinForm.toMatrix' hPair
  rw [LinearMap.BilinForm.toMatrix'_comp] at hMatrix
  simpa only [e, groupedBasisMatrix, BasedLattice.h, LinearMap.BilinForm.toMatrix'_toBilin']
    using hMatrix

private theorem conjugate_preserves_gram {ι κ R : Type*} [CommRing R]
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (P : Matrix κ ι R) (Q : Matrix ι κ R) (hPQ : P * Q = 1)
    (B : Matrix κ κ R) (G X : Matrix ι ι R)
    (hG : P.transpose * B * P = G) (hX : X.transpose * G * X = G) :
    (P * X * Q).transpose * B * (P * X * Q) = B := by
  calc
    _ = Q.transpose * (X.transpose * (P.transpose * B * P) * X) * Q := by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = Q.transpose * (P.transpose * B * P) * Q := by rw [hG, hX]
    _ = (P * Q).transpose * B * (P * Q) := by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = B := by rw [hPQ]; simp

/-- Conjugation by the integral grouped basis identifies all Gram
solutions in the two bases at every quotient level. -/
def groupedGramSolutionsEquivCongruenceSolutions (r : ℕ) :
    J.GroupedGramSolutions r ≃ LocalDensity.CongruenceSolutions π L.gram r := by
  let R := CongruenceRing π r
  let q : A →+* R := Ideal.Quotient.mk (Ideal.span {π ^ r})
  let P := (groupedBasisMatrix J).map q
  let Q := (inverseGroupedBasisMatrix J).map q
  let B := L.gram.map q
  let G := J.groupedGram R
  have hPQ : P * Q = 1 := by
    simpa only [P, Q, groupedBasisMatrix, inverseGroupedBasisMatrix, Matrix.map_mul,
      Matrix.map_one _ (map_zero _) (map_one _)] using
      congrArg (fun X => X.map q) (coordinate_mul_inverse (groupedBasisCoordinates J))
  have hQP : Q * P = 1 := by
    simpa only [P, Q, groupedBasisMatrix, inverseGroupedBasisMatrix, LinearEquiv.symm_symm,
      Matrix.map_mul,
      Matrix.map_one _ (map_zero _) (map_one _)] using
      congrArg (fun X => X.map q) (coordinate_mul_inverse (groupedBasisCoordinates J).symm)
  have hmap : (J.groupedGram A).map q = G := by
    simp only [G, groupedGram, Matrix.diagonal_map (map_zero q), Algebra.algebraMap_self_apply,
      map_mul, map_pow] <;> rfl
  have hG : P.transpose * B * P = G := by
    simpa only [Matrix.map_mul, Matrix.transpose_map, hmap] using
      congrArg (fun X => X.map q) (coordinate_gram J)
  have hB : Q.transpose * G * Q = B := by
    calc
      _ = (P * Q).transpose * B * (P * Q) := by
        rw [← hG]
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = B := by rw [hPQ]; simp
  exact
    { toFun := fun X => ⟨P * X.val * Q,
        conjugate_preserves_gram P Q hPQ B G X.val hG X.property⟩
      invFun := fun Y => ⟨Q * Y.val * P,
        conjugate_preserves_gram Q P hQP G B Y.val hB Y.property⟩
      left_inv := by
        intro X
        apply Subtype.ext
        change Q * (P * X.val * Q) * P = X.val
        calc
          _ = (Q * P) * X.val * (Q * P) := by simp only [Matrix.mul_assoc]
          _ = _ := by rw [hQP, Matrix.one_mul, Matrix.mul_one]
      right_inv := by
        intro Y
        apply Subtype.ext
        change P * (Q * Y.val * P) * Q = Y.val
        calc
          _ = (P * Q) * Y.val * (P * Q) := by simp only [Matrix.mul_assoc]
          _ = _ := by rw [hPQ, Matrix.one_mul, Matrix.mul_one] }

/-- The grouped solutions count the lattice's Gram congruence. -/
theorem congruenceCount_eq_groupedGramSolutions_card (r : ℕ) :
    LocalDensity.congruenceCount π L.gram r = Nat.card (J.GroupedGramSolutions r) :=
  Nat.card_congr (J.groupedGramSolutionsEquivCongruenceSolutions r).symm

/-- Above the attained scales, the Gram count is the divided
stabilizer count times the power given by the minimum-scale sum. -/
theorem congruenceCount_eq_stabilizer_mul_minimumScale
    [IsDiscreteValuationRing A] [Finite (IsLocalRing.ResidueField A)]
    (hπ : Irreducible π) (htwo : IsUnit (2 : A)) {r b : ℕ} (hb : b < r)
    (hscale : ∀ i : J.ScaleIndex, i.val ≤ b) :
    LocalDensity.congruenceCount π L.gram r =
      Nat.card {S : J.BlockCoordinates (CongruenceRing π r) // J.IsGramStabilizer S} *
        LocalDensityMass.Hanke.DVR.q A ^ (∑ p : J.AdmissibleDefectUpperPair,
          J.admissibleDefectLowerScale p) :=
  (J.congruenceCount_eq_groupedGramSolutions_card r).trans
    (J.groupedGramCongruence_card hπ htwo hb hscale)

end LocalDensity.Odd.JordanBasis
