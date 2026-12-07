import LocalDensityMass.LocalDensity.Odd.GramStabilizerPresentation
import Mathlib.RingTheory.Flat.Basic

/-! Integral Gram stabilizer points when the image of the uniformizer acts injectively. -/

noncomputable section

open LocalDensityMass
open scoped Matrix

namespace LocalDensity.Odd.JordanBasis

variable {A F : Type*} [CommRing A] [IsDomain A] [Field F]
  [Algebra A F] [IsFractionRing A F] {n : ℕ}
  {L : BasedLattice A F n} {π : A} (J : JordanBasis L π)
  {R : Type*} [CommRing R] [Algebra A R]

private theorem weightedEnd_injective (hπ : IsLeftRegular (algebraMap A R π)) :
    Function.Injective (J.weightedEnd (R := R)) := by
  intro X Y h
  funext i j a b
  exact (hπ.pow (j.val - i.val)) (congrFun (congrFun h ⟨i, a⟩) ⟨j, b⟩)

private theorem weightedGram_injective (hπ : IsLeftRegular (algebraMap A R π)) :
    Function.Injective (J.weightedGram (R := R)) := by
  intro X Y h
  funext i j a b
  exact (hπ.pow (max i.val j.val)) (congrFun (congrFun h ⟨i, a⟩) ⟨j, b⟩)

private theorem weightedGram_divided_eq_groupedGram :
    J.weightedGram (J.originalDividedGram : J.BlockCoordinates R) = J.groupedGram R := by
  rw [originalDividedGram, J.weightedGram_dividedGram, J.weightedEnd_blockIdentity,
    Matrix.transpose_one, one_mul, mul_one]

private def groupedIsometryOfPoint (X : {X : J.BlockCoordinates R // J.IsGramStabilizer X}) :
    {M : Matrix J.GroupedIndex J.GroupedIndex R //
      IsUnit M ∧ Mᵀ * J.groupedGram R * M = J.groupedGram R} := by
  refine ⟨J.weightedEnd X.val, ?_, ?_⟩
  · obtain ⟨Y, hXY, hYX⟩ := (J.weightedUnitDet_isUnit_iff X.val).mp X.property.1
    refine ⟨⟨J.weightedEnd X.val, J.weightedEnd Y, ?_, ?_⟩, rfl⟩
    · rw [← J.weightedEnd_weightedMul, hXY, J.weightedEnd_blockIdentity]
    · rw [← J.weightedEnd_weightedMul, hYX, J.weightedEnd_blockIdentity]
  · rw [← J.weightedGram_dividedGram, X.property.2, J.weightedGram_divided_eq_groupedGram]

/-- Recover the upper blocks from the opposite entries of the adjoint matrix.
On and below the diagonal the endomorphism weight is one. -/
private def integralEntries (U V : Matrix J.GroupedIndex J.GroupedIndex R) :
    J.BlockCoordinates R :=
  fun i j a b => if i.val < j.val then
    algebraMap A R (↑(J.unit a.val)⁻¹ : A) * V ⟨j, b⟩ ⟨i, a⟩ *
      algebraMap A R (J.unit b.val : A)
    else U ⟨i, a⟩ ⟨j, b⟩

private theorem weightedEnd_integralEntries (hπ : IsLeftRegular (algebraMap A R π))
    {U V : Matrix J.GroupedIndex J.GroupedIndex R}
    (h : J.groupedGram R * U = Vᵀ * J.groupedGram R) :
    J.weightedEnd (J.integralEntries U V) = U := by
  ext ⟨i, a⟩ ⟨j, b⟩
  by_cases hij : i.val < j.val
  · have hEntry := congrFun (congrFun h (⟨i, a⟩ : J.GroupedIndex)) ⟨j, b⟩
    simp only [groupedGram, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.transpose_apply]
      at hEntry
    let t := algebraMap A R π
    let u := algebraMap A R (J.unit a.val : A)
    let v := algebraMap A R (J.unit b.val : A)
    let x := U ⟨i, a⟩ ⟨j, b⟩
    let y := V ⟨j, b⟩ ⟨i, a⟩
    have hp : t ^ j.val = t ^ i.val * t ^ (j.val - i.val) := by
      rw [← pow_add, Nat.add_sub_of_le hij.le]
    have hCancel : u * x = t ^ (j.val - i.val) * y * v := by
      apply hπ.pow i.val
      calc
        t ^ i.val * (u * x) = (t ^ i.val * u) * x := (mul_assoc _ _ _).symm
        _ = y * (t ^ j.val * v) := hEntry
        _ = t ^ i.val * (t ^ (j.val - i.val) * y * v) := by rw [hp]; ring
    simp only [weightedEnd, integralEntries, ite_eq_left hij]
    calc
      _ = algebraMap A R (↑(J.unit a.val)⁻¹ : A) * (t ^ (j.val - i.val) * y * v) := by ring
      _ = x := by
        rw [← hCancel, ← mul_assoc]
        change ((algebraMap A R (↑(J.unit a.val)⁻¹ : A) *
          algebraMap A R (J.unit a.val : A)) * x) = x
        rw [← map_mul, Units.inv_mul, map_one, one_mul]
  · simp [weightedEnd, integralEntries, hij, Nat.sub_eq_zero_of_le (Nat.le_of_not_gt hij)]

private def liftGroupedIsometry (hπ : IsLeftRegular (algebraMap A R π))
    (M : {M : Matrix J.GroupedIndex J.GroupedIndex R //
      IsUnit M ∧ Mᵀ * J.groupedGram R * M = J.groupedGram R}) :
    {X : {X : J.BlockCoordinates R // J.IsGramStabilizer X} // J.weightedEnd X.val = M.val} := by
  let U := M.val
  let hU := M.property.1
  let V : Matrix J.GroupedIndex J.GroupedIndex R := ↑hU.unit⁻¹
  have hUV : U * V = 1 := hU.mul_val_inv
  have hVU : V * U = 1 := hU.val_inv_mul
  let G := J.groupedGram R
  have hForm : Uᵀ * G * U = G := M.property.2
  have hAdj : G * U = Vᵀ * G := by
    calc
      G * U = (Vᵀ * Uᵀ) * G * U := by
        rw [← Matrix.transpose_mul, hUV, Matrix.transpose_one, one_mul]
      _ = Vᵀ * G := by
        rw [Matrix.mul_assoc Vᵀ Uᵀ G, Matrix.mul_assoc Vᵀ (Uᵀ * G) U, hForm]
  have hAdjInv : G * V = Uᵀ * G := by
    calc
      G * V = (Uᵀ * G * U) * V := congrArg (· * V) hForm.symm
      _ = Uᵀ * G := by rw [Matrix.mul_assoc, hUV, mul_one]
  let X := J.integralEntries U V
  let Y := J.integralEntries V U
  have hX : J.weightedEnd X = U := J.weightedEnd_integralEntries hπ hAdj
  have hY : J.weightedEnd Y = V := J.weightedEnd_integralEntries hπ hAdjInv
  refine ⟨⟨X, ⟨(J.weightedUnitDet_isUnit_iff X).mpr ⟨Y, ?_, ?_⟩, ?_⟩⟩, hX⟩
  · apply J.weightedEnd_injective hπ
    rw [J.weightedEnd_weightedMul, hX, hY, hUV, J.weightedEnd_blockIdentity]
  · apply J.weightedEnd_injective hπ
    rw [J.weightedEnd_weightedMul, hY, hX, hVU, J.weightedEnd_blockIdentity]
  · apply J.weightedGram_injective hπ
    rw [J.weightedGram_dividedGram, hX, J.weightedGram_divided_eq_groupedGram]
    exact hForm

/-- Over an algebra where the image of π acts injectively, the represented points
are the ordinary isometries in the grouped Jordan basis. -/
def gramStabilizerIntegralEquiv (hπ : IsLeftRegular (algebraMap A R π)) :
    (J.GramStabilizerAlgebra →ₐ[A] R) ≃
      {M : Matrix J.GroupedIndex J.GroupedIndex R //
        IsUnit M ∧ Mᵀ * J.groupedGram R * M = J.groupedGram R} :=
  J.gramStabilizerEquiv.trans
    { toFun := J.groupedIsometryOfPoint
      invFun := fun M => (J.liftGroupedIsometry hπ M).val
      left_inv := fun X =>
        Subtype.ext (J.weightedEnd_injective hπ
          (J.liftGroupedIsometry hπ (J.groupedIsometryOfPoint X)).property)
      right_inv := fun M => Subtype.ext (J.liftGroupedIsometry hπ M).property }

theorem gramStabilizerIntegralEquiv_matrix (hπ : IsLeftRegular (algebraMap A R π))
    (f : J.GramStabilizerAlgebra →ₐ[A] R) :
    (J.gramStabilizerIntegralEquiv hπ f).val = J.weightedEnd (J.gramStabilizerEquiv f).val :=
  rfl

theorem gramStabilizerIntegralEquiv_naturality {T : Type*} [CommRing T] [Algebra A T]
    (hπ : IsLeftRegular (algebraMap A R π)) (hπT : IsLeftRegular (algebraMap A T π))
    (g : R →ₐ[A] T) (f : J.GramStabilizerAlgebra →ₐ[A] R) :
    (J.gramStabilizerIntegralEquiv hπT (g.comp f)).val =
      (J.gramStabilizerIntegralEquiv hπ f).val.map g := by
  rw [J.gramStabilizerIntegralEquiv_matrix, J.gramStabilizerIntegralEquiv_matrix,
    J.gramStabilizerEquiv_naturality]
  ext a b
  simp only [mapGramStabilizer, weightedEnd, mapBlocks, Matrix.map_apply, map_mul, map_pow,
    g.commutes]

/-- Nonzero uniformizers act injectively after flat base change, including étale base change. -/
def gramStabilizerFlatEquiv [Module.Flat A R] (hπ : π ≠ 0) :
    (J.GramStabilizerAlgebra →ₐ[A] R) ≃
      {M : Matrix J.GroupedIndex J.GroupedIndex R //
        IsUnit M ∧ Mᵀ * J.groupedGram R * M = J.groupedGram R} :=
  J.gramStabilizerIntegralEquiv
    (IsSMulRegular.of_flat (S := R) (IsRegular.of_ne_zero hπ).isSMulRegular)

end LocalDensity.Odd.JordanBasis

namespace LocalDensity.Odd.JordanBasis

variable {A F : Type*} [CommRing A] [IsDomain A] [Field F]
  [Algebra A F] [IsFractionRing A F] {n : ℕ}
  {L : BasedLattice A F n} {π : A} (J : JordanBasis L π)
  {R T : Type*} [CommRing R] [Algebra A R] [CommRing T] [Algebra A T]

/-- For two integral stabilizer points, the ordinary matrix after
specialization determines the specialized divided point. Strictly upper
scale blocks are read from the inverse matrix. -/
theorem gramStabilizerIntegralEquiv_map_eq_iff
    (hπ : IsLeftRegular (algebraMap A R π)) (q : R →ₐ[A] T)
    (f g : J.GramStabilizerAlgebra →ₐ[A] R) :
    (J.gramStabilizerIntegralEquiv hπ f).val.map q =
      (J.gramStabilizerIntegralEquiv hπ g).val.map q ↔ q.comp f = q.comp g := by
  let M (p : J.GramStabilizerAlgebra →ₐ[A] R) := J.gramStabilizerIntegralEquiv hπ p
  let U (p : J.GramStabilizerAlgebra →ₐ[A] R) := (M p).val
  let V (p : J.GramStabilizerAlgebra →ₐ[A] R) :
      Matrix J.GroupedIndex J.GroupedIndex R := ↑((M p).property.1.unit⁻¹)
  change (U f).map q = (U g).map q ↔ _
  rw [← J.gramStabilizerEquiv.injective.eq_iff, J.gramStabilizerEquiv_naturality,
    J.gramStabilizerEquiv_naturality]
  constructor
  · intro hU
    have rightInverse (p : J.GramStabilizerAlgebra →ₐ[A] R) :
        (U p).map q * (V p).map q = 1 := by
      rw [← Matrix.map_mul, (M p).property.1.mul_val_inv,
        Matrix.map_one _ (map_zero _) (map_one _)]
    have leftInverse (p : J.GramStabilizerAlgebra →ₐ[A] R) :
        (V p).map q * (U p).map q = 1 := by
      rw [← Matrix.map_mul, (M p).property.1.val_inv_mul,
        Matrix.map_one _ (map_zero _) (map_one _)]
    have hV : (V f).map q = (V g).map q := by
      calc
        (V f).map q = (V f).map q * ((U g).map q * (V g).map q) := by
          rw [rightInverse, mul_one]
        _ = ((V f).map q * (U f).map q) * (V g).map q := by rw [hU, mul_assoc]
        _ = (V g).map q := by rw [leftInverse, one_mul]
    have readout (p : J.GramStabilizerAlgebra →ₐ[A] R) :
        (J.gramStabilizerEquiv p).val = J.integralEntries (U p) (V p) := by
      apply J.weightedEnd_injective hπ
      exact (J.liftGroupedIsometry hπ (M p)).property.symm
    apply Subtype.ext
    change J.mapBlocks q (J.gramStabilizerEquiv f).val =
      J.mapBlocks q (J.gramStabilizerEquiv g).val
    rw [readout, readout]
    funext i j a b
    have hU' := congrFun (congrFun hU ⟨i, a⟩) ⟨j, b⟩
    have hV' := congrFun (congrFun hV ⟨j, b⟩) ⟨i, a⟩
    by_cases hij : i.val < j.val
    · simp only [mapBlocks, Matrix.map_apply, integralEntries, ite_eq_left hij, map_mul]
      exact congrArg (fun z => q (algebraMap A R (↑(J.unit a.val)⁻¹ : A)) * z *
        q (algebraMap A R (J.unit b.val : A))) hV'
    · simpa only [mapBlocks, Matrix.map_apply, integralEntries, ite_eq_right hij] using hU'
  · intro h
    ext a b
    have h' := congrArg (fun pt : {X : J.BlockCoordinates T // J.IsGramStabilizer X} =>
      pt.val a.1 b.1 a.2 b.2) h
    change q ((J.weightedEnd (J.gramStabilizerEquiv f).val) a b) =
      q ((J.weightedEnd (J.gramStabilizerEquiv g).val) a b)
    simp only [weightedEnd, map_mul]
    exact congrArg (fun z => q (algebraMap A R π ^ (b.1.val - a.1.val)) * z) h'

end LocalDensity.Odd.JordanBasis
