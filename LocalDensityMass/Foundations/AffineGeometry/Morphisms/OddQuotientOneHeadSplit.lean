import LocalDensityMass.Invariants.PrincipalMinorEvenUnitSquare
import LocalDensityMass.Lattice.LocalLattice
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! The integral projection of the lifted radical generator in Proposition 7.3. -/

noncomputable section
namespace LocalDensityMass.PrincipalMinor

open scoped Matrix

variable {A κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [Field κ] [Fintype κ] [CharP κ 2]

/-- In a lifted complement basis of the trailing Gram, the projection to
the orthogonal line preserves the radical generator modulo the uniformizer.
Its integral Gram entry is even and has the same valuation as the
determinant of the trailing Gram, also when that determinant vanishes. -/
theorem oneHead_tail_orthogonal_split (D : DyadicBase A κ) {m : ℕ}
    (U : Matrix (Fin m) (Fin m) A) (b : Matrix (Fin m) (Fin 1) A) (d : A)
    (hU : U.IsSymm) (hdet : IsUnit U.det)
    (hdiag : ∀ a, (2 : A) ∣ U a a) (hd : (2 : A) ∣ d)
    (hb : b.map D.reduction = 0) :
    ∃ (x : Matrix (Fin m) (Fin 1) A) (c : A),
      U * x = b ∧ x.map D.reduction = 0 ∧
      c = d - (bᵀ * x) 0 0 ∧ (2 : A) ∣ c ∧
      let C := Matrix.fromBlocks U b bᵀ (fun _ _ : Fin 1 => d)
      let P := Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) A) (-x) 0
        (1 : Matrix (Fin 1) (Fin 1) A)
      P.det = 1 ∧ Pᵀ * C * P = Matrix.fromBlocks U 0 0 (fun _ _ : Fin 1 => c) ∧
      IsDiscreteValuationRing.addVal A C.det = IsDiscreteValuationRing.addVal A c := by
  letI := U.invertibleOfIsUnitDet hdet
  let x := (⅟U) * b
  have hright : U * x = b := by
    dsimp only [x]
    rw [← Matrix.mul_assoc, mul_invOf_self, Matrix.one_mul]
  have hleft : xᵀ * U = bᵀ := by
    have h := congrArg Matrix.transpose hright
    rw [Matrix.transpose_mul, show Uᵀ = U from hU] at h
    exact h
  have hx : x.map D.reduction = 0 := by
    change ((⅟U) * b).map D.reduction = 0
    rw [Matrix.map_mul, hb, Matrix.mul_zero]
  let d₁ : Matrix (Fin 1) (Fin 1) A := fun _ _ => d
  let c := d - (bᵀ * x) 0 0
  let c₁ : Matrix (Fin 1) (Fin 1) A := fun _ _ => c
  have hschur : d₁ - bᵀ * x = c₁ := by
    ext a z
    rw [Fin.eq_zero a, Fin.eq_zero z]
    rfl
  let v : Fin m → A := fun a => x a 0
  have hsq : (bᵀ * x) 0 0 = U.toBilin' v v := by
    rw [← hleft, Matrix.mul_assoc, Matrix.toBilin'_apply']
    rfl
  have heven : (2 : A) ∣ (bᵀ * x) 0 0 := by
    rw [hsq]
    apply two_dvd_apply_self_of_even_basis U.toBilin'
      (Matrix.isSymm_toBilin'_iff_isSymm.mpr hU) (Pi.basisFun A (Fin m)) _ v
    intro a
    simpa only [Pi.basisFun_apply, Matrix.toBilin'_single] using hdiag a
  let C := Matrix.fromBlocks U b bᵀ d₁
  let P := Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) A) (-x) 0
    (1 : Matrix (Fin 1) (Fin 1) A)
  have hP : P.det = 1 := by
    dsimp only [P]
    rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one, mul_one]
  have hCP : C * P = Matrix.fromBlocks U 0 bᵀ c₁ := by
    have hsub : -(bᵀ * x) + d₁ = c₁ := by rw [add_comm, ← sub_eq_add_neg, hschur]
    dsimp only [C, P]
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_one, Matrix.mul_zero, Matrix.mul_neg, add_zero,
      hright, neg_add_cancel, hsub]
  have hsplit : Pᵀ * C * P = Matrix.fromBlocks U 0 0 c₁ := by
    rw [Matrix.mul_assoc, hCP]
    dsimp only [P]
    rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
    simp only [Matrix.transpose_one, Matrix.transpose_zero, Matrix.transpose_neg,
      Matrix.one_mul, Matrix.zero_mul, Matrix.mul_zero, Matrix.neg_mul, add_zero,
      zero_add, hleft, neg_add_cancel]
  have hdetC : C.det = U.det * c := by
    unfold C
    rw [Matrix.det_fromBlocks₁₁, Matrix.mul_assoc]
    change U.det * (d₁ - bᵀ * x).det = _
    rw [hschur, Matrix.det_fin_one]
  refine ⟨x, c, hright, hx, rfl, dvd_sub hd heven, hP, hsplit, ?_⟩
  change IsDiscreteValuationRing.addVal A C.det = _
  rw [hdetC, IsDiscreteValuationRing.addVal_mul,
    IsDiscreteValuationRing.addVal_eq_zero_iff.mpr hdet, zero_add]

end LocalDensityMass.PrincipalMinor
