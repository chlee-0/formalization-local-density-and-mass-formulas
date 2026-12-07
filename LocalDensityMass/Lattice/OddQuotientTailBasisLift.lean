import LocalDensityMass.Foundations.AffineGeometry.Morphisms.OddQuotientOneHeadSplit

/-! Lift the residue complement and radical basis in the integral tail. -/

noncomputable section
namespace LocalDensityMass.PrincipalMinor

open scoped Matrix

variable {A κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [Field κ] [Fintype κ] [CharP κ 2]

private theorem unit_of_nonzero_reduction (D : DyadicBase A κ) {a : A}
    (ha : D.reduction a ≠ 0) : IsUnit a := by
  rw [← IsLocalRing.notMem_maximalIdeal, D.uniformizer_irreducible.maximalIdeal_eq,
    ← D.reduction_kernel]
  exact ha

/-- Lift the columns of a chosen residue basis of the tail and orthogonalize
its last column integrally. The resulting basis has exactly the same residue
columns, including the specified radical generator. -/
theorem oneHead_tail_lift_and_split (D : DyadicBase A κ) {m : ℕ}
    (C : Matrix (Fin m ⊕ Fin 1) (Fin m ⊕ Fin 1) A) (hC : C.IsSymm)
    (hdiag : ∀ i, (2 : A) ∣ C i i)
    (P₀ : Matrix (Fin m ⊕ Fin 1) (Fin m ⊕ Fin 1) κ)
    (hP₀ : P₀.det ≠ 0)
    (hU₀ : (P₀ᵀ * C.map D.reduction * P₀).toBlocks₁₁.det ≠ 0)
    (hb₀ : (P₀ᵀ * C.map D.reduction * P₀).toBlocks₁₂ = 0) :
    ∃ (T : Matrix (Fin m ⊕ Fin 1) (Fin m ⊕ Fin 1) A)
      (U : Matrix (Fin m) (Fin m) A) (c : A),
      T.map D.reduction = P₀ ∧ IsUnit T.det ∧ U.IsSymm ∧ IsUnit U.det ∧
      (2 : A) ∣ c ∧
      Tᵀ * C * T = Matrix.fromBlocks U 0 0 (fun _ _ : Fin 1 => c) ∧
      IsDiscreteValuationRing.addVal A C.det = IsDiscreteValuationRing.addVal A c := by
  classical
  let P : Matrix (Fin m ⊕ Fin 1) (Fin m ⊕ Fin 1) A :=
    fun i j => Classical.choose (D.reduction_surjective (P₀ i j))
  have hPmap : P.map D.reduction = P₀ := by
    ext i j
    exact Classical.choose_spec (D.reduction_surjective (P₀ i j))
  have hPdet : IsUnit P.det := by
    apply unit_of_nonzero_reduction D
    rw [RingHom.map_det]
    change (P.map D.reduction).det ≠ 0
    rw [hPmap]
    exact hP₀
  let H := Pᵀ * C * P
  let U := H.toBlocks₁₁
  let b := H.toBlocks₁₂
  let d := H (Sum.inr 0) (Sum.inr 0)
  have hH : H.IsSymm := by
    change (Pᵀ * C * P)ᵀ = Pᵀ * C * P
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      show Cᵀ = C from hC, Matrix.mul_assoc]
  have hHmap : H.map D.reduction = P₀ᵀ * C.map D.reduction * P₀ := by
    simp only [H, Matrix.map_mul, Matrix.transpose_map, hPmap]
  have hU : U.IsSymm := by
    apply Matrix.IsSymm.ext
    intro i j
    exact hH.apply (Sum.inl i) (Sum.inl j)
  have hUdet : IsUnit U.det := by
    apply unit_of_nonzero_reduction D
    have hu : U.map D.reduction = (H.map D.reduction).toBlocks₁₁ := rfl
    rw [RingHom.map_det]
    change (U.map D.reduction).det ≠ 0
    rw [hu, hHmap]
    exact hU₀
  have hb : b.map D.reduction = 0 := by
    change (H.map D.reduction).toBlocks₁₂ = 0
    rw [hHmap]
    exact hb₀
  have hEven (i : Fin m ⊕ Fin 1) : (2 : A) ∣ H i i := by
    let v : (Fin m ⊕ Fin 1) → A := fun j => P j i
    have hval : H i i = C.toBilin' v v := by
      rw [Matrix.toBilin'_apply', show H = Pᵀ * (C * P) by simp only [H, Matrix.mul_assoc]]
      rfl
    rw [hval]
    apply two_dvd_apply_self_of_even_basis C.toBilin'
      (Matrix.isSymm_toBilin'_iff_isSymm.mpr hC)
      ((Pi.basisFun A (Fin m ⊕ Fin 1)).reindex finSumFinEquiv) _ v
    intro j
    simpa only [Module.Basis.reindex_apply, Pi.basisFun_apply, Matrix.toBilin'_single]
      using hdiag (finSumFinEquiv.symm j)
  have hblocks : Matrix.fromBlocks U b bᵀ (fun _ _ : Fin 1 => d) = H := by
    ext i j
    cases i with
    | inl i => cases j <;> rfl
    | inr i =>
      cases j with
      | inl j => exact hH.apply (Sum.inr i) (Sum.inl j)
      | inr j => rw [Fin.eq_zero i, Fin.eq_zero j]; rfl
  obtain ⟨x, c, _, hx, _, hc, hSdet, hsplit, hval⟩ :=
    oneHead_tail_orthogonal_split D U b d hU hUdet
      (fun i => hEven (Sum.inl i)) (hEven (Sum.inr 0)) hb
  let S := Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) A) (-x) 0
    (1 : Matrix (Fin 1) (Fin 1) A)
  have hSmap : S.map D.reduction = 1 := by
    rw [show S = Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) A) (-x) 0
      (1 : Matrix (Fin 1) (Fin 1) A) from rfl, Matrix.fromBlocks_map]
    simp only [Matrix.map_one D.reduction (map_zero D.reduction) (map_one D.reduction),
      Matrix.map_zero D.reduction (map_zero D.reduction),
      Matrix.map_neg D.reduction (map_neg D.reduction), hx, neg_zero, Matrix.fromBlocks_one]
  refine ⟨P * S, U, c, ?_, ?_, hU, hUdet, hc, ?_, ?_⟩
  · rw [Matrix.map_mul, hPmap, hSmap, Matrix.mul_one]
  · rw [Matrix.det_mul, show S.det = 1 from hSdet, mul_one]
    exact hPdet
  · calc
      (P * S)ᵀ * C * (P * S) = Sᵀ * H * S := by
        simp only [H, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Matrix.fromBlocks U 0 0 (fun _ _ : Fin 1 => c) := by
        rw [← hblocks]
        exact hsplit
  · rw [hblocks] at hval
    rw [← hval]
    unfold H
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
      IsDiscreteValuationRing.addVal_mul, IsDiscreteValuationRing.addVal_mul,
      IsDiscreteValuationRing.addVal_eq_zero_iff.mpr hPdet, zero_add, add_zero]

end LocalDensityMass.PrincipalMinor
