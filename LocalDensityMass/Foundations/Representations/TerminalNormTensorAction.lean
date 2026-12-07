import LocalDensityMass.Foundations.LatticeTheory.NormImageTransport

/-! The terminal source acts on its whole norm tensor module.
Both image laws and flatness are derived from the same source. No canonical-action
formulation, receiving preservation certificate or replacement group is imported. -/
noncomputable section
open Module IsLocalRing
open scoped TensorProduct Matrix
universe u
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ)
variable [IsAdicComplete (maximalIdeal A) A]

/-- Both matrices restrict to an automorphism of the exact image. -/
def terminalNormImageEquiv (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) (i : ℕ)
    (p : NaiveOrthogonal.Point L.gram (L.geometricDilatationStage D m).carrier) :
    LinearMap.range (L.scalarSubmoduleMap
        (O := (L.geometricDilatationStage D m).carrier) (L.normLattice D.uniformizer i)) ≃ₗ[
      (L.geometricDilatationStage D m).carrier]
    LinearMap.range (L.scalarSubmoduleMap
        (O := (L.geometricDilatationStage D m).carrier) (L.normLattice D.uniformizer i)) where
  toFun v := ⟨p.matrix *ᵥ v.val, L.terminalPoint_preserves_norm_image D m hm i p v.val v.property⟩
  invFun v := ⟨p.inverse *ᵥ v.val,
    L.terminalPoint_preserves_norm_image D m hm i p⁻¹ v.val v.property⟩
  map_add' x y := by
    apply Subtype.ext
    change p.matrix *ᵥ (x.val + y.val) = p.matrix *ᵥ x.val + p.matrix *ᵥ y.val
    exact Matrix.mulVec_add _ _ _
  map_smul' a x := by
    apply Subtype.ext
    change p.matrix *ᵥ (a • x.val) = a • (p.matrix *ᵥ x.val)
    exact Matrix.mulVec_smul _ _ _
  left_inv x := by
    apply Subtype.ext
    change p.inverse *ᵥ (p.matrix *ᵥ x.val) = x.val
    rw [Matrix.mulVec_mulVec, p.inverse_mul, Matrix.one_mulVec]
  right_inv x := by
    apply Subtype.ext
    change p.matrix *ᵥ (p.inverse *ᵥ x.val) = x.val
    rw [Matrix.mulVec_mulVec, p.mul_inverse, Matrix.one_mulVec]

/-- Flatness identifies the exact image with the whole norm tensor. -/
def terminalNormTensorEquiv (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) (i : ℕ)
    (p : NaiveOrthogonal.Point L.gram (L.geometricDilatationStage D m).carrier) :
    (L.geometricDilatationStage D m).carrier ⊗[A] L.normLattice D.uniformizer i ≃ₗ[
      (L.geometricDilatationStage D m).carrier]
    (L.geometricDilatationStage D m).carrier ⊗[A] L.normLattice D.uniformizer i := by
  letI := L.geometricDilatationStage_moduleFlat D m
  let e := LinearEquiv.ofInjective
    (L.scalarSubmoduleMap (O := (L.geometricDilatationStage D m).carrier)
      (L.normLattice D.uniformizer i))
    (L.scalarSubmoduleMap_injective (L.normLattice D.uniformizer i))
  exact e ≪≫ₗ L.terminalNormImageEquiv D m hm i p ≪≫ₗ e.symm

/-- Every tensor retains both matrix coordinates, including the inverse. -/
theorem terminalNormTensorEquiv_coordinates (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) (i : ℕ)
    (p : NaiveOrthogonal.Point L.gram (L.geometricDilatationStage D m).carrier)
    (w : (L.geometricDilatationStage D m).carrier ⊗[A] L.normLattice D.uniformizer i) :
    L.scalarSubmoduleMap _ (L.terminalNormTensorEquiv D m hm i p w) =
        p.matrix *ᵥ L.scalarSubmoduleMap _ w ∧
      L.scalarSubmoduleMap _ ((L.terminalNormTensorEquiv D m hm i p).symm w) =
        p.inverse *ᵥ L.scalarSubmoduleMap _ w := by
  letI := L.geometricDilatationStage_moduleFlat D m
  let e := LinearEquiv.ofInjective
    (L.scalarSubmoduleMap (O := (L.geometricDilatationStage D m).carrier)
      (L.normLattice D.uniformizer i))
    (L.scalarSubmoduleMap_injective (L.normLattice D.uniformizer i))
  constructor
  · change (e (e.symm (L.terminalNormImageEquiv D m hm i p (e w)))).val = _
    rw [e.apply_symm_apply]
    rfl
  · change (e (e.symm ((L.terminalNormImageEquiv D m hm i p).symm (e w)))).val = _
    rw [e.apply_symm_apply]
    rfl

/-- The entire tensor inclusion intertwines the ambient isometry. -/
theorem terminalNormTensorEquiv_inclusion (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) (i : ℕ)
    (p : NaiveOrthogonal.Point L.gram (L.geometricDilatationStage D m).carrier)
    (w : (L.geometricDilatationStage D m).carrier ⊗[A] L.normLattice D.uniformizer i) :
    L.tensorNormInclusion D.uniformizer i (L.terminalNormTensorEquiv D m hm i p w) =
      NaiveOrthogonal.linearEquiv L.gram
        (L.tensorBasis (T := (L.geometricDilatationStage D m).carrier)) p
        (L.tensorNormInclusion D.uniformizer i w) := by
  have hb (x : (L.geometricDilatationStage D m).carrier ⊗[A] (Fin n → A)) :
      L.scalarCoordinates x =
        (L.tensorBasis (T := (L.geometricDilatationStage D m).carrier)).equivFun x := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul s v =>
      ext k
      simp [scalarCoordinates_tmul, tensorBasis, Basis.equivFun_apply,
        Basis.baseChange_repr_tmul, Pi.basisFun_repr, Algebra.smul_def, mul_comm]
  apply L.scalarCoordinates.injective
  have hc (x : (L.geometricDilatationStage D m).carrier ⊗[A] (Fin n → A)) :
      L.scalarCoordinates (NaiveOrthogonal.linearEquiv L.gram
          (L.tensorBasis (T := (L.geometricDilatationStage D m).carrier)) p x) =
        p.matrix *ᵥ L.scalarCoordinates x := by
    rw [hb, hb]
    change (L.tensorBasis (T := (L.geometricDilatationStage D m).carrier)).equivFun
      ((L.tensorBasis (T := (L.geometricDilatationStage D m).carrier)).equivFun.symm
        (p.matrix *ᵥ
          (L.tensorBasis (T := (L.geometricDilatationStage D m).carrier)).equivFun x)) = _
    exact (L.tensorBasis (T := (L.geometricDilatationStage D m).carrier)).equivFun.apply_symm_apply _
  rw [hc]
  exact (L.terminalNormTensorEquiv_coordinates D m hm i p w).1

/-- The same full normalized quadratic form is preserved. Only an integral
regular scalar cancels using flatness, with no residue cancellation. -/
theorem terminalNormTensorEquiv_quadratic (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) (i : ℕ)
    (p : NaiveOrthogonal.Point L.gram (L.geometricDilatationStage D m).carrier)
    (w : (L.geometricDilatationStage D m).carrier ⊗[A] L.normLattice D.uniformizer i) :
    L.tensorNormalizedQuadratic D.uniformizer i D.uniformizer_irreducible.ne_zero
        (L.terminalNormTensorEquiv D m hm i p w) =
      L.tensorNormalizedQuadratic D.uniformizer i D.uniformizer_irreducible.ne_zero w := by
  letI := L.geometricDilatationStage_moduleFlat D m
  have he := NaiveOrthogonal.linearEquiv_preserves L.gram
    (L.tensorBasis (T := (L.geometricDilatationStage D m).carrier))
    (L.tensorPairing (T := (L.geometricDilatationStage D m).carrier)) L.tensorPairing_matrix p
    (L.tensorNormInclusion D.uniformizer i w) (L.tensorNormInclusion D.uniformizer i w)
  rw [← L.terminalNormTensorEquiv_inclusion D m hm i p w,
    L.tensorNormInclusion_self, L.tensorNormInclusion_self] at he
  have hd : (2 * D.uniformizer ^ i : A) ≠ 0 :=
    mul_ne_zero two_ne_zero (pow_ne_zero i D.uniformizer_irreducible.ne_zero)
  have hr : IsSMulRegular (L.geometricDilatationStage D m).carrier (2 * D.uniformizer ^ i) :=
    Module.Flat.isSMulRegular_of_isRegular (IsRegular.of_ne_zero hd)
  apply hr
  simpa only [Algebra.smul_def, map_mul, map_ofNat, mul_assoc] using he

/-- Whole quadratic isometry of the norm tensor over same stage. -/
def terminalNormTensorIsometry (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) (i : ℕ)
    (p : NaiveOrthogonal.Point L.gram (L.geometricDilatationStage D m).carrier) :
    (L.tensorNormalizedQuadratic (T := (L.geometricDilatationStage D m).carrier)
      D.uniformizer i D.uniformizer_irreducible.ne_zero).IsometryEquiv
    (L.tensorNormalizedQuadratic (T := (L.geometricDilatationStage D m).carrier)
      D.uniformizer i D.uniformizer_irreducible.ne_zero) where
  toLinearEquiv := L.terminalNormTensorEquiv D m hm i p
  map_app' := L.terminalNormTensorEquiv_quadratic D m hm i p

/-- The same universal point gives its norm tensor isometry. -/
def universalNormTensorIsometry (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) (i : ℕ) :
    (L.tensorNormalizedQuadratic (T := (L.geometricDilatationStage D m).carrier)
      D.uniformizer i D.uniformizer_irreducible.ne_zero).IsometryEquiv
    (L.tensorNormalizedQuadratic (T := (L.geometricDilatationStage D m).carrier)
      D.uniformizer i D.uniformizer_irreducible.ne_zero) :=
  L.terminalNormTensorIsometry D m hm i (L.universalPoint D m)

end LocalDensityMass.BasedLattice
