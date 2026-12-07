import LocalDensityMass.Foundations.FlatDescent.TerminalQuotientDescent

/-! The same point group acts on the same terminal norm and quotient
tensors. Identity/product/inverse laws follow from coordinates/projection. -/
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

/-- The terminal norm operator of the identity point is identity. -/
theorem terminalNormTensorEquiv_one (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) (i : ℕ) :
    L.terminalNormTensorEquiv D m hm i 1 = 1 := by
  letI := L.geometricDilatationStage_moduleFlat D m
  apply LinearEquiv.ext
  intro w
  apply L.scalarSubmoduleMap_injective (L.normLattice D.uniformizer i)
  rw [(L.terminalNormTensorEquiv_coordinates D m hm i 1 w).1,
    NaiveOrthogonal.Point.one_matrix, Matrix.one_mulVec]
  rfl

/-- Multiplication is the same whole matrix multiplication on every
norm tensor, with coordinate injectivity. -/
theorem terminalNormTensorEquiv_mul (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) (i : ℕ)
    (p q : NaiveOrthogonal.Point L.gram (L.geometricDilatationStage D m).carrier) :
    L.terminalNormTensorEquiv D m hm i (p*q) =
      L.terminalNormTensorEquiv D m hm i p * L.terminalNormTensorEquiv D m hm i q := by
  letI := L.geometricDilatationStage_moduleFlat D m
  apply LinearEquiv.ext
  intro w
  apply L.scalarSubmoduleMap_injective (L.normLattice D.uniformizer i)
  change L.scalarSubmoduleMap _ (L.terminalNormTensorEquiv D m hm i (p*q) w) =
    L.scalarSubmoduleMap _ (L.terminalNormTensorEquiv D m hm i p
      (L.terminalNormTensorEquiv D m hm i q w))
  rw [(L.terminalNormTensorEquiv_coordinates D m hm i (p*q) w).1,
    (L.terminalNormTensorEquiv_coordinates D m hm i p _).1,
    (L.terminalNormTensorEquiv_coordinates D m hm i q w).1,
    NaiveOrthogonal.Point.mul_matrix, Matrix.mulVec_mulVec]

/-- Terminal point-group hom into norm tensor automorphisms. -/
def terminalNormTensorHom (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) (i : ℕ) :
    NaiveOrthogonal.Point L.gram (L.geometricDilatationStage D m).carrier →*
      ((L.geometricDilatationStage D m).carrier ⊗[A] L.normLattice D.uniformizer i ≃ₗ[
        (L.geometricDilatationStage D m).carrier]
        (L.geometricDilatationStage D m).carrier ⊗[A] L.normLattice D.uniformizer i) where
  toFun := L.terminalNormTensorEquiv D m hm i
  map_one' := L.terminalNormTensorEquiv_one D m hm i
  map_mul' := L.terminalNormTensorEquiv_mul D m hm i

/-- The inverse point gives the inverse norm operator. -/
theorem terminalNormTensorEquiv_inv (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) (i : ℕ)
    (p : NaiveOrthogonal.Point L.gram (L.geometricDilatationStage D m).carrier) :
    L.terminalNormTensorEquiv D m hm i p⁻¹ = (L.terminalNormTensorEquiv D m hm i p).symm := by
  exact map_inv (L.terminalNormTensorHom D m hm i) p

/-- Identity on the entire residual tensor is forced by the same
surjective quotient projection, not a group-law premise. -/
theorem terminalIntrinsicResidualTensorEquiv_one (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) (i : ℕ) :
    L.terminalIntrinsicResidualTensorEquiv D m hm i 1 = 1 := by
  apply LinearEquiv.ext
  intro z
  obtain ⟨w, rfl⟩ := L.terminalResidualProjection_surjective D m i z
  rw [(L.terminalIntrinsicResidualTensorEquiv_projection D m hm i 1 w).1,
    L.terminalNormTensorEquiv_one]
  rfl

/-- Every quotient tensor retains multiplication of the same terminal
point operators through the whole projection square. -/
theorem terminalIntrinsicResidualTensorEquiv_mul (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) (i : ℕ)
    (p q : NaiveOrthogonal.Point L.gram (L.geometricDilatationStage D m).carrier) :
    L.terminalIntrinsicResidualTensorEquiv D m hm i (p*q) =
      L.terminalIntrinsicResidualTensorEquiv D m hm i p *
        L.terminalIntrinsicResidualTensorEquiv D m hm i q := by
  apply LinearEquiv.ext
  intro z
  obtain ⟨w, rfl⟩ := L.terminalResidualProjection_surjective D m i z
  change L.terminalIntrinsicResidualTensorEquiv D m hm i (p*q) (L.tensorResidualProjection D i w) =
    L.terminalIntrinsicResidualTensorEquiv D m hm i p
      (L.terminalIntrinsicResidualTensorEquiv D m hm i q (L.tensorResidualProjection D i w))
  rw [(L.terminalIntrinsicResidualTensorEquiv_projection D m hm i (p*q) w).1,
    (L.terminalIntrinsicResidualTensorEquiv_projection D m hm i q w).1,
    (L.terminalIntrinsicResidualTensorEquiv_projection D m hm i p _).1,
    L.terminalNormTensorEquiv_mul]
  rfl

/-- Same terminal point-group hom on the quotient tensor. -/
def terminalIntrinsicResidualTensorHom (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) (i : ℕ) :
    NaiveOrthogonal.Point L.gram (L.geometricDilatationStage D m).carrier →*
      ((L.geometricDilatationStage D m).carrier ⊗[A] L.Residual D i ≃ₗ[
        (L.geometricDilatationStage D m).carrier]
        (L.geometricDilatationStage D m).carrier ⊗[A] L.Residual D i) where
  toFun := L.terminalIntrinsicResidualTensorEquiv D m hm i
  map_one' := L.terminalIntrinsicResidualTensorEquiv_one D m hm i
  map_mul' := L.terminalIntrinsicResidualTensorEquiv_mul D m hm i

/-- The inverse point gives the inverse quotient operator. -/
theorem terminalIntrinsicResidualTensorEquiv_inv (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) (i : ℕ)
    (p : NaiveOrthogonal.Point L.gram (L.geometricDilatationStage D m).carrier) :
    L.terminalIntrinsicResidualTensorEquiv D m hm i p⁻¹ =
      (L.terminalIntrinsicResidualTensorEquiv D m hm i p).symm := by
  exact map_inv (L.terminalIntrinsicResidualTensorHom D m hm i) p
end LocalDensityMass.BasedLattice
