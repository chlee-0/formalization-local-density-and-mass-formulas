import LocalDensityMass.Foundations.Representations.TensorActionScalarNaturalityBasic
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.TerminalQuotientGroup

/-! Scalar change of the same terminal norm/quotient operators through
A -> R_m -> T. This retains the A-tensor quotient. The separate kappa-tensor comparison and its failed provider are not imported or asserted. -/
noncomputable section
open Module IsLocalRing
open scoped TensorProduct
universe u
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ)
variable [IsAdicComplete (maximalIdeal A) A] (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) (i : ℕ)
variable {T : Type u} [CommRing T] [Algebra A T]
  [Algebra (L.geometricDilatationStage D m).carrier T]
  [IsScalarTower A (L.geometricDilatationStage D m).carrier T]

/-- Scalar change of the same terminal norm automorphism. -/
def terminalScalarNormTensorEquiv
    (p : NaiveOrthogonal.Point L.gram (L.geometricDilatationStage D m).carrier) :
    T ⊗[A] L.normLattice D.uniformizer i ≃ₗ[T] T ⊗[A] L.normLattice D.uniformizer i :=
  TensorActionScalarChange.action (L.terminalNormTensorEquiv D m hm i p)

/-- Scalar change of the same terminal A-tensor quotient action. -/
def terminalScalarResidualTensorEquiv
    (p : NaiveOrthogonal.Point L.gram (L.geometricDilatationStage D m).carrier) :
    T ⊗[A] L.Residual D i ≃ₗ[T] T ⊗[A] L.Residual D i :=
  TensorActionScalarChange.action (L.terminalIntrinsicResidualTensorEquiv D m hm i p)

/-- Both entire quotient projection squares after arbitrary scalar
change, retaining inverse operators and every tensor vector. -/
theorem terminalScalarResidualTensorEquiv_projection
    (p : NaiveOrthogonal.Point L.gram (L.geometricDilatationStage D m).carrier)
    (w : T ⊗[A] L.normLattice D.uniformizer i) :
    L.terminalScalarResidualTensorEquiv D m hm i p (L.tensorResidualProjection D i w) =
        L.tensorResidualProjection D i (L.terminalScalarNormTensorEquiv D m hm i p w) ∧
      (L.terminalScalarResidualTensorEquiv D m hm i p).symm (L.tensorResidualProjection D i w) =
        L.tensorResidualProjection D i ((L.terminalScalarNormTensorEquiv D m hm i p).symm w) := by
  have h (v : T ⊗[A] L.normLattice D.uniformizer i) :
      L.terminalScalarResidualTensorEquiv D m hm i p (L.tensorResidualProjection D i v) =
        L.tensorResidualProjection D i (L.terminalScalarNormTensorEquiv D m hm i p v) :=
    TensorActionScalarChange.action_projection (L.quadraticKernel D i).mkQ
      (L.terminalNormTensorEquiv D m hm i p) (L.terminalIntrinsicResidualTensorEquiv D m hm i p)
      (fun x => (L.terminalIntrinsicResidualTensorEquiv_projection D m hm i p x).1) v
  refine ⟨h w, ?_⟩
  apply (L.terminalScalarResidualTensorEquiv D m hm i p).injective
  rw [LinearEquiv.apply_symm_apply, h, LinearEquiv.apply_symm_apply]

/-- The whole normalized norm quadratic polynomial survives arbitrary
scalar change. No inverse two or receiving flatness/reducedness is used. -/
theorem terminalScalarNormTensorEquiv_quadratic
    (p : NaiveOrthogonal.Point L.gram (L.geometricDilatationStage D m).carrier)
    (w : T ⊗[A] L.normLattice D.uniformizer i) :
    L.tensorNormalizedQuadratic D.uniformizer i D.uniformizer_irreducible.ne_zero
        (L.terminalScalarNormTensorEquiv D m hm i p w) =
      L.tensorNormalizedQuadratic D.uniformizer i D.uniformizer_irreducible.ne_zero w := by
  exact TensorActionScalarChange.action_quadratic
    (L.integralQuadratic D.uniformizer i D.uniformizer_irreducible.ne_zero)
    (L.terminalNormTensorEquiv D m hm i p) (L.terminalNormTensorEquiv_quadratic D m hm i p) w

/-- Point-group hom on the same A-tensor quotient over T. -/
def terminalScalarResidualTensorHom :
    NaiveOrthogonal.Point L.gram (L.geometricDilatationStage D m).carrier →*
      (T ⊗[A] L.Residual D i ≃ₗ[T] T ⊗[A] L.Residual D i) :=
  (TensorActionScalarChange.actionHom (T := T)).comp (L.terminalIntrinsicResidualTensorHom D m hm i)

/-- The inverse point gives the scalar-changed quotient inverse. -/
theorem terminalScalarResidualTensorEquiv_inv
    (p : NaiveOrthogonal.Point L.gram (L.geometricDilatationStage D m).carrier) :
    L.terminalScalarResidualTensorEquiv D m hm i (T := T) p⁻¹ =
      (L.terminalScalarResidualTensorEquiv D m hm i p).symm := by
  exact map_inv (L.terminalScalarResidualTensorHom D m hm i) p
end LocalDensityMass.BasedLattice
