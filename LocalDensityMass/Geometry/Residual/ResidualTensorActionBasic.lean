import LocalDensityMass.Invariants.CanonicalLatticePreservation
import LocalDensityMass.Geometry.Residual.ResidualTensorQuotientBasic
import LocalDensityMass.Foundations.FlatDescent.TerminalQuotientDescent

/-! Source intrinsic and residual actions through the same quotient. -/
noncomputable section
open CategoryTheory AlgebraicGeometry IsLocalRing
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- Intrinsic Z_i tensor action of the same universal point. -/
def intrinsicKernelTensorEquiv (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) (i : ℕ) :
    (L.geometricDilatationStage D m).carrier ⊗[A] L.quadraticKernel D i ≃ₗ[
      (L.geometricDilatationStage D m).carrier]
        (L.geometricDilatationStage D m).carrier ⊗[A] L.quadraticKernel D i := by
  let k := (L.quadraticKernelAmbientEquiv D i).baseChange A
    (L.geometricDilatationStage D m).carrier _ _
  exact k ≪≫ₗ L.kernelTensorEquiv D m hm i ≪≫ₗ k.symm

/-- Source action preserves the entire intrinsic tensor range. -/
theorem normTensorEquiv_kernel_range (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) (i : ℕ) :
    (LinearMap.range ((L.quadraticKernel D i).subtype.baseChange
      (L.geometricDilatationStage D m).carrier)).map
      (L.normTensorEquiv D m hm i).toLinearMap =
        LinearMap.range ((L.quadraticKernel D i).subtype.baseChange
          (L.geometricDilatationStage D m).carrier) := by
  rw [L.terminalIntrinsicKernelRange D m i, L.normTensorEquiv_eq_terminal D m hm i]
  exact L.terminalNormTensorEquiv_kernelImage_map D m hm i (L.universalPoint D m)

/-- V_i quotient automorphism, with no quotient-action model input. -/
def residualTensorEquiv (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) (i : ℕ) :
    (L.geometricDilatationStage D m).carrier ⊗[A] L.Residual D i ≃ₗ[
      (L.geometricDilatationStage D m).carrier]
        (L.geometricDilatationStage D m).carrier ⊗[A] L.Residual D i := by
  let J := LinearMap.range ((L.quadraticKernel D i).subtype.baseChange
    (L.geometricDilatationStage D m).carrier)
  let e := Submodule.Quotient.equiv J J (L.normTensorEquiv D m hm i)
    (L.normTensorEquiv_kernel_range D m hm i)
  exact L.tensorResidualPresentation D i ≪≫ₗ e ≪≫ₗ (L.tensorResidualPresentation D i).symm

/-- Both entire quotient squares retain every tensor coefficient. -/
theorem residualTensorEquiv_projection (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) (i : ℕ)
    (w : (L.geometricDilatationStage D m).carrier ⊗[A] L.normLattice D.uniformizer i) :
    L.residualTensorEquiv D m hm i (L.tensorResidualProjection D i w) =
      L.tensorResidualProjection D i (L.normTensorEquiv D m hm i w) ∧
    (L.residualTensorEquiv D m hm i).symm (L.tensorResidualProjection D i w) =
      L.tensorResidualProjection D i ((L.normTensorEquiv D m hm i).symm w) := by
  let J := LinearMap.range ((L.quadraticKernel D i).subtype.baseChange
    (L.geometricDilatationStage D m).carrier)
  let q := L.tensorResidualPresentation D (S := (L.geometricDilatationStage D m).carrier) i
  let e := Submodule.Quotient.equiv J J (L.normTensorEquiv D m hm i)
    (L.normTensorEquiv_kernel_range D m hm i)
  constructor
  · apply q.injective
    change q (q.symm (e (q (L.tensorResidualProjection D i w)))) = _
    calc
      _ = e (Submodule.Quotient.mk w) :=
        (q.apply_symm_apply _).trans (congrArg e (L.tensorResidualPresentation_projection D i w))
      _ = Submodule.Quotient.mk (L.normTensorEquiv D m hm i w) := rfl
      _ = _ := (L.tensorResidualPresentation_projection D i _).symm
  · apply q.injective
    change q (q.symm (e.symm (q (L.tensorResidualProjection D i w)))) = _
    calc
      _ = e.symm (Submodule.Quotient.mk w) :=
        (q.apply_symm_apply _).trans (congrArg e.symm (L.tensorResidualPresentation_projection D i w))
      _ = Submodule.Quotient.mk ((L.normTensorEquiv D m hm i).symm w) := rfl
      _ = _ := (L.tensorResidualPresentation_projection D i _).symm

/-- Surjectivity of the same whole projection identifies the source action. -/
theorem residualTensorEquiv_eq_terminal (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) (i : ℕ) :
    L.residualTensorEquiv D m hm i = L.universalIntrinsicResidualTensorEquiv D m hm i := by
  apply LinearEquiv.ext
  intro z
  obtain ⟨w, rfl⟩ := L.tensorResidualProjection_surjective D i z
  rw [(L.residualTensorEquiv_projection D m hm i w).1,
    (L.universalIntrinsicResidualTensorEquiv_projection D m hm i w).1,
    L.normTensorEquiv_eq_terminal D m hm i]

/-- The inverse agrees on the whole residual tensor. -/
theorem residualTensorEquiv_symm_eq_terminal (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) (i : ℕ) :
    (L.residualTensorEquiv D m hm i).symm =
      (L.universalIntrinsicResidualTensorEquiv D m hm i).symm := by
  rw [L.residualTensorEquiv_eq_terminal D m hm i]

end LocalDensityMass.BasedLattice
