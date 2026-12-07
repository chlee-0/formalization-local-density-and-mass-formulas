import LocalDensityMass.Foundations.OrthogonalGroups.ResidueQuadraticProjectionBasic
import LocalDensityMass.Foundations.OrthogonalGroups.QuadraticIsometryPointBasic
import LocalDensityMass.Foundations.Representations.TensorActionScalarChangeBasic
import LocalDensityMass.Geometry.Residual.SmoothResidualTensorAction

/-! Generic smooth-source receiving actions, with their whole quadratic laws. -/
noncomputable section
open Module IsLocalRing
open scoped TensorProduct
universe u
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ) (i : ℕ)
attribute [local instance] originalResidualModule originalResidualTower
variable {T : Type u} [CommRing T] [Algebra A T] [Algebra κ T] [towerAT : letI : Algebra A κ := D.reduction.toAlgebra; IsScalarTower A κ T]

variable {S : Type u} [CommRing S] [Algebra A S] [Algebra S T] [IsScalarTower A S T]
  [IsAdicComplete (maximalIdeal A) A] [Algebra.Smooth A S]

/-- Norm action at ANY receiving residue algebra, without its flatness. -/
def changedNormTensorEquiv (p : NaiveOrthogonal.Point L.gram S) :
    letI : Algebra A κ := D.reduction.toAlgebra
    T ⊗[A] L.normLattice D.uniformizer i ≃ₗ[T] T ⊗[A] L.normLattice D.uniformizer i := by
  letI : Algebra A κ := D.reduction.toAlgebra
  exact TensorActionScalarChange.action (L.smoothPointNormTensorEquiv D i p)

/-- Residue-linear quotient action through the same scalar comparison. -/
def changedResidualTensorEquiv (p : NaiveOrthogonal.Point L.gram S) :
    letI : Algebra A κ := D.reduction.toAlgebra
    T ⊗[κ] L.Residual D i ≃ₗ[T] T ⊗[κ] L.Residual D i := by
  letI : Algebra A κ := D.reduction.toAlgebra
  exact let r := L.residueTensorComparison D i
  r ≪≫ₗ TensorActionScalarChange.action (L.smoothPointResidualTensorEquiv D i p) ≪≫ₗ r.symm

/-- Whole projection square after scalar change to the residue ring. -/
theorem changedResidualTensorEquiv_projection (p : NaiveOrthogonal.Point L.gram S)
    (w : T ⊗[A] L.normLattice D.uniformizer i) :
    letI : Algebra A κ := D.reduction.toAlgebra
    L.changedResidualTensorEquiv D i p (L.residueTensorProjection D i w) =
      L.residueTensorProjection D i (L.changedNormTensorEquiv D i p w) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  let r := L.residueTensorComparison D (T := T) i
  apply r.injective
  change r (r.symm _) = _
  rw [r.apply_symm_apply]
  change TensorActionScalarChange.action (L.smoothPointResidualTensorEquiv D i p)
    (r (r.symm (L.tensorResidualProjection D i w))) =
      r (r.symm (L.tensorResidualProjection D i (L.changedNormTensorEquiv D i p w)))
  rw [r.apply_symm_apply, r.apply_symm_apply]
  exact TensorActionScalarChange.action_projection (L.quadraticKernel D i).mkQ
    (L.smoothPointNormTensorEquiv D i p) (L.smoothPointResidualTensorEquiv D i p)
    (fun x => (L.smoothPointResidualTensorEquiv_projection D i p x).1) w

/-- The inverse action retains the whole old projection square. -/
theorem changedResidualTensorEquiv_projection_symm (p : NaiveOrthogonal.Point L.gram S)
    (w : T ⊗[A] L.normLattice D.uniformizer i) :
    letI : Algebra A κ := D.reduction.toAlgebra
    (L.changedResidualTensorEquiv D i p).symm (L.residueTensorProjection D i w) =
      L.residueTensorProjection D i ((L.changedNormTensorEquiv D i p).symm w) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  apply (L.changedResidualTensorEquiv D i p).injective
  rw [LinearEquiv.apply_symm_apply, L.changedResidualTensorEquiv_projection,
    LinearEquiv.apply_symm_apply]

/-- Entire residue quadratic preservation over every receiving
algebra, including nonflat/nonreduced/zero tests. -/
theorem changedResidualTensorEquiv_quadratic (p : NaiveOrthogonal.Point L.gram S)
    (z : T ⊗[κ] L.Residual D i) :
    letI : Algebra A κ := D.reduction.toAlgebra
    ScalarExtension.quadratic (L.residualQuadratic D i) (L.changedResidualTensorEquiv D i p z) =
      ScalarExtension.quadratic (L.residualQuadratic D i) z := by
  letI : Algebra A κ := D.reduction.toAlgebra
  obtain ⟨w, rfl⟩ := L.residueTensorProjection_surjective D i z
  rw [L.changedResidualTensorEquiv_projection]
  have h (x : T ⊗[A] L.normLattice D.uniformizer i) :=
    congrArg (fun Q : QuadraticForm T _ => Q x) (L.residueTensorProjection_quadratic D (T := T) i)
  rw [show ScalarExtension.quadratic (L.residualQuadratic D i)
      (L.residueTensorProjection D i (L.changedNormTensorEquiv D i p w)) =
        L.tensorNormalizedQuadratic D.uniformizer i D.uniformizer_irreducible.ne_zero
          (L.changedNormTensorEquiv D i p w) from h _,
    show ScalarExtension.quadratic (L.residualQuadratic D i) (L.residueTensorProjection D i w) =
      L.tensorNormalizedQuadratic D.uniformizer i D.uniformizer_irreducible.ne_zero w from h w]
  exact TensorActionScalarChange.action_quadratic
    (L.integralQuadratic D.uniformizer i D.uniformizer_irreducible.ne_zero)
    (L.smoothPointNormTensorEquiv D i p) (L.smoothPointNormTensorEquiv_quadratic D i p) w

/-- Receiving residue quadratic isometry. -/
def changedResidualTensorIsometry (p : NaiveOrthogonal.Point L.gram S) :
    letI : Algebra A κ := D.reduction.toAlgebra
    (ScalarExtension.quadratic (T := T) (L.residualQuadratic D i)).IsometryEquiv
      (ScalarExtension.quadratic (T := T) (L.residualQuadratic D i)) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  exact {
  toLinearEquiv := L.changedResidualTensorEquiv D i p
  map_app' := L.changedResidualTensorEquiv_quadratic D i p }

end LocalDensityMass.BasedLattice
