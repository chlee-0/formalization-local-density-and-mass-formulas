import LocalDensityMass.Foundations.OrthogonalGroups.ResidueQuadraticProjectionBasic
import LocalDensityMass.Geometry.Residual.ResidualTensorActionBasic
import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentResidueRingBasic
import LocalDensityMass.Foundations.Representations.TensorActionScalarChangeBasic
import LocalDensityMass.Foundations.FlatDescent.TerminalResidueScalarDiagrams

/-! Same receiving quotient action, entire Q and both whole projection squares. -/
noncomputable section
open Module IsLocalRing
open scoped TensorProduct
universe u
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) (i : ℕ)
attribute [local instance] originalResidualModule originalResidualTower
variable {T : Type u} [CommRing T] [Algebra A T] [Algebra κ T]
  [towerAT : letI : Algebra A κ := D.reduction.toAlgebra; IsScalarTower A κ T]
  [Algebra (L.geometricDilatationStage D m).carrier T]
  [IsScalarTower A (L.geometricDilatationStage D m).carrier T]

/-- Scalar comparison around scalar change of the quotient action. -/
def receivingResidualTensorEquiv :
    letI : Algebra A κ := D.reduction.toAlgebra
    T ⊗[κ] L.Residual D i ≃ₗ[T] T ⊗[κ] L.Residual D i := by
  letI : Algebra A κ := D.reduction.toAlgebra
  let r := L.residueTensorComparison D (T := T) i
  exact r ≪≫ₗ TensorActionScalarChange.action (L.residualTensorEquiv D m hm i) ≪≫ₗ r.symm

/-- Every receiving projection coefficient commutes with the source action. -/
theorem receivingResidualTensorEquiv_projection
    (w : T ⊗[A] L.normLattice D.uniformizer i) :
    letI : Algebra A κ := D.reduction.toAlgebra
    L.receivingResidualTensorEquiv D m hm i (L.residueTensorProjection D i w) =
      L.residueTensorProjection D i (TensorActionScalarChange.action (L.normTensorEquiv D m hm i) w) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  let r := L.residueTensorComparison D (T := T) i
  change r.symm (TensorActionScalarChange.action (L.residualTensorEquiv D m hm i)
    (r (r.symm (L.tensorResidualProjection D i w)))) =
      r.symm (L.tensorResidualProjection D i (TensorActionScalarChange.action (L.normTensorEquiv D m hm i) w))
  rw [r.apply_symm_apply]
  exact congrArg r.symm (TensorActionScalarChange.action_projection (L.quadraticKernel D i).mkQ
    (L.normTensorEquiv D m hm i) (L.residualTensorEquiv D m hm i)
    (fun x => (L.residualTensorEquiv_projection D m hm i x).1) w)

/-- The inverse retains the whole receiving projection square. -/
theorem receivingResidualTensorEquiv_projection_symm
    (w : T ⊗[A] L.normLattice D.uniformizer i) :
    letI : Algebra A κ := D.reduction.toAlgebra
    (L.receivingResidualTensorEquiv D m hm i).symm (L.residueTensorProjection D i w) =
      L.residueTensorProjection D i ((TensorActionScalarChange.action (L.normTensorEquiv D m hm i)).symm w) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  apply (L.receivingResidualTensorEquiv D m hm i).injective
  rw [LinearEquiv.apply_symm_apply, L.receivingResidualTensorEquiv_projection,
    LinearEquiv.apply_symm_apply]

/-- Whole residual Q descends through the same surjection over every receiving ring. -/
theorem receivingResidualTensorEquiv_quadratic (z : T ⊗[κ] L.Residual D i) :
    letI : Algebra A κ := D.reduction.toAlgebra
    ScalarExtension.quadratic (L.residualQuadratic D i) (L.receivingResidualTensorEquiv D m hm i z) =
      ScalarExtension.quadratic (L.residualQuadratic D i) z := by
  letI : Algebra A κ := D.reduction.toAlgebra
  obtain ⟨w, rfl⟩ := L.residueTensorProjection_surjective D i z
  rw [L.receivingResidualTensorEquiv_projection]
  have h (x : T ⊗[A] L.normLattice D.uniformizer i) :=
    congrArg (fun Q : QuadraticForm T _ => Q x) (L.residueTensorProjection_quadratic D (T := T) i)
  rw [show ScalarExtension.quadratic (L.residualQuadratic D i)
      (L.residueTensorProjection D i (TensorActionScalarChange.action (L.normTensorEquiv D m hm i) w)) =
        L.tensorNormalizedQuadratic D.uniformizer i D.uniformizer_irreducible.ne_zero
          (TensorActionScalarChange.action (L.normTensorEquiv D m hm i) w) from h _,
    show ScalarExtension.quadratic (L.residualQuadratic D i) (L.residueTensorProjection D i w) =
      L.tensorNormalizedQuadratic D.uniformizer i D.uniformizer_irreducible.ne_zero w from h w]
  exact TensorActionScalarChange.action_quadratic
    (L.integralQuadratic D.uniformizer i D.uniformizer_irreducible.ne_zero)
    (L.normTensorEquiv D m hm i) (L.normTensorEquiv_quadratic D m hm i) w

/-- Whole receiving action equals the retained action, not merely coordinates. -/
theorem receivingResidualTensorEquiv_eq_terminal :
    letI : Algebra A κ := D.reduction.toAlgebra
    L.receivingResidualTensorEquiv D m hm (T := T) i =
      L.terminalResidueTensorEquiv D i m hm (L.universalPoint D m) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  change (L.residueTensorComparison D (T := T) i ≪≫ₗ
    TensorActionScalarChange.action (L.residualTensorEquiv D m hm i) ≪≫ₗ
      (L.residueTensorComparison D i).symm) =
    (L.terminalResidueScalarComparison D (T := T) i ≪≫ₗ
    TensorActionScalarChange.action (L.universalIntrinsicResidualTensorEquiv D m hm i) ≪≫ₗ
      (L.terminalResidueScalarComparison D i).symm)
  rw [L.residueTensorComparison_eq_terminal, L.residualTensorEquiv_eq_terminal]

/-- The whole inverse receiving action is the same retained inverse. -/
theorem receivingResidualTensorEquiv_symm_eq_terminal :
    letI : Algebra A κ := D.reduction.toAlgebra
    (L.receivingResidualTensorEquiv D m hm (T := T) i).symm =
      (L.terminalResidueTensorEquiv D i m hm (L.universalPoint D m)).symm := by
  letI : Algebra A κ := D.reduction.toAlgebra
  rw [L.receivingResidualTensorEquiv_eq_terminal]

end LocalDensityMass.BasedLattice

noncomputable section
open TensorProduct IsLocalRing CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) (i : ℕ)
/-- The same terminal universal point gives a whole quadratic isometry
on the special fibre, without assuming it smooth over A. -/
def residueQuadraticIsometry :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI := L.residualModule D i
    letI := L.residualModule_tower D i
    letI := L.componentResidueRingAlgebra D m
    letI : SMul κ (L.componentResidueRing D m) := Algebra.toSMul
    letI : Module κ (L.componentResidueRing D m) := Algebra.toModule
    letI : Algebra A (L.componentResidueRing D m) :=
      ((algebraMap κ (L.componentResidueRing D m)).comp D.reduction).toAlgebra
    letI : SMul A (L.componentResidueRing D m) := Algebra.toSMul
    letI : Module A (L.componentResidueRing D m) := Algebra.toModule
    letI : IsScalarTower A κ (L.componentResidueRing D m) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
    letI : SMul (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.toSMul
    letI : Module (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.toModule
    letI : IsScalarTower A (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := L.terminalResidueStageScalarTower D m
    (ScalarExtension.quadratic (T := L.componentResidueRing D m)
      (L.residualQuadratic D i)).IsometryEquiv
        (ScalarExtension.quadratic (T := L.componentResidueRing D m)
          (L.residualQuadratic D i)) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.residualModule D i
  letI := L.residualModule_tower D i
  letI := L.componentResidueRingAlgebra D m
  letI : SMul κ (L.componentResidueRing D m) := Algebra.toSMul
  letI : Module κ (L.componentResidueRing D m) := Algebra.toModule
  letI : Algebra A (L.componentResidueRing D m) :=
    ((algebraMap κ (L.componentResidueRing D m)).comp D.reduction).toAlgebra
  letI : SMul A (L.componentResidueRing D m) := Algebra.toSMul
  letI : Module A (L.componentResidueRing D m) := Algebra.toModule
  letI : IsScalarTower A κ (L.componentResidueRing D m) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
  letI : SMul (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.toSMul
  letI : Module (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.toModule
  letI : IsScalarTower A (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := L.terminalResidueStageScalarTower D m
  exact { toLinearEquiv := L.receivingResidualTensorEquiv D m hm i
          map_app' := L.receivingResidualTensorEquiv_quadratic D m hm i }

/-- The whole old norm projection square keeps every residue coefficient. -/
theorem residueQuadraticIsometry_projection
    :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI := L.residualModule D i
    letI := L.residualModule_tower D i
    letI := L.componentResidueRingAlgebra D m
    letI : SMul κ (L.componentResidueRing D m) := Algebra.toSMul
    letI : Module κ (L.componentResidueRing D m) := Algebra.toModule
    letI : Algebra A (L.componentResidueRing D m) :=
      ((algebraMap κ (L.componentResidueRing D m)).comp D.reduction).toAlgebra
    letI : SMul A (L.componentResidueRing D m) := Algebra.toSMul
    letI : Module A (L.componentResidueRing D m) := Algebra.toModule
    letI : IsScalarTower A κ (L.componentResidueRing D m) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
    letI : SMul (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.toSMul
    letI : Module (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.toModule
    letI : IsScalarTower A (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := L.terminalResidueStageScalarTower D m
    ∀ w : L.componentResidueRing D m ⊗[A] L.normLattice D.uniformizer i,
    L.residueQuadraticIsometry D m hm i (L.residueTensorProjection D i w) =
      L.residueTensorProjection D i
        (TensorActionScalarChange.action (L.normTensorEquiv D m hm i) w) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.residualModule D i
  letI := L.residualModule_tower D i
  letI := L.componentResidueRingAlgebra D m
  letI : SMul κ (L.componentResidueRing D m) := Algebra.toSMul
  letI : Module κ (L.componentResidueRing D m) := Algebra.toModule
  letI : Algebra A (L.componentResidueRing D m) :=
    ((algebraMap κ (L.componentResidueRing D m)).comp D.reduction).toAlgebra
  letI : SMul A (L.componentResidueRing D m) := Algebra.toSMul
  letI : Module A (L.componentResidueRing D m) := Algebra.toModule
  letI : IsScalarTower A κ (L.componentResidueRing D m) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
  letI : SMul (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.toSMul
  letI : Module (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.toModule
  letI : IsScalarTower A (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := L.terminalResidueStageScalarTower D m
  intro w
  exact L.receivingResidualTensorEquiv_projection D m hm i w

/-- The true inverse has the same whole projection square. -/
theorem residueQuadraticIsometry_projection_symm
    :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI := L.residualModule D i
    letI := L.residualModule_tower D i
    letI := L.componentResidueRingAlgebra D m
    letI : SMul κ (L.componentResidueRing D m) := Algebra.toSMul
    letI : Module κ (L.componentResidueRing D m) := Algebra.toModule
    letI : Algebra A (L.componentResidueRing D m) :=
      ((algebraMap κ (L.componentResidueRing D m)).comp D.reduction).toAlgebra
    letI : SMul A (L.componentResidueRing D m) := Algebra.toSMul
    letI : Module A (L.componentResidueRing D m) := Algebra.toModule
    letI : IsScalarTower A κ (L.componentResidueRing D m) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
    letI : SMul (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.toSMul
    letI : Module (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.toModule
    letI : IsScalarTower A (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := L.terminalResidueStageScalarTower D m
    ∀ w : L.componentResidueRing D m ⊗[A] L.normLattice D.uniformizer i,
    (L.residueQuadraticIsometry D m hm i).symm (L.residueTensorProjection D i w) =
      L.residueTensorProjection D i
        ((TensorActionScalarChange.action (L.normTensorEquiv D m hm i)).symm w) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.residualModule D i
  letI := L.residualModule_tower D i
  letI := L.componentResidueRingAlgebra D m
  letI : SMul κ (L.componentResidueRing D m) := Algebra.toSMul
  letI : Module κ (L.componentResidueRing D m) := Algebra.toModule
  letI : Algebra A (L.componentResidueRing D m) :=
    ((algebraMap κ (L.componentResidueRing D m)).comp D.reduction).toAlgebra
  letI : SMul A (L.componentResidueRing D m) := Algebra.toSMul
  letI : Module A (L.componentResidueRing D m) := Algebra.toModule
  letI : IsScalarTower A κ (L.componentResidueRing D m) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
  letI : SMul (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.toSMul
  letI : Module (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.toModule
  letI : IsScalarTower A (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := L.terminalResidueStageScalarTower D m
  intro w
  exact L.receivingResidualTensorEquiv_projection_symm D m hm i w

end LocalDensityMass.BasedLattice
