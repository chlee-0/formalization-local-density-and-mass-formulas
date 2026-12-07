import LocalDensityMass.Foundations.OrthogonalGroups.ResidueQuadraticCoordinatesBasic
import LocalDensityMass.Foundations.OrthogonalGroups.TerminalQuadraticPoint

/-! Represented coordinate test through the exact scalar hom and whole action. -/
noncomputable section
open TensorProduct Module IsLocalRing
open scoped TensorProduct
universe u
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) (i : ℕ)
variable {T : Type u} [CommRing T] [Algebra κ T]
variable (f : letI := L.componentResidueRingAlgebra D m
  L.componentResidueRing D m →ₐ[κ] T)

/-- Both scalar projections recover the source-carrier evaluation. -/
def residueEvaluationCarrierHom :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
    letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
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
    (L.geometricDilatationStage D m).carrier →ₐ[A] T := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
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
  let ι : (L.geometricDilatationStage D m).carrier →ₐ[A] L.componentResidueRing D m :=
    { toRingHom := algebraMap (L.geometricDilatationStage D m).carrier
        (L.componentResidueRing D m)
      commutes' := L.terminalResidueStageScalar_triangle D m }
  exact (f.restrictScalars A).comp ι

/-- Every residue test constructs its whole quadratic action. -/
def residueQuadraticTestIsometry :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
    letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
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
    letI := L.residualModule D i
    letI := L.residualModule_tower D i
    letI : Algebra (L.geometricDilatationStage D m).carrier T :=
      (L.residueEvaluationCarrierHom D m f).toRingHom.toAlgebra
    letI : IsScalarTower A (L.geometricDilatationStage D m).carrier T :=
      IsScalarTower.of_algebraMap_eq (fun a => (L.residueEvaluationCarrierHom D m f).commutes a |>.symm)
    (ScalarExtension.quadratic (T := T) (L.residualQuadratic D i)).IsometryEquiv
      (ScalarExtension.quadratic (T := T) (L.residualQuadratic D i)) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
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
  letI := L.residualModule D i
  letI := L.residualModule_tower D i
  letI : Algebra (L.geometricDilatationStage D m).carrier T :=
    (L.residueEvaluationCarrierHom D m f).toRingHom.toAlgebra
  letI : IsScalarTower A (L.geometricDilatationStage D m).carrier T :=
    IsScalarTower.of_algebraMap_eq (fun a => (L.residueEvaluationCarrierHom D m f).commutes a |>.symm)
  exact { toLinearEquiv := L.receivingResidualTensorEquiv D m hm i
          map_app' := L.receivingResidualTensorEquiv_quadratic D m hm i }

/-- Every test point retains the whole action and both inverse matrices. -/
def residueQuadraticTestPoint :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
    letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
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
    letI := L.residualModule D i
    letI := L.residualModule_tower D i
    letI : Algebra (L.geometricDilatationStage D m).carrier T :=
      (L.residueEvaluationCarrierHom D m f).toRingHom.toAlgebra
    letI : IsScalarTower A (L.geometricDilatationStage D m).carrier T :=
      IsScalarTower.of_algebraMap_eq (fun a => (L.residueEvaluationCarrierHom D m f).commutes a |>.symm)
    QuadraticOrthogonal.pointGroup (L.residualQuadraticBasis D i) (L.residualQuadratic D i) T := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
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
  letI := L.residualModule D i
  letI := L.residualModule_tower D i
  letI : Algebra (L.geometricDilatationStage D m).carrier T :=
    (L.residueEvaluationCarrierHom D m f).toRingHom.toAlgebra
  letI : IsScalarTower A (L.geometricDilatationStage D m).carrier T :=
    IsScalarTower.of_algebraMap_eq (fun a => (L.residueEvaluationCarrierHom D m f).commutes a |>.symm)
  exact QuadraticOrthogonal.isometryPoint (L.residualQuadraticBasis D i)
    (L.residualQuadratic D i) (L.residueQuadraticTestIsometry D m hm i f)

/-- Entire quadratic target coordinates recover the direct receiving quotient action on every test algebra. -/
theorem residueQuadraticCoordinates_test :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
    letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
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
    letI := L.residualModule D i
    letI := L.residualModule_tower D i
    letI : Algebra (L.geometricDilatationStage D m).carrier T :=
      (L.residueEvaluationCarrierHom D m f).toRingHom.toAlgebra
    letI : IsScalarTower A (L.geometricDilatationStage D m).carrier T :=
      IsScalarTower.of_algebraMap_eq (fun a => (L.residueEvaluationCarrierHom D m f).commutes a |>.symm)
    QuadraticOrthogonal.represented (L.residualQuadraticBasis D i) (L.residualQuadratic D i)
      (f.comp (L.residueQuadraticCoordinates D m hm i)) =
        L.residueQuadraticTestPoint D m hm i f := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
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
  letI := L.residualModule D i
  letI := L.residualModule_tower D i
  letI : Algebra (L.geometricDilatationStage D m).carrier T :=
    (L.residueEvaluationCarrierHom D m f).toRingHom.toAlgebra
  letI : IsScalarTower A (L.geometricDilatationStage D m).carrier T :=
    IsScalarTower.of_algebraMap_eq (fun a => (L.residueEvaluationCarrierHom D m f).commutes a |>.symm)
  calc
    _ = QuadraticOrthogonal.pointMap (L.residualQuadraticBasis D i) (L.residualQuadratic D i) f
        (QuadraticOrthogonal.represented (L.residualQuadraticBasis D i) (L.residualQuadratic D i)
          (L.residueQuadraticCoordinates D m hm i)) :=
      QuadraticOrthogonal.represented_natural (L.residualQuadraticBasis D i)
        (L.residualQuadratic D i) f (L.residueQuadraticCoordinates D m hm i)
    _ = QuadraticOrthogonal.pointMap (L.residualQuadraticBasis D i) (L.residualQuadratic D i) f
        (L.residueQuadraticPoint D m hm i) :=
      congrArg (QuadraticOrthogonal.pointMap (L.residualQuadraticBasis D i) (L.residualQuadratic D i) f)
        (L.residueQuadraticCoordinates_point D m hm i)
    _ = _ := by
      change QuadraticOrthogonal.pointMap _ _ f
        (QuadraticOrthogonal.isometryPoint _ _ (L.residueQuadraticIsometry D m hm i)) =
          QuadraticOrthogonal.isometryPoint _ _ (L.residueQuadraticTestIsometry D m hm i f)
      apply QuadraticOrthogonal.isometryPoint_natural
      intro z
      change ScalarExtension.map f (L.receivingResidualTensorEquiv D m hm i z) =
        L.receivingResidualTensorEquiv D m hm i (ScalarExtension.map f z)
      calc
        _ = ScalarExtension.map f (L.terminalResidueTensorEquiv D i m hm (L.universalPoint D m) z) :=
          congrArg (fun e => ScalarExtension.map f (e z))
            (L.receivingResidualTensorEquiv_eq_terminal D m hm i)
        _ = L.terminalResidueTensorEquiv D i m hm (L.universalPoint D m) (ScalarExtension.map f z) :=
          L.terminalResidueTensorEquiv_natural D i m hm f (fun _ => rfl) (L.universalPoint D m) z
        _ = _ := (congrArg (fun e => e (ScalarExtension.map f z))
          (L.receivingResidualTensorEquiv_eq_terminal D m hm i)).symm

/-- Whole point equality retains both forward and inverse arrays. -/
theorem residueQuadraticTestPoint_eq_terminal :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
    letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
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
    letI := L.residualModule D i
    letI := L.residualModule_tower D i
    letI : Algebra (L.geometricDilatationStage D m).carrier T :=
      (L.residueEvaluationCarrierHom D m f).toRingHom.toAlgebra
    letI : IsScalarTower A (L.geometricDilatationStage D m).carrier T :=
      IsScalarTower.of_algebraMap_eq (fun a => (L.residueEvaluationCarrierHom D m f).commutes a |>.symm)
    L.residueQuadraticTestPoint D m hm i f =
      L.terminalResidualQuadraticPointHom D i m hm (T := T)
        (L.universalPoint D m) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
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
  letI := L.residualModule D i
  letI := L.residualModule_tower D i
  letI : Algebra (L.geometricDilatationStage D m).carrier T :=
    (L.residueEvaluationCarrierHom D m f).toRingHom.toAlgebra
  letI : IsScalarTower A (L.geometricDilatationStage D m).carrier T :=
    IsScalarTower.of_algebraMap_eq (fun a => (L.residueEvaluationCarrierHom D m f).commutes a |>.symm)
  apply (QuadraticOrthogonal.pointsOrthogonalEquiv (L.residualQuadraticBasis D i)
    (L.residualQuadratic D i) T).injective
  apply Subtype.ext
  change NaiveOrthogonal.linearEquiv 0 ((L.residualQuadraticBasis D i).baseChange T)
    (L.residueQuadraticTestPoint D m hm i f).val =
      NaiveOrthogonal.linearEquiv 0 ((L.residualQuadraticBasis D i).baseChange T)
        (L.terminalResidualQuadraticPointHom D i m hm (T := T) (L.universalPoint D m)).val
  have hs : NaiveOrthogonal.linearEquiv 0 ((L.residualQuadraticBasis D i).baseChange T)
      (L.residueQuadraticTestPoint D m hm i f).val =
        (L.residueQuadraticTestIsometry D m hm i f).toLinearEquiv :=
    QuadraticOrthogonal.isometryPoint_linear (L.residualQuadraticBasis D i)
      (L.residualQuadratic D i) (L.residueQuadraticTestIsometry D m hm i f)
  rw [hs, L.terminalResidualQuadraticPointHom_linear]
  exact L.receivingResidualTensorEquiv_eq_terminal D m hm i

/-- Every source value is evaluated by the includeRight map. -/
theorem residueEvaluationCarrierHom_apply :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
    letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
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
    ∀ r : (L.geometricDilatationStage D m).carrier,
      L.residueEvaluationCarrierHom D m f r = f ((1 : κ) ⊗ₜ[A] r) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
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
  intro r
  rfl

end LocalDensityMass.BasedLattice
