import LocalDensityMass.Geometry.Residual.ResidualReceivingActionBasic
import LocalDensityMass.Foundations.OrthogonalGroups.QuadraticIsometryPointNaturalityBasic
import LocalDensityMass.Geometry.Residual.ResidualQuadraticTargetCoordinates

/-! Complete whole quadratic point, coordinates and representation identity. -/
noncomputable section
open TensorProduct IsLocalRing CategoryTheory AlgebraicGeometry
open scoped TensorProduct
universe u
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) (i : ℕ)
/-- Both full inverse matrices are recovered in the selected
residual basis; full quadratic preservation defines the point subgroup. -/
def residueQuadraticPoint :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI := L.residualModule D i
    letI := L.residualModule_tower D i
    letI := L.componentResidueRingAlgebra D m
    letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
    QuadraticOrthogonal.pointGroup (L.residualQuadraticBasis D i)
      (L.residualQuadratic D i) (L.componentResidueRing D m) := by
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
  exact QuadraticOrthogonal.isometryPoint (L.residualQuadraticBasis D i)
    (L.residualQuadratic D i) (L.residueQuadraticIsometry D m hm i)

/-- True full residual target coordinate map over κ. -/
def residueQuadraticCoordinates :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI := L.residualModule D i
    letI := L.residualModule_tower D i
    letI := L.componentResidueRingAlgebra D m
    letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
    L.residualQuadraticRing D i →ₐ[κ] L.componentResidueRing D m := by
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
  exact (QuadraticOrthogonal.represented (L.residualQuadraticBasis D i)
    (L.residualQuadratic D i)).symm (L.residueQuadraticPoint D m hm i)

/-- Representation recovers the entire quadratic point, including
both inverse matrices. -/
theorem residueQuadraticCoordinates_point :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI := L.residualModule D i
    letI := L.residualModule_tower D i
    letI := L.componentResidueRingAlgebra D m
    letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
    QuadraticOrthogonal.represented (L.residualQuadraticBasis D i)
      (L.residualQuadratic D i) (L.residueQuadraticCoordinates D m hm i) =
        L.residueQuadraticPoint D m hm i := by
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
  exact Equiv.apply_symm_apply _ _


end LocalDensityMass.BasedLattice
