import LocalDensityMass.Foundations.OrthogonalGroups.ResidueQuadraticDomainMapBasic
import LocalDensityMass.Foundations.OrthogonalGroups.ResidueQuadraticPointHomBasic
import LocalDensityMass.Foundations.OrthogonalGroups.ResidueQuadraticTestsBasic
import LocalDensityMass.Geometry.Smoothening.SmoothResidueEvaluationBasic

/-! Smooth-source quadratic hom and lift comparison, using same source/receiving actions. -/
noncomputable section
open TensorProduct Module IsLocalRing
open scoped TensorProduct
universe u

namespace LocalDensityMass.BasedLattice
variable {A F κ S T : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  [CommRing S] [Algebra A S] [Algebra.Smooth A S]
  [CommRing T] [Algebra κ T]
variable (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) (i : ℕ)
variable (ρ : letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
  S →ₐ[A] T) (p : NaiveOrthogonal.Point L.gram S)

/-- Both projections recover the entire old source-carrier map. -/
theorem smoothResidueEvaluation_carrier :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
    letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI := L.componentResidueRingAlgebra D m
    L.residueEvaluationCarrierHom D m (L.smoothResidueEvaluation D m ρ p) =
      ρ.comp (L.isometryAlgebraMap D m S p) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI := L.componentResidueRingAlgebra D m
  apply AlgHom.ext
  intro r
  exact (L.residueEvaluationCarrierHom_apply D m
    (L.smoothResidueEvaluation D m ρ p) r).trans
      (L.smoothResidueEvaluation_includeRight D m ρ p r)

/-- The old integral lift and the universal special-fibre test have the same entire linear action. -/
theorem residueQuadraticTestIsometry_smoothLift :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
    letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI := L.componentResidueRingAlgebra D m
    letI := L.residualModule D i
    letI := L.residualModule_tower D i
    letI : Algebra S T := ρ.toRingHom.toAlgebra
    letI : IsScalarTower A S T := IsScalarTower.of_algebraMap_eq (fun a => (ρ.commutes a).symm)
    (L.residueQuadraticTestIsometry D m hm i
      (L.smoothResidueEvaluation D m ρ p)).toLinearEquiv =
        L.changedResidualTensorEquiv D (T := T) i p := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI := L.componentResidueRingAlgebra D m
  letI := L.residualModule D i
  letI := L.residualModule_tower D i
  letI : Algebra S T := ρ.toRingHom.toAlgebra
  letI : IsScalarTower A S T := IsScalarTower.of_algebraMap_eq (fun a => (ρ.commutes a).symm)
  let f := L.smoothResidueEvaluation D m ρ p
  letI : Algebra (L.geometricDilatationStage D m).carrier T :=
    (L.residueEvaluationCarrierHom D m f).toRingHom.toAlgebra
  letI : IsScalarTower A (L.geometricDilatationStage D m).carrier T :=
    IsScalarTower.of_algebraMap_eq (fun a => (L.residueEvaluationCarrierHom D m f).commutes a |>.symm)
  letI := L.geometricDilatationStage_smooth_of_initial_le D m hm
  have hφ : (IsScalarTower.toAlgHom A S T).comp (L.isometryAlgebraMap D m S p) =
      IsScalarTower.toAlgHom A (L.geometricDilatationStage D m).carrier T := by
    change ρ.comp (L.isometryAlgebraMap D m S p) =
      L.residueEvaluationCarrierHom D m f
    exact (L.smoothResidueEvaluation_carrier D m ρ p).symm
  change L.receivingResidualTensorEquiv D m hm i = _
  rw [L.receivingResidualTensorEquiv_eq_changed D m hm i,
    L.changedResidualTensorEquiv_sourceMap D i (L.isometryAlgebraMap D m S p) hφ,
    L.universalPoint_lift D m p]

/-- Every old smooth integral point gives its genuine receiving quadratic point-group hom. -/
def smoothResidueQuadraticPointHom :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
    letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI := L.componentResidueRingAlgebra D m
    letI := L.residualModule D i
    letI := L.residualModule_tower D i
    letI : Algebra S T := ρ.toRingHom.toAlgebra
    letI : IsScalarTower A S T := IsScalarTower.of_algebraMap_eq (fun a => (ρ.commutes a).symm)
    NaiveOrthogonal.Point L.gram S →*
      QuadraticOrthogonal.pointGroup (L.residualQuadraticBasis D i) (L.residualQuadratic D i) T := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI := L.componentResidueRingAlgebra D m
  letI := L.residualModule D i
  letI := L.residualModule_tower D i
  letI : Algebra S T := ρ.toRingHom.toAlgebra
  letI : IsScalarTower A S T := IsScalarTower.of_algebraMap_eq (fun a => (ρ.commutes a).symm)
  exact L.changedResidualQuadraticPointHom D i

/-- Both full target coordinate arrays of every old smooth integral lift equal
its directly reduced quotient action, on every receiving residue algebra. -/
theorem residueQuadraticCoordinates_smoothLift :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
    letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI := L.componentResidueRingAlgebra D m
    letI := L.residualModule D i
    letI := L.residualModule_tower D i
    letI : Algebra S T := ρ.toRingHom.toAlgebra
    letI : IsScalarTower A S T := IsScalarTower.of_algebraMap_eq (fun a => (ρ.commutes a).symm)
    QuadraticOrthogonal.represented (L.residualQuadraticBasis D i) (L.residualQuadratic D i)
      ((L.smoothResidueEvaluation D m ρ p).comp
        (L.residueQuadraticCoordinates D m hm i)) =
          L.smoothResidueQuadraticPointHom D i ρ p := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI := L.componentResidueRingAlgebra D m
  letI := L.residualModule D i
  letI := L.residualModule_tower D i
  letI : Algebra S T := ρ.toRingHom.toAlgebra
  letI : IsScalarTower A S T := IsScalarTower.of_algebraMap_eq (fun a => (ρ.commutes a).symm)
  rw [L.residueQuadraticCoordinates_test]
  apply (QuadraticOrthogonal.pointsOrthogonalEquiv (L.residualQuadraticBasis D i)
    (L.residualQuadratic D i) T).injective
  apply Subtype.ext
  change NaiveOrthogonal.linearEquiv 0 ((L.residualQuadraticBasis D i).baseChange T)
    (QuadraticOrthogonal.isometryPoint _ _
      (L.residueQuadraticTestIsometry D m hm i (L.smoothResidueEvaluation D m ρ p))).val = _
  rw [QuadraticOrthogonal.isometryPoint_linear, L.residueQuadraticTestIsometry_smoothLift]
  exact congrArg Subtype.val ((QuadraticOrthogonal.pointsOrthogonalEquiv
    (L.residualQuadraticBasis D i) (L.residualQuadratic D i) T).apply_symm_apply
      (L.changedResidualOrthogonalHom D i p)).symm

end LocalDensityMass.BasedLattice
