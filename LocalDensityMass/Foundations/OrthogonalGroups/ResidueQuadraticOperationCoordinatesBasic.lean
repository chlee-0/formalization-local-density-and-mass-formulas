import LocalDensityMass.Geometry.Smoothening.ResidueQuadraticSmoothLiftBasic
import LocalDensityMass.Foundations.OrthogonalGroups.IsometryAlgebraMapOperationsBasic

/-! Smooth identity/product quadratic coordinates through the same lift. -/
noncomputable section
open CategoryTheory AlgebraicGeometry IsLocalRing
open scoped CategoryTheory.MonObj TensorProduct
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ S T : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)
  [CommRing S] [Algebra A S] [Algebra.Smooth A S]

variable [CommRing T] [Algebra κ T]
variable (m : ℕ) (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) (i : ℕ)
variable (ρ : letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
  S →ₐ[A] T)

/-- The old product's entire residue carrier evaluation is the comultiplication followed by both receiving coordinate maps. -/
theorem smoothResidueEvaluation_carrier_mul (p q : NaiveOrthogonal.Point L.gram S) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
    letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI := L.componentResidueRingAlgebra D m
    L.residueEvaluationCarrierHom D m (L.smoothResidueEvaluation D m ρ (p * q)) =
      ρ.comp ((Algebra.TensorProduct.productMap (L.isometryAlgebraMap D m S p)
        (L.isometryAlgebraMap D m S q)).comp
          (AffineEtaleReduction.comultiplication (A := A) (L.geometricDilatationStage D m).carrier)) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI := L.componentResidueRingAlgebra D m
  rw [L.smoothResidueEvaluation_carrier D m ρ, L.isometryAlgebraMap_mul D m]

/-- Full target coordinates of the integral identity are the receiving quadratic identity, over every residue algebra. -/
theorem residueQuadraticCoordinates_smoothLift_one :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
    letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI := L.componentResidueRingAlgebra D m
    letI := L.residualModule D i
    letI := L.residualModule_tower D i
    letI : Algebra S T := ρ.toRingHom.toAlgebra
    letI : IsScalarTower A S T := IsScalarTower.of_algebraMap_eq (fun a => (ρ.commutes a).symm)
    QuadraticOrthogonal.represented (L.residualQuadraticBasis D i) (L.residualQuadratic D i)
      ((L.smoothResidueEvaluation D m ρ (1 : NaiveOrthogonal.Point L.gram S)).comp
        (L.residueQuadraticCoordinates D m hm i)) = 1 := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI := L.componentResidueRingAlgebra D m
  letI := L.residualModule D i
  letI := L.residualModule_tower D i
  letI : Algebra S T := ρ.toRingHom.toAlgebra
  letI : IsScalarTower A S T := IsScalarTower.of_algebraMap_eq (fun a => (ρ.commutes a).symm)
  rw [L.residueQuadraticCoordinates_smoothLift D m hm i ρ]
  exact (L.smoothResidueQuadraticPointHom D i ρ).map_one

/-- Both entire target matrix arrays respect the old smooth-source
product; receiving algebras need not be smooth, reduced or flat. -/
theorem residueQuadraticCoordinates_smoothLift_mul (p q : NaiveOrthogonal.Point L.gram S) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
    letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI := L.componentResidueRingAlgebra D m
    letI := L.residualModule D i
    letI := L.residualModule_tower D i
    letI : Algebra S T := ρ.toRingHom.toAlgebra
    letI : IsScalarTower A S T := IsScalarTower.of_algebraMap_eq (fun a => (ρ.commutes a).symm)
    QuadraticOrthogonal.represented (L.residualQuadraticBasis D i) (L.residualQuadratic D i)
      ((L.smoothResidueEvaluation D m ρ (p * q)).comp
        (L.residueQuadraticCoordinates D m hm i)) =
      QuadraticOrthogonal.represented (L.residualQuadraticBasis D i) (L.residualQuadratic D i)
        ((L.smoothResidueEvaluation D m ρ p).comp (L.residueQuadraticCoordinates D m hm i)) *
      QuadraticOrthogonal.represented (L.residualQuadraticBasis D i) (L.residualQuadratic D i)
        ((L.smoothResidueEvaluation D m ρ q).comp (L.residueQuadraticCoordinates D m hm i)) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI := L.componentResidueRingAlgebra D m
  letI := L.residualModule D i
  letI := L.residualModule_tower D i
  letI : Algebra S T := ρ.toRingHom.toAlgebra
  letI : IsScalarTower A S T := IsScalarTower.of_algebraMap_eq (fun a => (ρ.commutes a).symm)
  rw [L.residueQuadraticCoordinates_smoothLift D m hm i ρ,
    L.residueQuadraticCoordinates_smoothLift D m hm i ρ,
    L.residueQuadraticCoordinates_smoothLift D m hm i ρ]
  exact (L.smoothResidueQuadraticPointHom D i ρ).map_mul p q
end LocalDensityMass.BasedLattice
