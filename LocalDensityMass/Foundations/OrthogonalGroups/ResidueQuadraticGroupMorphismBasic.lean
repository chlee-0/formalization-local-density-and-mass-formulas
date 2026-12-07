import LocalDensityMass.Foundations.OrthogonalGroups.ResidueQuadraticPointHom
import LocalDensityMass.Foundations.OrthogonalGroups.ResidueQuadraticMapBasic
import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentGroupOperationsBasic
import LocalDensityMass.Geometry.Residual.ResidualQuadraticGroupBasic
import LocalDensityMass.Foundations.OrthogonalGroups.QuadraticOrthogonalAffinePoints

/-! Whole c_i counit/Delta diagrams and categorical group morphism. -/
noncomputable section
open CategoryTheory AlgebraicGeometry IsLocalRing
open scoped TensorProduct CategoryTheory.MonObj
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)
  (m : ℕ) (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) (i : ℕ)
/-- Entire same full source counit diagram, proved from the residue
identity and faithful full coordinate representation. -/
theorem residueQuadraticCoordinates_counit :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI := L.residualModule D i
    letI := L.residualModule_tower D i
    letI := L.componentResidueRingAlgebra D m
    letI : SMul κ (L.componentResidueRing D m) := Algebra.toSMul
    letI : Module κ (L.componentResidueRing D m) := Algebra.toModule
    letI : IsScalarTower κ κ (L.componentResidueRing D m) := ⟨fun a b c => mul_smul a b c⟩
    letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
    letI : GrpObj (Over.mk (L.componentResidueProjection D m)) := L.componentResidueGroupObject D m
    letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) := L.componentResidueGroupObject D m
    letI : GrpObj (Over.mk (L.residualQuadraticProjection D i)) := L.residualQuadraticGroup D i
    letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.residualQuadraticRing D i)) := L.residualQuadraticGroup D i
    (L.residueGroupCounit D m).comp (L.residueQuadraticCoordinates D m hm i) =
      AffineEtaleReduction.counit (A := κ) (L.residualQuadraticRing D i) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.residualModule D i
  letI := L.residualModule_tower D i
  letI := L.componentResidueRingAlgebra D m
  letI : SMul κ (L.componentResidueRing D m) := Algebra.toSMul
  letI : Module κ (L.componentResidueRing D m) := Algebra.toModule
  letI : IsScalarTower κ κ (L.componentResidueRing D m) := ⟨fun a b c => mul_smul a b c⟩
  letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
  letI : GrpObj (Over.mk (L.componentResidueProjection D m)) := L.componentResidueGroupObject D m
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) := L.componentResidueGroupObject D m
  letI : GrpObj (Over.mk (L.residualQuadraticProjection D i)) := L.residualQuadraticGroup D i
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.residualQuadraticRing D i)) := L.residualQuadraticGroup D i
  set_option maxRecDepth 1024 in
    exact QuadraticOrthogonal.counit_of_points (L.residualQuadraticBasis D i)
      (L.residualQuadratic D i) (L.residueQuadraticCoordinates D m hm i)
      (L.residueQuadraticCoordinates_one_test D m hm i (T := κ))

/-- Entire full source comultiplication diagram on the tensor
square, with both coordinate factors and every coefficient retained. -/
theorem residueQuadraticCoordinates_comultiplication :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI := L.residualModule D i
    letI := L.residualModule_tower D i
    letI := L.componentResidueRingAlgebra D m
    letI : SMul κ (L.componentResidueRing D m) := Algebra.toSMul
    letI : Module κ (L.componentResidueRing D m) := Algebra.toModule
    letI : IsScalarTower κ κ (L.componentResidueRing D m) := ⟨fun a b c => mul_smul a b c⟩
    letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
    letI : GrpObj (Over.mk (L.componentResidueProjection D m)) := L.componentResidueGroupObject D m
    letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) := L.componentResidueGroupObject D m
    letI : GrpObj (Over.mk (L.residualQuadraticProjection D i)) := L.residualQuadraticGroup D i
    letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.residualQuadraticRing D i)) := L.residualQuadraticGroup D i
    (L.residueGroupComultiplication D m).comp (L.residueQuadraticCoordinates D m hm i) =
      (Algebra.TensorProduct.map (L.residueQuadraticCoordinates D m hm i)
        (L.residueQuadraticCoordinates D m hm i)).comp
          (AffineEtaleReduction.comultiplication (A := κ) (L.residualQuadraticRing D i)) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.residualModule D i
  letI := L.residualModule_tower D i
  letI := L.componentResidueRingAlgebra D m
  letI : SMul κ (L.componentResidueRing D m) := Algebra.toSMul
  letI : Module κ (L.componentResidueRing D m) := Algebra.toModule
  letI : IsScalarTower κ κ (L.componentResidueRing D m) := ⟨fun a b c => mul_smul a b c⟩
  letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
  letI : GrpObj (Over.mk (L.componentResidueProjection D m)) := L.componentResidueGroupObject D m
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) := L.componentResidueGroupObject D m
  letI : GrpObj (Over.mk (L.residualQuadraticProjection D i)) := L.residualQuadraticGroup D i
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.residualQuadraticRing D i)) := L.residualQuadraticGroup D i
  exact QuadraticOrthogonal.comultiplication_of_points (L.residualQuadraticBasis D i)
    (L.residualQuadratic D i) (L.residueQuadraticCoordinates D m hm i)
    (fun p q => L.residueQuadraticCoordinates_mul_test D m hm i p q)

/-- The same full quadratic map is a group morphism;
its two entire group diagrams are derived, not assumed. -/
theorem residueQuadraticMap_isMonHom :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI := L.residualModule D i
    letI := L.residualModule_tower D i
    letI := L.componentResidueRingAlgebra D m
    letI : SMul κ (L.componentResidueRing D m) := Algebra.toSMul
    letI : Module κ (L.componentResidueRing D m) := Algebra.toModule
    letI : IsScalarTower κ κ (L.componentResidueRing D m) := ⟨fun a b c => mul_smul a b c⟩
    letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
    letI : GrpObj (Over.mk (L.componentResidueProjection D m)) := L.componentResidueGroupObject D m
    letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) := L.componentResidueGroupObject D m
    letI : GrpObj (Over.mk (L.residualQuadraticProjection D i)) := L.residualQuadraticGroup D i
    letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.residualQuadraticRing D i)) := L.residualQuadraticGroup D i
    IsMonHom (L.residueQuadraticMap D m hm i) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.residualModule D i
  letI := L.residualModule_tower D i
  letI := L.componentResidueRingAlgebra D m
  letI : SMul κ (L.componentResidueRing D m) := Algebra.toSMul
  letI : Module κ (L.componentResidueRing D m) := Algebra.toModule
  letI : IsScalarTower κ κ (L.componentResidueRing D m) := ⟨fun a b c => mul_smul a b c⟩
  letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
  letI : GrpObj (Over.mk (L.componentResidueProjection D m)) := L.componentResidueGroupObject D m
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) := L.componentResidueGroupObject D m
  letI : GrpObj (Over.mk (L.residualQuadraticProjection D i)) := L.residualQuadraticGroup D i
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.residualQuadraticRing D i)) := L.residualQuadraticGroup D i
  apply ComponentAffine.isMonHom_from_coordinates (L.residueQuadraticCoordinates D m hm i)
    (AffineEtaleReduction.counit (A := κ) (L.residualQuadraticRing D i))
    (AffineEtaleReduction.comultiplication (A := κ) (L.residualQuadraticRing D i))
  · exact ComponentAffine.extracted_counit
  · exact ComponentAffine.extracted_comultiplication
  · exact L.residueQuadraticCoordinates_counit D m hm i
  · exact L.residueQuadraticCoordinates_comultiplication D m hm i

end LocalDensityMass.BasedLattice
