import LocalDensityMass.Foundations.OrthogonalGroups.ResidueQuadraticGroupMorphismBasic
import LocalDensityMass.Foundations.OrthogonalGroups.ReducedQuadraticGroup
import LocalDensityMass.Foundations.OrthogonalGroups.ResidueQuadraticPointHom
import LocalDensityMass.Foundations.OrthogonalGroups.QuadraticOrthogonalAffinePoints

/-! The same full and reduced residual quadratic maps have
whole coordinate and categorical group diagrams. -/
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
/-- The same reduced phi_i is a group morphism, reflecting
through its proved Mono/IsMonHom inclusion after discharging the full premise. -/
theorem residueReducedQuadraticMap_isMonHom :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI := L.residualModule D i
    letI := L.residualModule_tower D i
    letI := L.componentResidueRingAlgebra D m
    letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
    letI : GrpObj (Over.mk (L.componentResidueProjection D m)) := L.componentResidueGroupObject D m
    letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) := L.componentResidueGroupObject D m
    letI : GrpObj (Over.mk (L.residualQuadraticProjection D i)) := L.residualQuadraticGroup D i
    letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.residualQuadraticRing D i)) := L.residualQuadraticGroup D i
    letI : GrpObj (Over.mk (L.residualReducedQuadraticProjection D i)) := L.residualReducedQuadraticGroup D i
    IsMonHom (L.residueReducedQuadraticMap D m hm i) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.residualModule D i
  letI := L.residualModule_tower D i
  letI := L.componentResidueRingAlgebra D m
  letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
  letI : GrpObj (Over.mk (L.componentResidueProjection D m)) := L.componentResidueGroupObject D m
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) := L.componentResidueGroupObject D m
  letI : GrpObj (Over.mk (L.residualQuadraticProjection D i)) := L.residualQuadraticGroup D i
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.residualQuadraticRing D i)) := L.residualQuadraticGroup D i
  letI : GrpObj (Over.mk (L.residualReducedQuadraticProjection D i)) := L.residualReducedQuadraticGroup D i
  exact L.residueReducedQuadraticMap_isMonHom_of_full D m hm i
    (L.residueQuadraticMap_isMonHom D m hm i)

/-- The full source inverse diagram retains both inverse maps. -/
theorem residueQuadraticMap_inv :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI := L.residualModule D i
    letI := L.residualModule_tower D i
    letI := L.componentResidueRingAlgebra D m
    letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
    letI : GrpObj (Over.mk (L.componentResidueProjection D m)) := L.componentResidueGroupObject D m
    letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) := L.componentResidueGroupObject D m
    letI : GrpObj (Over.mk (L.residualQuadraticProjection D i)) := L.residualQuadraticGroup D i
    letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.residualQuadraticRing D i)) := L.residualQuadraticGroup D i
    GrpObj.inv ≫ L.residueQuadraticMap D m hm i =
      L.residueQuadraticMap D m hm i ≫ GrpObj.inv := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.residualModule D i
  letI := L.residualModule_tower D i
  letI := L.componentResidueRingAlgebra D m
  letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
  letI : GrpObj (Over.mk (L.componentResidueProjection D m)) := L.componentResidueGroupObject D m
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) := L.componentResidueGroupObject D m
  letI : GrpObj (Over.mk (L.residualQuadraticProjection D i)) := L.residualQuadraticGroup D i
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.residualQuadraticRing D i)) := L.residualQuadraticGroup D i
  letI := L.residueQuadraticMap_isMonHom D m hm i
  exact GrpObj.inv_hom _

/-- The same reduced source inverse diagram, including zero targets. -/
theorem residueReducedQuadraticMap_inv :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI := L.residualModule D i
    letI := L.residualModule_tower D i
    letI := L.componentResidueRingAlgebra D m
    letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
    letI : GrpObj (Over.mk (L.componentResidueProjection D m)) := L.componentResidueGroupObject D m
    letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) := L.componentResidueGroupObject D m
    letI : GrpObj (Over.mk (L.residualQuadraticProjection D i)) := L.residualQuadraticGroup D i
    letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.residualQuadraticRing D i)) := L.residualQuadraticGroup D i
    letI : GrpObj (Over.mk (L.residualReducedQuadraticProjection D i)) := L.residualReducedQuadraticGroup D i
    GrpObj.inv ≫ L.residueReducedQuadraticMap D m hm i =
      L.residueReducedQuadraticMap D m hm i ≫ GrpObj.inv := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.residualModule D i
  letI := L.residualModule_tower D i
  letI := L.componentResidueRingAlgebra D m
  letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
  letI : GrpObj (Over.mk (L.componentResidueProjection D m)) := L.componentResidueGroupObject D m
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) := L.componentResidueGroupObject D m
  letI : GrpObj (Over.mk (L.residualQuadraticProjection D i)) := L.residualQuadraticGroup D i
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.residualQuadraticRing D i)) := L.residualQuadraticGroup D i
  letI : GrpObj (Over.mk (L.residualReducedQuadraticProjection D i)) := L.residualReducedQuadraticGroup D i
  letI := L.residueReducedQuadraticMap_isMonHom D m hm i
  exact GrpObj.inv_hom _

/-- The same map gives a true point hom on all residue schemes,
without affine, smooth, finite-type or global-section restrictions. -/
def residueQuadraticSchemePointHom (X : Over (NaiveOrthogonal.Base (A := κ))) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI := L.residualModule D i
    letI := L.residualModule_tower D i
    letI := L.componentResidueRingAlgebra D m
    letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
    letI : GrpObj (Over.mk (L.componentResidueProjection D m)) := L.componentResidueGroupObject D m
    letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) := L.componentResidueGroupObject D m
    letI : GrpObj (Over.mk (L.residualQuadraticProjection D i)) := L.residualQuadraticGroup D i
    letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.residualQuadraticRing D i)) := L.residualQuadraticGroup D i
    (X ⟶ L.componentResidueObject D m) →* (X ⟶ Over.mk (L.residualQuadraticProjection D i)) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.residualModule D i
  letI := L.residualModule_tower D i
  letI := L.componentResidueRingAlgebra D m
  letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
  letI : GrpObj (Over.mk (L.componentResidueProjection D m)) := L.componentResidueGroupObject D m
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) := L.componentResidueGroupObject D m
  letI : GrpObj (Over.mk (L.residualQuadraticProjection D i)) := L.residualQuadraticGroup D i
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.residualQuadraticRing D i)) := L.residualQuadraticGroup D i
  letI := L.residueQuadraticMap_isMonHom D m hm i
  exact
    { toFun := fun p => p ≫ L.residueQuadraticMap D m hm i
      map_one' := MonObj.one_comp (L.residueQuadraticMap D m hm i)
      map_mul' := fun p q => MonObj.mul_comp p q (L.residueQuadraticMap D m hm i) }

/-- Entire all-scheme Gamma coordinates are the map;
no smoothness or reducedness of global sections is assumed. -/
theorem residueQuadraticSchemePointHom_coordinates (X : Over (NaiveOrthogonal.Base (A := κ)))
    (p : X ⟶ L.componentResidueObject D m) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI := L.residualModule D i
    letI := L.residualModule_tower D i
    letI := L.componentResidueRingAlgebra D m
    letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
    letI : GrpObj (Over.mk (L.componentResidueProjection D m)) := L.componentResidueGroupObject D m
    letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) := L.componentResidueGroupObject D m
    letI : GrpObj (Over.mk (L.residualQuadraticProjection D i)) := L.residualQuadraticGroup D i
    letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.residualQuadraticRing D i)) := L.residualQuadraticGroup D i
    NaiveOrthogonal.affineOverHomEquiv (L.residualQuadraticRing D i) X
      (L.residueQuadraticSchemePointHom D m hm i X p) =
        (NaiveOrthogonal.affineOverHomEquiv (L.componentResidueRing D m) X p).comp
          (L.residueQuadraticCoordinates D m hm i) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.residualModule D i
  letI := L.residualModule_tower D i
  letI := L.componentResidueRingAlgebra D m
  letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
  letI : GrpObj (Over.mk (L.componentResidueProjection D m)) := L.componentResidueGroupObject D m
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) := L.componentResidueGroupObject D m
  letI : GrpObj (Over.mk (L.residualQuadraticProjection D i)) := L.residualQuadraticGroup D i
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.residualQuadraticRing D i)) := L.residualQuadraticGroup D i
  exact ComponentAffine.coordinates_spec_comp (L.residualQuadraticRing D i)
    (L.componentResidueRing D m) X p (L.residueQuadraticCoordinates D m hm i)

/-- The same map gives a true point hom on all residue schemes,
without affine, smooth, finite-type or global-section restrictions. -/
def residueReducedQuadraticSchemePointHom (X : Over (NaiveOrthogonal.Base (A := κ))) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI := L.residualModule D i
    letI := L.residualModule_tower D i
    letI := L.componentResidueRingAlgebra D m
    letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
    letI : GrpObj (Over.mk (L.componentResidueProjection D m)) := L.componentResidueGroupObject D m
    letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) := L.componentResidueGroupObject D m
    letI : GrpObj (Over.mk (L.residualQuadraticProjection D i)) := L.residualQuadraticGroup D i
    letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.residualQuadraticRing D i)) := L.residualQuadraticGroup D i
    letI : GrpObj (Over.mk (L.residualReducedQuadraticProjection D i)) := L.residualReducedQuadraticGroup D i
    (X ⟶ L.componentResidueObject D m) →* (X ⟶ Over.mk (L.residualReducedQuadraticProjection D i)) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.residualModule D i
  letI := L.residualModule_tower D i
  letI := L.componentResidueRingAlgebra D m
  letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
  letI : GrpObj (Over.mk (L.componentResidueProjection D m)) := L.componentResidueGroupObject D m
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) := L.componentResidueGroupObject D m
  letI : GrpObj (Over.mk (L.residualQuadraticProjection D i)) := L.residualQuadraticGroup D i
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.residualQuadraticRing D i)) := L.residualQuadraticGroup D i
  letI : GrpObj (Over.mk (L.residualReducedQuadraticProjection D i)) := L.residualReducedQuadraticGroup D i
  letI := L.residueReducedQuadraticMap_isMonHom D m hm i
  exact
    { toFun := fun p => p ≫ L.residueReducedQuadraticMap D m hm i
      map_one' := MonObj.one_comp (L.residueReducedQuadraticMap D m hm i)
      map_mul' := fun p q => MonObj.mul_comp p q (L.residueReducedQuadraticMap D m hm i) }

/-- Entire all-scheme Gamma coordinates are the map;
no smoothness or reducedness of global sections is assumed. -/
theorem residueReducedQuadraticSchemePointHom_coordinates (X : Over (NaiveOrthogonal.Base (A := κ)))
    (p : X ⟶ L.componentResidueObject D m) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI := L.residualModule D i
    letI := L.residualModule_tower D i
    letI := L.componentResidueRingAlgebra D m
    letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
    letI : GrpObj (Over.mk (L.componentResidueProjection D m)) := L.componentResidueGroupObject D m
    letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) := L.componentResidueGroupObject D m
    letI : GrpObj (Over.mk (L.residualQuadraticProjection D i)) := L.residualQuadraticGroup D i
    letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.residualQuadraticRing D i)) := L.residualQuadraticGroup D i
    letI : GrpObj (Over.mk (L.residualReducedQuadraticProjection D i)) := L.residualReducedQuadraticGroup D i
    NaiveOrthogonal.affineOverHomEquiv (L.residualReducedQuadraticRing D i) X
      (L.residueReducedQuadraticSchemePointHom D m hm i X p) =
        (NaiveOrthogonal.affineOverHomEquiv (L.componentResidueRing D m) X p).comp
          (L.residueReducedQuadraticCoordinates D m hm i) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.residualModule D i
  letI := L.residualModule_tower D i
  letI := L.componentResidueRingAlgebra D m
  letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
  letI : GrpObj (Over.mk (L.componentResidueProjection D m)) := L.componentResidueGroupObject D m
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) := L.componentResidueGroupObject D m
  letI : GrpObj (Over.mk (L.residualQuadraticProjection D i)) := L.residualQuadraticGroup D i
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.residualQuadraticRing D i)) := L.residualQuadraticGroup D i
  letI : GrpObj (Over.mk (L.residualReducedQuadraticProjection D i)) := L.residualReducedQuadraticGroup D i
  exact ComponentAffine.coordinates_spec_comp (L.residualReducedQuadraticRing D i)
    (L.componentResidueRing D m) X p (L.residueReducedQuadraticCoordinates D m hm i)
end LocalDensityMass.BasedLattice
