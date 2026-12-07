import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionReducedPhiTriangles
import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionIdentityMorphism

noncomputable section
open IsLocalRing CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (i m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
local notation "R" => L.ReflectionOpenRing D.uniformizer i D.uniformizer_irreducible.ne_zero
local notation "B" => κ ⊗[A] R
local notation "Bred" => B ⧸ nilradical B

/-- Every other full projection is the full-target identity. -/
theorem reflectionReducedPhi_other_one_full (j : ℕ) (hj : j ≠ i) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : CommRing Bred := inferInstance
    letI : Algebra κ Bred := inferInstance
    letI : IsScalarTower A κ Bred := inferInstance
    letI := L.residualModule D j
    letI := L.residualModule_tower D j
    letI := L.componentResidueRingAlgebra D m
    letI : Algebra (L.geometricDilatationStage D m).carrier
      (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
    letI := L.residualQuadraticGroup D j
    L.reflectionReducedFamilyPoint D m i ≫ L.residualProductMap D m hm ≫
      L.residualProductProjection D j ≫ L.residualReducedQuadraticInclusionOver D j = 1 := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : CommRing Bred := inferInstance
  letI : Algebra κ Bred := inferInstance
  letI : IsScalarTower A κ Bred := inferInstance
  letI := L.residualModule D j
  letI := L.residualModule_tower D j
  letI := L.componentResidueRingAlgebra D m
  letI : Algebra (L.geometricDilatationStage D m).carrier
    (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
  letI := L.residualQuadraticGroup D j
  rw [L.reflectionReducedPhi_other_full D i m hm j hj]
  exact L.reflectionIdentityMorphism_one D j (T := Bred)

/-- Cancel the full inclusion to identify the reduced factor. -/
theorem reflectionReducedPhi_own :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : CommRing Bred := inferInstance
    letI : Algebra κ Bred := inferInstance
    letI : IsScalarTower A κ Bred := inferInstance
    letI := L.residualModule D i
    letI := L.residualModule_tower D i
    letI := L.componentResidueRingAlgebra D m
    letI : Algebra (L.geometricDilatationStage D m).carrier
      (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
    L.reflectionReducedFamilyPoint D m i ≫ L.residualProductMap D m hm ≫
      L.residualProductProjection D i = L.reflectionUniversalUnitMorphism D i := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : CommRing Bred := inferInstance
  letI : Algebra κ Bred := inferInstance
  letI : IsScalarTower A κ Bred := inferInstance
  letI := L.residualModule D i
  letI := L.residualModule_tower D i
  letI := L.componentResidueRingAlgebra D m
  letI : Algebra (L.geometricDilatationStage D m).carrier
    (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
  letI := L.residualReducedQuadraticInclusion_mono D i
  apply (cancel_mono (L.residualReducedQuadraticInclusionOver D i)).mp
  simpa only [Category.assoc] using L.reflectionReducedPhi_own_full D i m hm

/-- The reduced other factor is the group identity. -/
theorem reflectionReducedPhi_other (j : ℕ) (hj : j ≠ i) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : CommRing Bred := inferInstance
    letI : Algebra κ Bred := inferInstance
    letI : IsScalarTower A κ Bred := inferInstance
    letI := L.residualModule D j
    letI := L.residualModule_tower D j
    letI := L.componentResidueRingAlgebra D m
    letI : Algebra (L.geometricDilatationStage D m).carrier
      (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
    letI := L.residualReducedQuadraticGroup D j
    L.reflectionReducedFamilyPoint D m i ≫ L.residualProductMap D m hm ≫
      L.residualProductProjection D j = 1 := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : CommRing Bred := inferInstance
  letI : Algebra κ Bred := inferInstance
  letI : IsScalarTower A κ Bred := inferInstance
  letI := L.residualModule D j
  letI := L.residualModule_tower D j
  letI := L.componentResidueRingAlgebra D m
  letI : Algebra (L.geometricDilatationStage D m).carrier
    (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
  letI := L.residualQuadraticGroup D j
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.residualQuadraticRing D j)) :=
    L.residualQuadraticGroup D j
  letI := L.residualReducedQuadraticGroup D j
  letI := L.residualReducedQuadraticInclusion_mono D j
  letI := L.residualReducedQuadraticInclusion_isMonHom D j
  apply (cancel_mono (L.residualReducedQuadraticInclusionOver D j)).mp
  rw [MonObj.one_comp]
  simpa only [Category.assoc] using L.reflectionReducedPhi_other_one_full D i m hm j hj

end LocalDensityMass.BasedLattice
