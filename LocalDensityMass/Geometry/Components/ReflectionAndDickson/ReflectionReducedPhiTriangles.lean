import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionNamedOtherCoordinateEquality
import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionUniversalUnitTriangle

/-! Product projections and full target inclusions on the
same reduced reflection parameter fibre. -/
noncomputable section
open IsLocalRing CategoryTheory AlgebraicGeometry
open scoped TensorProduct
universe u
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (i : ℕ)
  (m : ℕ) (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
local notation "R" => L.ReflectionOpenRing D.uniformizer i D.uniformizer_irreducible.ne_zero
local notation "B" => κ ⊗[A] R
local notation "Bred" => B ⧸ nilradical B

/-- Every product projection retains its entire full coordinate map. -/
theorem reflectionReducedPhi_fullCoordinates (j : ℕ) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : CommRing Bred := inferInstance
    letI : Algebra κ Bred := inferInstance
    letI : IsScalarTower A κ Bred := inferInstance
    letI := L.residualModule D j
    letI := L.residualModule_tower D j
    letI := L.componentResidueRingAlgebra D m
    letI : Algebra (L.geometricDilatationStage D m).carrier
      (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
    L.reflectionReducedFamilyPoint D m i ≫ L.residualProductMap D m hm ≫
      L.residualProductProjection D j ≫ L.residualReducedQuadraticInclusionOver D j =
        AffineEtaleReduction.affineMap (A := κ)
          (T := L.residualQuadraticRing D j) (U := Bred)
          (L.reflectionReducedFullCoordinates D i m hm j) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : CommRing Bred := inferInstance
  letI : Algebra κ Bred := inferInstance
  letI : IsScalarTower A κ Bred := inferInstance
  letI := L.residualModule D j
  letI := L.residualModule_tower D j
  letI := L.componentResidueRingAlgebra D m
  letI : Algebra (L.geometricDilatationStage D m).carrier
    (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
  rw [← Category.assoc (L.residualProductMap D m hm)
    (L.residualProductProjection D j) (L.residualReducedQuadraticInclusionOver D j),
    L.residualProductMap_projection, L.residueReducedQuadraticMap_comp]
  change AffineEtaleReduction.affineMap (A := κ)
      (L.reflectionReducedFamilyCoordinates D m i) ≫
    AffineEtaleReduction.affineMap (A := κ) (L.residueQuadraticCoordinates D m hm j) =
      AffineEtaleReduction.affineMap (A := κ)
        ((L.reflectionReducedFamilyCoordinates D m i).comp
          (L.residueQuadraticCoordinates D m hm j))
  exact (AffineEtaleReduction.affineMap_comp
    (L.residueQuadraticCoordinates D m hm j)
    (L.reflectionReducedFamilyCoordinates D m i)).symm

/-- The phi projection followed by its full inclusion is the unit family. -/
theorem reflectionReducedPhi_own_full :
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
      L.residualProductProjection D i ≫ L.residualReducedQuadraticInclusionOver D i =
        L.reflectionUniversalUnitMorphism D i ≫
          L.residualReducedQuadraticInclusionOver D i := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : CommRing Bred := inferInstance
  letI : Algebra κ Bred := inferInstance
  letI : IsScalarTower A κ Bred := inferInstance
  letI := L.residualModule D i
  letI := L.residualModule_tower D i
  letI := L.componentResidueRingAlgebra D m
  letI : Algebra (L.geometricDilatationStage D m).carrier
    (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
  rw [L.reflectionReducedPhi_fullCoordinates, L.reflectionUniversalUnitMorphism_full]
  exact congrArg (fun f : L.residualQuadraticRing D i →ₐ[κ] Bred =>
    AffineEtaleReduction.affineMap (A := κ) (T := L.residualQuadraticRing D i) (U := Bred) f)
      (L.reflectionNamedReducedCoordinates_own D i m hm)

/-- Every other full projection has the entire named identity coordinates. -/
theorem reflectionReducedPhi_other_full (j : ℕ) (hj : j ≠ i) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : CommRing Bred := inferInstance
    letI : Algebra κ Bred := inferInstance
    letI : IsScalarTower A κ Bred := inferInstance
    letI := L.residualModule D j
    letI := L.residualModule_tower D j
    letI := L.componentResidueRingAlgebra D m
    letI : Algebra (L.geometricDilatationStage D m).carrier
      (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
    L.reflectionReducedFamilyPoint D m i ≫ L.residualProductMap D m hm ≫
      L.residualProductProjection D j ≫ L.residualReducedQuadraticInclusionOver D j =
        AffineEtaleReduction.affineMap (A := κ)
          (T := L.residualQuadraticRing D j) (U := Bred)
          (L.reflectionReducedIdentityCoordinates D i j) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : CommRing Bred := inferInstance
  letI : Algebra κ Bred := inferInstance
  letI : IsScalarTower A κ Bred := inferInstance
  letI := L.residualModule D j
  letI := L.residualModule_tower D j
  letI := L.componentResidueRingAlgebra D m
  letI : Algebra (L.geometricDilatationStage D m).carrier
    (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
  rw [L.reflectionReducedPhi_fullCoordinates]
  exact congrArg (fun f : L.residualQuadraticRing D j →ₐ[κ] Bred =>
    AffineEtaleReduction.affineMap (A := κ) (T := L.residualQuadraticRing D j) (U := Bred) f)
      (L.reflectionNamedReducedCoordinates_other D i m hm j hj)

end LocalDensityMass.BasedLattice
