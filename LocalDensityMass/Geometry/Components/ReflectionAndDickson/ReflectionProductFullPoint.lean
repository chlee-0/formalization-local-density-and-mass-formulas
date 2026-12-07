import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionFullPointEvaluation

/-! Every supported factor, including omitted zero factors, retains its
projection after left-centering. -/
noncomputable section
open IsLocalRing CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (i : ℕ)

/-- The same left-centered supported product has its factor on every test. -/
theorem residualSupportedFactorLeftCentered_own
    (X : Over (NaiveOrthogonal.Base (A := κ)))
    (p q : X ⟶ Over.mk (L.residualReducedQuadraticProjection D i)) :
  letI := L.residualReducedQuadraticGroup D i
  letI := L.residualProductGroup D
  ((p ≫ L.residualSupportedFactor D i)⁻¹ * (q ≫ L.residualSupportedFactor D i)) ≫
      L.residualProductProjection D i = p⁻¹ * q := by
  letI := L.residualReducedQuadraticGroup D i
  letI := L.residualProductGroup D
  letI := L.residualProductProjection_isMonHom D i
  let projectionHom : (X ⟶ L.residualProductTarget D) →*
      (X ⟶ Over.mk (L.residualReducedQuadraticProjection D i)) :=
    { toFun := fun t => t ≫ L.residualProductProjection D i
      map_one' := MonObj.one_comp _
      map_mul' := fun p q => MonObj.mul_comp p q _ }
  change projectionHom ((p ≫ L.residualSupportedFactor D i)⁻¹ *
    (q ≫ L.residualSupportedFactor D i)) = p⁻¹ * q
  rw [map_mul, map_inv]
  change ((p ≫ L.residualSupportedFactor D i) ≫ L.residualProductProjection D i)⁻¹ *
    ((q ≫ L.residualSupportedFactor D i) ≫ L.residualProductProjection D i) = p⁻¹ * q
  simp only [Category.assoc, L.residualSupportedFactor_projection D i i,
    L.residualSupportedFactorLeg_own D i, Category.comp_id]

/-- The same left-centered supported product has its other factor on every test. -/
theorem residualSupportedFactorLeftCentered_other (j : ℕ) (hij : i ≠ j)
    (X : Over (NaiveOrthogonal.Base (A := κ)))
    (p q : X ⟶ Over.mk (L.residualReducedQuadraticProjection D i)) :
  letI := L.residualReducedQuadraticGroup D i
  letI := L.residualReducedQuadraticGroup D j
  letI := L.residualProductGroup D
  ((p ≫ L.residualSupportedFactor D i)⁻¹ * (q ≫ L.residualSupportedFactor D i)) ≫
      L.residualProductProjection D j = 1 := by
  letI := L.residualReducedQuadraticGroup D i
  letI := L.residualReducedQuadraticGroup D j
  letI := L.residualProductGroup D
  letI := L.residualProductProjection_isMonHom D j
  let projectionHom : (X ⟶ L.residualProductTarget D) →*
      (X ⟶ Over.mk (L.residualReducedQuadraticProjection D j)) :=
    { toFun := fun t => t ≫ L.residualProductProjection D j
      map_one' := MonObj.one_comp _
      map_mul' := fun p q => MonObj.mul_comp p q _ }
  change projectionHom ((p ≫ L.residualSupportedFactor D i)⁻¹ *
    (q ≫ L.residualSupportedFactor D i)) = 1
  rw [map_mul, map_inv]
  change ((p ≫ L.residualSupportedFactor D i) ≫ L.residualProductProjection D j)⁻¹ *
    ((q ≫ L.residualSupportedFactor D i) ≫ L.residualProductProjection D j) = 1
  simp only [Category.assoc, L.residualSupportedFactor_projection D i j,
    residualSupportedFactorLeg, dif_neg hij, MonObj.comp_one, inv_one, one_mul]

variable [IsAdicComplete (maximalIdeal A) A]
  (T : Type u) [CommRing T] [Algebra κ T]
local notation "R" => L.ReflectionOpenRing D.uniformizer i D.uniformizer_irreducible.ne_zero
local notation "B" => κ ⊗[A] R
local notation "Bred" => B ⧸ nilradical B

/-- The phi own-factor has the full matrices of the same left-centered family. -/
theorem reflectionLeftCenteredPoint_ownFull
    (η₀ η₁ : letI : Algebra A κ := D.reduction.toAlgebra
      letI : CommRing Bred := inferInstance
      letI : Algebra κ Bred := inferInstance
      Bred →ₐ[κ] T)
    (m : ℕ) (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) :
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : CommRing Bred := inferInstance
  letI : Algebra κ Bred := inferInstance
  letI : IsScalarTower A κ Bred := inferInstance
  letI := L.componentResidueRingAlgebra D m
  letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI := L.componentResidueGroupObject D m
  letI := L.residualProductGroup D
  letI := L.residualModule D i
  letI := L.residualModule_tower D i
  letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) :=
    Algebra.TensorProduct.rightAlgebra
  letI := L.residualQuadraticGroup D i
  letI := L.residualReducedQuadraticGroup D i
  L.residualReducedQuadraticFullPointHom D i T
      ((L.reflectionLeftCenteredPoint D i m T η₀ η₁ ≫
        L.residualProductMap D m hm) ≫ L.residualProductProjection D i) =
    (QuadraticOrthogonal.represented (T := T) (L.residualQuadraticBasis D i)
      (L.residualQuadratic D i) (η₀.comp (L.reflectionUniversalUnitCoordinates D i)))⁻¹ *
    QuadraticOrthogonal.represented (T := T) (L.residualQuadraticBasis D i)
      (L.residualQuadratic D i) (η₁.comp (L.reflectionUniversalUnitCoordinates D i)) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : CommRing Bred := inferInstance
  letI : Algebra κ Bred := inferInstance
  letI : IsScalarTower A κ Bred := inferInstance
  letI := L.componentResidueRingAlgebra D m
  letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI := L.componentResidueGroupObject D m
  letI := L.residualProductGroup D
  letI := L.residualModule D i
  letI := L.residualModule_tower D i
  letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) :=
    Algebra.TensorProduct.rightAlgebra
  letI := L.residualQuadraticGroup D i
  letI := L.residualReducedQuadraticGroup D i
  rw [L.reflectionLeftCenteredPoint_product D i m T η₀ η₁ hm]
  have h := L.residualSupportedFactorLeftCentered_own D i (AffineEtaleReduction.affine (A := κ) T)
    (AffineEtaleReduction.affineMap η₀ ≫ L.reflectionUniversalUnitMorphism D i)
    (AffineEtaleReduction.affineMap η₁ ≫ L.reflectionUniversalUnitMorphism D i)
  simp only [Category.assoc] at h
  rw [h]
  exact L.reflectionReducedFullPoint_leftCentered D i T η₀ η₁

/-- Every OTHER phi factor is identity, including omitted zero factors. -/
theorem reflectionLeftCenteredPoint_other
    (η₀ η₁ : letI : Algebra A κ := D.reduction.toAlgebra
      letI : CommRing Bred := inferInstance
      letI : Algebra κ Bred := inferInstance
      Bred →ₐ[κ] T)
    (m : ℕ) (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) (j : ℕ) (hij : i ≠ j) :
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : CommRing Bred := inferInstance
  letI : Algebra κ Bred := inferInstance
  letI : IsScalarTower A κ Bred := inferInstance
  letI := L.componentResidueRingAlgebra D m
  letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI := L.componentResidueGroupObject D m
  letI := L.residualProductGroup D
  letI := L.residualModule D i
  letI := L.residualModule_tower D i
  letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) :=
    Algebra.TensorProduct.rightAlgebra
  letI := L.residualQuadraticGroup D i
  letI := L.residualReducedQuadraticGroup D i
  letI := L.residualReducedQuadraticGroup D j
  (L.reflectionLeftCenteredPoint D i m T η₀ η₁ ≫
    L.residualProductMap D m hm) ≫ L.residualProductProjection D j = 1 := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : CommRing Bred := inferInstance
  letI : Algebra κ Bred := inferInstance
  letI : IsScalarTower A κ Bred := inferInstance
  letI := L.componentResidueRingAlgebra D m
  letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI := L.componentResidueGroupObject D m
  letI := L.residualProductGroup D
  letI := L.residualModule D i
  letI := L.residualModule_tower D i
  letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) :=
    Algebra.TensorProduct.rightAlgebra
  letI := L.residualQuadraticGroup D i
  letI := L.residualReducedQuadraticGroup D i
  letI := L.residualReducedQuadraticGroup D j
  rw [L.reflectionLeftCenteredPoint_product D i m T η₀ η₁ hm]
  simpa only [Category.assoc] using L.residualSupportedFactorLeftCentered_other D i j hij
    (AffineEtaleReduction.affine (A := κ) T)
    (AffineEtaleReduction.affineMap η₀ ≫ L.reflectionUniversalUnitMorphism D i)
    (AffineEtaleReduction.affineMap η₁ ≫ L.reflectionUniversalUnitMorphism D i)

end LocalDensityMass.BasedLattice
