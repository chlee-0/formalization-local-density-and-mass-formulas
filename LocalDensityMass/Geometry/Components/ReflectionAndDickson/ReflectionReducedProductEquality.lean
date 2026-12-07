import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionReducedFactorEquality
import LocalDensityMass.Geometry.Residual.ResidualSupportedFactorBasic

noncomputable section
open IsLocalRing CategoryTheory CategoryTheory.Limits AlgebraicGeometry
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

/-- The entire reduced reflection family has its supported product value. -/
theorem reflectionReducedPhi_product :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : CommRing Bred := inferInstance
    letI : Algebra κ Bred := inferInstance
    letI : IsScalarTower A κ Bred := inferInstance
    letI := L.residualModule D i
    letI := L.residualModule_tower D i
    letI := L.componentResidueRingAlgebra D m
    letI : Algebra (L.geometricDilatationStage D m).carrier
      (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
    L.reflectionReducedFamilyPoint D m i ≫ L.residualProductMap D m hm =
      L.reflectionUniversalUnitMorphism D i ≫ L.residualSupportedFactor D i := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : CommRing Bred := inferInstance
  letI : Algebra κ Bred := inferInstance
  letI : IsScalarTower A κ Bred := inferInstance
  letI := L.residualModule D i
  letI := L.residualModule_tower D i
  letI := L.componentResidueRingAlgebra D m
  letI : Algebra (L.geometricDilatationStage D m).carrier
    (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
  letI := L.residualProductGroup D
  letI : ∀ j : ℕ, GrpObj (Over.mk (L.residualReducedQuadraticProjection D j)) :=
    fun j => L.residualReducedQuadraticGroup D j
  apply (L.residualProductIsLimit D).hom_ext
  intro ⟨j⟩
  letI := L.residualModule D j
  letI := L.residualReducedQuadraticGroup D j
  change (L.reflectionReducedFamilyPoint D m i ≫ L.residualProductMap D m hm) ≫
      L.residualProductProjection D j =
    (L.reflectionUniversalUnitMorphism D i ≫ L.residualSupportedFactor D i) ≫
      L.residualProductProjection D j
  simp only [Category.assoc]
  rw [L.residualSupportedFactor_projection]
  by_cases hji : j = i
  · subst j
    rw [L.residualSupportedFactorLeg_own, Category.comp_id]
    exact L.reflectionReducedPhi_own D i m hm
  · have hleg : L.residualSupportedFactorLeg D i j = 1 := by
      simp [residualSupportedFactorLeg, Ne.symm hji]
    rw [hleg, MonObj.comp_one]
    exact L.reflectionReducedPhi_other D i m hm j hji

end LocalDensityMass.BasedLattice
