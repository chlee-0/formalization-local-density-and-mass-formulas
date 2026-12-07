import LocalDensityMass.Foundations.OrthogonalGroups.ResidueQuadraticGroupMorphism
import LocalDensityMass.Geometry.Smoothening.ProductGroupSchemesBasic

/-! Categorical products of group objects and their entire test-point
families. This uses product universal properties, not a target-group hypothesis. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite
open scoped CategoryTheory.MonObj MonoidalCategory
universe u v
namespace LocalDensityMass.ProductGroup
variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
  {I : Type} (H : I → C) [∀ i, GrpObj (H i)] [HasProduct H]

/-- A family of group morphisms constructs its unique product morphism. -/
theorem lift_isMonHom {G : C} [GrpObj G] (f : ∀ i, G ⟶ H i) [∀ i, IsMonHom (f i)] :
    letI := groupObject H
    IsMonHom (Pi.lift f) := by
  letI := groupObject H
  apply isMonHom_of_points
  · intro X
    apply (pointsMulEquiv H X).injective
    funext i
    rw [map_one, pointsMulEquiv_apply, Category.assoc, Pi.lift_comp_π]
    exact MonObj.one_comp (f i)
  · intro X p q
    apply (pointsMulEquiv H X).injective
    funext i
    rw [map_mul]
    simp only [pointsMulEquiv_apply, Pi.mul_apply]
    simp only [Category.assoc, Pi.lift_comp_π]
    exact MonObj.mul_comp p q (f i)
end LocalDensityMass.ProductGroup
