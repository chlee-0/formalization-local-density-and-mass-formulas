import LocalDensityMass.Geometry.Smoothening.GroupSmoothFromNeighborhood
import LocalDensityMass.Geometry.Smoothening.NaiveOrthogonalGroup

/-! Complete product geometry,independent of etale factor consumers. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory CategoryTheory.Limits
open scoped CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.EtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] [Fintype k]
  (E : Over (NaiveOrthogonal.Base (A := k))) [IsAffine E.left] [LocallyOfFiniteType E.hom] [GrpObj E]
omit [Fintype k] [GrpObj E] in
/-- The product is affine finite type, even when nonreduced. -/
theorem product_geometry : IsAffine (E ⊗ E).left ∧ LocallyOfFiniteType (E ⊗ E).hom := by
  letI : IsAffine ((𝟭 Scheme).obj E.left) := inferInstanceAs (IsAffine E.left)
  letI : IsAffine ((Functor.fromPUnit (NaiveOrthogonal.Base (A := k))).obj E.right) :=
    inferInstanceAs (IsAffine (NaiveOrthogonal.Base (A := k)))
  letI : IsAffineHom E.hom := isAffineHom_of_isAffine E.hom
  change IsAffine (pullback E.hom E.hom : Scheme) ∧
    LocallyOfFiniteType (pullback.fst E.hom E.hom ≫ E.hom)
  exact ⟨inferInstance,inferInstance⟩

end LocalDensityMass.EtaleReduction
