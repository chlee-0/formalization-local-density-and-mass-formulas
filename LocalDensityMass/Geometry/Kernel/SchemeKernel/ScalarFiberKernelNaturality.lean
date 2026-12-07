import LocalDensityMass.Foundations.FlatDescent.ScalarFiberTestPoints

noncomputable section
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits MonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
universe u

namespace LocalDensityMass.ScalarFiber
attribute [local instance] Over.cartesianMonoidalCategory
variable {B T : Scheme.{u}} (d : T ⟶ B)
  {G H : Over B} [GrpObj G] [GrpObj H]

omit [GrpObj G] [GrpObj H] in
/-- The whole first projection commutes with the pulled-back map on
every test. This is the scalar group square, not a point certificate. -/
theorem testPointToBase_postcomp (f : G ⟶ H) (X : Over T)
    (p : X ⟶ (Over.pullback d).obj G) :
    testPointToBase d H X (p ≫ (Over.pullback d).map f) =
      testPointToBase d G X p ≫ f := by
  apply Over.OverMorphism.ext
  have hf : ((Over.pullback d).map f).left ≫ pullback.fst H.hom d =
      pullback.fst G.hom d ≫ f.left := by
    exact pullback.lift_fst _ _ _
  change (p.left ≫ ((Over.pullback d).map f).left) ≫ pullback.fst H.hom d =
    (p.left ≫ pullback.fst G.hom d) ≫ f.left
  exact (Category.assoc _ _ _).trans
    ((congrArg (fun q => p.left ≫ q) hf).trans (Category.assoc _ _ _).symm)

end LocalDensityMass.ScalarFiber
