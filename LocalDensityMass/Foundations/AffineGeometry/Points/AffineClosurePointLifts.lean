import LocalDensityMass.Foundations.AffineGeometry.Points.AffineClosedFieldPointsBasic
import LocalDensityMass.Geometry.Components.ComponentSchemes.GeometricComponentModelCore

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.AffineGeometricFinite
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k]
/-- Surjective affine finite-type scheme maps lift closure-valued points;
no statement about arbitrary algebra-valued point surjectivity is made. -/
theorem closure_points_surjective
    {G H : Over (NaiveOrthogonal.Base (A := k))}
    [IsAffine G.left] [IsAffine H.left] [LocallyOfFiniteType G.hom] [LocallyOfFiniteType H.hom]
    (f : G ⟶ H) [Surjective f.left] :
    Function.Surjective (fun p : AffineEtaleReduction.affine (A := k) (AlgebraicClosure k) ⟶ G => p ≫ f) := by
  let b := GroupFiberNeighborhood.scalarBaseMap (A := k) (AlgebraicClosure k)
  let T := Over.pullback b
  letI := (GeometricComponentModel.field_geometry (K := AlgebraicClosure k) G).1
  letI := (GeometricComponentModel.field_geometry (K := AlgebraicClosure k) G).2
  letI := (GeometricComponentModel.field_geometry (K := AlgebraicClosure k) H).1
  letI : Surjective (T.map f).left := MorphismProperty.overPullbackMap (P := @Surjective) b f inferInstance
  let i := ConnectedOpenGroupImage.baseIso (k := AlgebraicClosure k)
  intro x
  obtain ⟨y,hy⟩ := closed_field_points_surjective (T.map f)
    (i.hom ≫ (ScalarFiber.pointsEquiv b H).symm x)
  change y ≫ T.map f = i.hom ≫ (ScalarFiber.pointsEquiv b H).symm x at hy
  let z := i.inv ≫ y
  have hz : z ≫ T.map f = (ScalarFiber.pointsEquiv b H).symm x := by
    rw [Category.assoc,hy,← Category.assoc,Iso.inv_hom_id,Category.id_comp]
  refine ⟨ScalarFiber.pointsEquiv b G z,?_⟩
  have hn : ScalarFiber.pointsEquiv b H (z ≫ T.map f) = ScalarFiber.pointsEquiv b G z ≫ f := by
    apply Over.OverMorphism.ext
    change (z.left ≫ (T.map f).left) ≫ pullback.fst H.hom b =
      (z.left ≫ pullback.fst G.hom b) ≫ f.left
    simp only [T,Category.assoc,Over.pullback_map_left,pullback.lift_fst]
  rw [hz] at hn
  exact hn.symm.trans ((ScalarFiber.pointsEquiv b H).apply_symm_apply x)
end LocalDensityMass.AffineGeometricFinite
