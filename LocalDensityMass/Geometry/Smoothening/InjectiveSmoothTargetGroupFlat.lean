import LocalDensityMass.Foundations.AffineGeometry.Coordinates.InjectiveFieldCoordinates
import LocalDensityMass.Foundations.FlatDescent.DenseGroupFlatness
import LocalDensityMass.Geometry.Smoothening.AffineReducedFieldSmooth
import LocalDensityMass.Geometry.Smoothening.SmoothFieldReduced
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-! An affine group map with injective full coefficients to a smooth
finite-type target is faithfully flat. Density is followed by the closed-field flat-open/translation proof, then faithful field reflection. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
namespace LocalDensityMass.InjectiveSmoothTargetGroupFlat
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] (B : Type u) [CommRing B] [Algebra k B]
  {G : Over (NaiveOrthogonal.Base (A := k))} [GrpObj G] [IsAffine G.left] [LocallyOfFiniteType G.hom]
  [GrpObj (AffineEtaleReduction.affine (A := k) B)]
  [LocallyOfFiniteType (AffineEtaleReduction.affine (A := k) B).hom]
  [Smooth (AffineEtaleReduction.affine (A := k) B).hom]
  (f : G ⟶ AffineEtaleReduction.affine (A := k) B) [IsMonHom f]
  (hinj : Function.Injective (NaiveOrthogonal.affineOverHomEquiv B G f))
  (K : Type u) [Field K] [Algebra k K] [IsAlgClosed K]
include hinj in
/-- Same source and target field pullbacks geometry and the dense group cover. -/
theorem field_flat_surjective :
    Flat ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := k) K)).map f).left ∧
      Surjective ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := k) K)).map f).left := by
  let T := Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := k) K)
  let H := AffineEtaleReduction.affine (A := k) B
  letI : IsAffine H.left := inferInstanceAs (IsAffine (Spec (CommRingCat.of B)))
  letI : IsAffine (T.obj G).left := (AffineGeometricFinite.field_geometry G _).1
  letI : IsAffine (T.obj H).left := (AffineGeometricFinite.field_geometry H _).1
  letI : LocallyOfFiniteType (T.obj G).hom := (AffineGeometricFinite.field_geometry G _).2
  letI : LocallyOfFiniteType (T.obj H).hom := (AffineGeometricFinite.field_geometry H _).2
  letI : Smooth (T.obj H).hom := by
    change Smooth (CategoryTheory.Limits.pullback.snd H.hom (GroupFiberNeighborhood.scalarBaseMap (A := k) K))
    infer_instance
  letI : IsReduced (T.obj H).left := by
    letI : Algebra.Smooth K (NaiveOrthogonal.globalRing (T.obj H)) :=
      AffineReducedField.global_smooth (T.obj H)
    letI : _root_.IsReduced (NaiveOrthogonal.globalRing (T.obj H)) :=
      SmoothFieldReduced.reduced (K := K)
    letI : IsReduced (AffineEtaleReduction.affine (A := K) (NaiveOrthogonal.globalRing (T.obj H))).left :=
      inferInstanceAs (IsReduced (Spec (CommRingCat.of (NaiveOrthogonal.globalRing (T.obj H)))))
    exact isReduced_of_isOpenImmersion ((ComponentAffine.globalIso (T.obj H)).hom.left)
  letI : GrpObj (T.obj G) := Functor.grpObjObj
  letI : GrpObj (T.obj H) := Functor.grpObjObj
  letI : IsMonHom (T.map f) := Functor.map.instIsMonHom _ _ _
  have hd := InjectiveFieldCoordinates.field_source_dense f hinj K
  exact ⟨DenseGroupFlatness.flat (T.map f) hd,DenseGroupFlatness.surjective (T.map f) hd⟩

include hinj in
/-- No source Domain/Reduced/Smooth or target-point-lifting premise is used. -/
theorem flat_surjective : Flat f.left ∧ Surjective f.left := by
  letI : IsAffine (AffineEtaleReduction.affine (A := k) B).left :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of B)))
  obtain ⟨hf,hs⟩ := field_flat_surjective B f hinj (AlgebraicClosure k)
  exact ⟨(AffineFieldFlat.scalar_flat_iff f (AlgebraicClosure k)).mp
    ((AffineFieldFlat.field_flat_iff_coordinate f (AlgebraicClosure k)).mp hf),
    FieldPullbackSurjectivity.reflects f (AlgebraicClosure k) hs⟩

include hinj in
theorem coordinates_faithfullyFlat :
    (NaiveOrthogonal.affineOverHomEquiv B G f).toRingHom.FaithfullyFlat :=
  InjectiveFieldCoordinates.faithfullyFlat f (flat_surjective B f hinj).1 (flat_surjective B f hinj).2

include hinj in
theorem gamma_faithfullyFlat : (NaiveOrthogonal.globalPullback f).toRingHom.FaithfullyFlat := by
  letI : IsAffine (AffineEtaleReduction.affine (A := k) B).left :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of B)))
  exact (Flat.flat_and_surjective_iff_faithfullyFlat_of_isAffine f.left).mp (flat_surjective B f hinj)
end LocalDensityMass.InjectiveSmoothTargetGroupFlat
