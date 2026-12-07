import LocalDensityMass.Foundations.FlatDescent.DenseGroupFlatness
import LocalDensityMass.Foundations.AffineGeometry.Coordinates.InjectiveFieldCoordinates
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.AffineReducedFieldBasic
import LocalDensityMass.Foundations.FlatDescent.FaithfulAffineEqualizer

/-! Dense whole-coordinate images in reduced affine groups of finite type over finite
fields are faithfully flat. The flat open and field reflection are derived. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct
namespace LocalDensityMass.FiniteReducedGroupImage
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] [Fintype k]

/-- Field-pullback affine/finite-type geometry, with the square. -/
theorem field_geometry (E : Over (NaiveOrthogonal.Base (A := k)))
    [IsAffine E.left] [LocallyOfFiniteType E.hom]
    (K : Type u) [Field K] [Algebra k K] :
    let T := Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := k) K)
    IsAffine (T.obj E).left ∧ LocallyOfFiniteType (T.obj E).hom := by
  let e := AffineFieldFlat.fieldIso K E
  letI : Algebra K (NaiveOrthogonal.globalRing E ⊗[k] K) := Algebra.TensorProduct.rightAlgebra
  letI : IsAffine ((Over.forget _).obj (AffineEtaleReduction.affine (A := K)
      (NaiveOrthogonal.globalRing E ⊗[k] K))) := inferInstanceAs (IsAffine (Spec _))
  refine ⟨IsAffine.of_isIso ((Over.forget _).mapIso e).hom,?_⟩
  change LocallyOfFiniteType (CategoryTheory.Limits.pullback.snd E.hom
    (GroupFiberNeighborhood.scalarBaseMap (A := k) K))
  infer_instance

variable {G : Over (NaiveOrthogonal.Base (A := k))} [GrpObj G]
  [IsAffine G.left] [LocallyOfFiniteType G.hom]
  {B : Type u} [CommRing B] [Algebra k B]
  [GrpObj (AffineEtaleReduction.affine (A := k) B)] [Algebra.FiniteType k B] [_root_.IsReduced B]
  (f : G ⟶ AffineEtaleReduction.affine (A := k) B) [IsMonHom f]
  (hf : Function.Injective (NaiveOrthogonal.affineOverHomEquiv B G f))
local instance imageAffine : IsAffine (AffineEtaleReduction.affine (A := k) B).left :=
  inferInstanceAs (IsAffine (Spec _))
local instance imageFinite : LocallyOfFiniteType (AffineEtaleReduction.affine (A := k) B).hom :=
  (FaithfulAffineEqualizer.geometry k B inferInstance).2
local instance imageReduced : IsReduced (AffineEtaleReduction.affine (A := k) B).left :=
  inferInstanceAs (IsReduced (Spec _))

include hf in
/-- Dense scalar image constructs whole flatness and surjectivity over
an algebraic closure. No point-lift premise or flatness certificate. -/
theorem field_flat_surjective (K : Type u) [Field K] [Algebra k K] [IsAlgClosed K] :
    let T := Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := k) K)
    Flat (T.map f).left ∧ Surjective (T.map f).left := by
  let H := AffineEtaleReduction.affine (A := k) B
  letI : IsAffine H.left := inferInstanceAs (IsAffine (Spec _))
  letI : LocallyOfFiniteType H.hom := (FaithfulAffineEqualizer.geometry k B inferInstance).2
  letI : IsReduced H.left := inferInstanceAs (IsReduced (Spec _))
  let T := Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := k) K)
  letI : GrpObj (T.obj G) := Functor.grpObjObj
  letI : GrpObj (T.obj H) := Functor.grpObjObj
  letI : IsMonHom (T.map f) := Functor.map.instIsMonHom _ _ _
  letI : IsAffine (T.obj G).left := (field_geometry G K).1
  letI : IsAffine (T.obj H).left := (field_geometry H K).1
  letI : LocallyOfFiniteType (T.obj G).hom := (field_geometry G K).2
  letI : LocallyOfFiniteType (T.obj H).hom := (field_geometry H K).2
  letI : IsReduced (T.obj H).left := AffineReducedField.field_reduced H K
  have hd := InjectiveFieldCoordinates.field_source_dense f hf K
  exact ⟨DenseGroupFlatness.flat (T.map f) hd,DenseGroupFlatness.surjective (T.map f) hd⟩

include hf in
/-- Faithful field reflection proves the map flat and scheme-surjective. -/
theorem flat_surjective : Flat f.left ∧ Surjective f.left := by
  let K := AlgebraicClosure k
  obtain ⟨hF,hS⟩ := field_flat_surjective f hf K
  exact ⟨(AffineFieldFlat.scalar_flat_iff f K).mp
    ((AffineFieldFlat.field_flat_iff_coordinate f K).mp hF),
      FieldPullbackSurjectivity.reflects f K hS⟩

include hf in
/-- The same entire coefficient map is faithfully flat. -/
theorem coordinates_faithfullyFlat :
    (NaiveOrthogonal.affineOverHomEquiv B G f).toRingHom.FaithfullyFlat :=
  InjectiveFieldCoordinates.faithfullyFlat f (flat_surjective f hf).1 (flat_surjective f hf).2

end LocalDensityMass.FiniteReducedGroupImage
