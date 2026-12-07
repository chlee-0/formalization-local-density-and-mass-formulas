import LocalDensityMass.Geometry.Smoothening.AffineHopf
import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentAffineGroupMorphismBasic
import Mathlib.AlgebraicGeometry.Group.Affine

/-! Relative spectrum recovers the unit and multiplication of the affine group from its Hopf algebra. -/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory
open scoped CategoryTheory.MonObj TensorProduct

namespace LocalDensityMass.Manuscript.Section05

open AffineEtaleReduction

universe u

attribute [local instance] Over.cartesianMonoidalCategory

variable {A : Type u} [CommRing A] (R : Type u) [CommRing R] [Algebra A R]
  [originalGroup : GrpObj (affine (A := A) R)]

abbrev centerCoordinateHopf : CommHopfAlgCat.{u} A :=
  letI := AffineHopf.hopf (k := A) R
  CommHopfAlgCat.of A R

private abbrev nativeSpectrum :=
  (hopfSpec (CommRingCat.of A)).obj (op (centerCoordinateHopf R))

private abbrev nativeSpecGroup : GrpObj (affine (A := A) R) :=
  (nativeSpectrum R).grp

private theorem nativeSpec_counit :
    (@MonObj.one _ _ _ (affine (A := A) R) (nativeSpecGroup R).toMonObj).left =
      Spec.map (CommRingCat.ofHom (AffineEtaleReduction.counit (A := A) R).toRingHom) := by
  have hε := AffineHopf.counitAlgHom_eq_counit (k := A) R
  letI nativeHopf := AffineHopf.hopf (k := A) R
  change Spec.map (CommRingCat.ofHom (Bialgebra.counitAlgHom A R).toRingHom) = _
  exact congrArg (fun f : R →ₐ[A] A => Spec.map (CommRingCat.ofHom f.toRingHom)) hε

private theorem nativeSpec_comul :
    ComponentAffine.tensorComparison R ≫
      (@MonObj.mul _ _ _ (affine (A := A) R) (nativeSpecGroup R).toMonObj) =
    affineMap (AffineEtaleReduction.comultiplication (A := A) R) := by
  have hδ := AffineHopf.comulAlgHom_eq_comultiplication (k := A) R
  letI nativeHopf := AffineHopf.hopf (k := A) R
  apply Over.OverMorphism.ext
  change (pullbackSpecIso A R R).inv ≫ (pullbackSpecIso A R R).hom ≫
    Spec.map (CommRingCat.ofHom (Bialgebra.comulAlgHom A R).toRingHom) = _
  rw [Iso.inv_hom_id_assoc]
  exact congrArg (fun f : R →ₐ[A] R ⊗[A] R => Spec.map (CommRingCat.ofHom f.toRingHom)) hδ

private theorem nativeSpec_isMonHom :
    @IsMonHom _ _ _ (affine (A := A) R) (affine (A := A) R)
      originalGroup.toMonObj (nativeSpecGroup R).toMonObj (𝟙 _) := by
  refine @IsMonHom.mk _ _ _ (affine (A := A) R) (affine (A := A) R)
    originalGroup.toMonObj (nativeSpecGroup R).toMonObj (𝟙 _) ?_ ?_
  · change (@MonObj.one _ _ _ (affine (A := A) R) originalGroup.toMonObj) ≫ 𝟙 _ =
      @MonObj.one _ _ _ (affine (A := A) R) (nativeSpecGroup R).toMonObj
    rw [Category.comp_id]
    apply Over.OverMorphism.ext
    exact (ComponentAffine.extracted_counit (k := A) (B := R)).trans
      (nativeSpec_counit R).symm
  · change (@MonObj.mul _ _ _ (affine (A := A) R) originalGroup.toMonObj) ≫ 𝟙 _ =
      (𝟙 _ ⊗ₘ 𝟙 _) ≫ @MonObj.mul _ _ _ (affine (A := A) R) (nativeSpecGroup R).toMonObj
    rw [Category.comp_id, MonoidalCategory.id_tensorHom_id, Category.id_comp]
    apply Over.OverMorphism.ext
    apply (cancel_epi (pullbackSpecIso A R R).inv).mp
    exact congrArg (fun f => f.left)
      ((ComponentAffine.extracted_comultiplication (k := A) (B := R)).trans
        (nativeSpec_comul R).symm)

/-- The Hopf spectrum of the group has its affine presentation. -/
def groupIso :
    Grp.mk (affine (A := A) R) ≅ (hopfSpec (CommRingCat.of A)).obj (op (centerCoordinateHopf R)) :=
  @Grp.mkIso' _ _ _ _ _ (Iso.refl _) originalGroup (nativeSpecGroup R) (nativeSpec_isMonHom R)

end LocalDensityMass.Manuscript.Section05
