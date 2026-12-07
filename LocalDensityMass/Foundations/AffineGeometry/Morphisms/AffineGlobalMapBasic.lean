import LocalDensityMass.Foundations.AffineGeometry.Morphisms.AffineGlobalIsoBasic

/-! The exact global coordinate map of an affine scheme morphism and its field tensor map retain the scheme square and reflect flatness. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
namespace LocalDensityMass.AffineFieldFlat
universe u
variable {k : Type u} [Field k]
variable {X Y : Over (NaiveOrthogonal.Base (A := k))} [IsAffine X.left] [IsAffine Y.left]
variable (f : X ⟶ Y)

theorem coordinate_square :
    (ComponentAffine.globalIso X).hom ≫ AffineEtaleReduction.affineMap (NaiveOrthogonal.globalPullback f) =
      f ≫ (ComponentAffine.globalIso Y).hom := by
  apply Over.OverMorphism.ext
  exact Scheme.isoSpec_hom_naturality f.left

theorem coordinate_expression :
    AffineEtaleReduction.affineMap (NaiveOrthogonal.globalPullback f) =
      (ComponentAffine.globalIso X).inv ≫ f ≫ (ComponentAffine.globalIso Y).hom := by
  rw [← coordinate_square,← Category.assoc,Iso.inv_hom_id,Category.id_comp]

theorem coordinate_surjective [Surjective f.left] :
    Surjective (AffineEtaleReduction.affineMap (NaiveOrthogonal.globalPullback f)).left := by
  rw [coordinate_expression]
  change Surjective (_ ≫ _ ≫ _)
  infer_instance

end LocalDensityMass.AffineFieldFlat

namespace LocalDensityMass.ConnectedOpenGroupImage
open AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] [IsAlgClosed k]
def baseIso : affine (A := k) k ≅ 𝟙_ (Over (NaiveOrthogonal.Base (A := k))) :=
  Over.isoMk (Iso.refl (Spec (CommRingCat.of k))) (by
    change 𝟙 (Spec (CommRingCat.of k)) = Spec.map (𝟙 (CommRingCat.of k))
    exact (Spec.map_id _).symm)
end LocalDensityMass.ConnectedOpenGroupImage
