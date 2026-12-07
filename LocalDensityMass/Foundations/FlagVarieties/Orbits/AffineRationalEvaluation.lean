import LocalDensityMass.Foundations.AffineGeometry.Morphisms.AffineGlobalIsoBasic

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology TopologicalSpace
  MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
universe u

namespace LocalDensityMass.AffineRationalFibre
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k]

/-- Regard a point over the identity as a point over an equal base endomorphism. -/
private def pointOverEndomorphism {C : Type*} [Category C] {S : C} {Y : Over S}
    (b : Over.mk (𝟙 S) ⟶ Y) (g : S ⟶ S) (hg : 𝟙 S = g) : Over.mk g ⟶ Y :=
  Over.homMk b.left (b.w.trans hg)

private theorem affine_self_hom :
    (AffineEtaleReduction.affine (A := k) k).hom = 𝟙 (NaiveOrthogonal.Base (A := k)) := by
  change Spec.map (CommRingCat.ofHom (algebraMap k k)) = 𝟙 _
  rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]

variable (X : Over (NaiveOrthogonal.Base (A := k))) [IsAffine X.left]
  (a : 𝟙_ (Over (NaiveOrthogonal.Base (A := k))) ⟶ X)

/-- The actual rational point in the standard affine scalar convention. -/
def point : AffineEtaleReduction.affine (A := k) k ⟶ X :=
  pointOverEndomorphism a (AffineEtaleReduction.affine (A := k) k).hom
    (affine_self_hom (k := k)).symm

/-- Evaluation at the specified actual point, with no group structure on X. -/
def evaluation : NaiveOrthogonal.globalRing X →ₐ[k] k :=
  AffineEtaleReduction.coordinates (NaiveOrthogonal.globalRing X) (point X a ≫ (ComponentAffine.globalIso X).hom)

/-- The entire evaluation spectrum is the original point in native coordinates. -/
theorem evaluation_spec : Spec.map (CommRingCat.ofHom (evaluation X a).toRingHom) =
    a.left ≫ X.left.isoSpec.hom :=
  congrArg (fun z => z.left) (AffineEtaleReduction.affineMap_coordinates (NaiveOrthogonal.globalRing X)
    (point X a ≫ (ComponentAffine.globalIso X).hom))

end LocalDensityMass.AffineRationalFibre
