import LocalDensityMass.Foundations.FlatDescent.AffineFieldFlatness
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.RightInvariantAffineQuotient

/-! Whole Gamma-Spec coordinates for the same invariant projection and
ordinary affine group points, without reducedness or finite type premises. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
namespace LocalDensityMass.AffineGlobalCoordinates
universe u
variable {k : Type u} [Field k]

theorem globalIso_coordinates (E : Over (NaiveOrthogonal.Base (A := k))) [IsAffine E.left] :
    NaiveOrthogonal.affineOverHomEquiv (NaiveOrthogonal.globalRing E) E
      (ComponentAffine.globalIso E).hom = AlgHom.id k (NaiveOrthogonal.globalRing E) := by
  apply AlgHom.ext
  intro a
  have h : NaiveOrthogonal.globalHomEquiv E.left (NaiveOrthogonal.globalRing E)
      (ComponentAffine.globalIso E).hom.left = 𝟙 _ := by
    rw [NaiveOrthogonal.globalHomEquiv_eq]
    change (Scheme.ΓSpecIso _).inv ≫ E.left.toSpecΓ.appTop = 𝟙 _
    rw [Scheme.toSpecΓ_appTop, Iso.inv_hom_id]
  exact congrArg (fun f : NaiveOrthogonal.globalRing E ⟶ NaiveOrthogonal.globalRing E => f a) h

variable {R T : Type u} [CommRing R] [Algebra k R] [CommRing T] [Algebra k T]

theorem coordinates_postcomp {B : Type u} [CommRing B] [Algebra k B]
    (p : AffineEtaleReduction.affine (A := k) T ⟶ AffineEtaleReduction.affine (A := k) R)
    (f : B →ₐ[k] R) : AffineEtaleReduction.coordinates B (p ≫ AffineEtaleReduction.affineMap f) =
      (AffineEtaleReduction.coordinates R p).comp f := by
  rw [← AffineEtaleReduction.affineMap_coordinates R p, ← AffineEtaleReduction.affineMap_comp,
    AffineEtaleReduction.coordinates_affineMap, AffineEtaleReduction.coordinates_affineMap]

theorem point_coordinates {E X : Over (NaiveOrthogonal.Base (A := k))}
    [IsAffine E.left] [IsAffine X.left] (f : X ⟶ E)
    (θ : NaiveOrthogonal.globalRing X →ₐ[k] T) :
    AffineEtaleReduction.coordinates (NaiveOrthogonal.globalRing E)
      (((AffineEtaleReduction.affineMap θ ≫ (ComponentAffine.globalIso X).inv) ≫ f) ≫
        (ComponentAffine.globalIso E).hom) = θ.comp (NaiveOrthogonal.globalPullback f) := by
  simp only [Category.assoc]
  rw [← AffineFieldFlat.coordinate_expression f, ← AffineEtaleReduction.affineMap_comp,
    AffineEtaleReduction.coordinates_affineMap]

theorem universal_coordinates (E : Over (NaiveOrthogonal.Base (A := k))) [IsAffine E.left]
    (θ : NaiveOrthogonal.globalRing E →ₐ[k] T) :
    AffineEtaleReduction.coordinates (NaiveOrthogonal.globalRing E)
      ((AffineEtaleReduction.affineMap θ ≫ (ComponentAffine.globalIso E).inv) ≫
        (ComponentAffine.globalIso E).hom) = θ := by
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, AffineEtaleReduction.coordinates_affineMap]

end LocalDensityMass.AffineGlobalCoordinates
namespace LocalDensityMass.RightInvariantAffine
universe u
variable {k : Type u} [Field k]
attribute [local instance] Over.cartesianMonoidalCategory
variable {G H : Over (NaiveOrthogonal.Base (A := k))} [GrpObj G] [IsAffine G.left] (j : H ⟶ G)

local instance deltaCoordinateGroup : GrpObj
    (AffineEtaleReduction.affine (A := k) (NaiveOrthogonal.globalRing G)) := AffineFieldFlat.coordinateGroup G

def ambientDelta : NaiveOrthogonal.globalRing G →ₐ[k]
    NaiveOrthogonal.globalRing G ⊗[k] NaiveOrthogonal.globalRing G :=
  AffineEtaleReduction.comultiplication (A := k) (NaiveOrthogonal.globalRing G)

/-- The projection is the Spec of B.val after the
canonical base-field Gamma-Spec iso. -/
theorem projection_expression : projection j = (ComponentAffine.globalIso G).hom ≫
    AffineEtaleReduction.affineMap (invariants j).val := by
  apply (NaiveOrthogonal.affineOverHomEquiv (invariants j) G).injective
  rw [projection_coordinates, ComponentAffine.coordinates_spec_comp,
    AffineGlobalCoordinates.globalIso_coordinates, AlgHom.id_comp]

/-- Entire coordinates of the projected product over every receiving algebra. -/
theorem projection_product_coordinates {T : Type u} [CommRing T] [Algebra k T]
    (p q : AffineEtaleReduction.affine (A := k) T ⟶ G) :
    AffineEtaleReduction.coordinates (invariants j) ((p*q) ≫ projection j) =
      (Algebra.TensorProduct.productMap
        (AffineEtaleReduction.coordinates (NaiveOrthogonal.globalRing G) (p ≫ (ComponentAffine.globalIso G).hom))
        (AffineEtaleReduction.coordinates (NaiveOrthogonal.globalRing G) (q ≫ (ComponentAffine.globalIso G).hom))).comp
          ((ambientDelta (G := G)).comp (invariants j).val) := by
  letI : IsMonHom (ComponentAffine.globalIso G).hom := CategoryTheory.isMonHom_ofIso _
  rw [projection_expression, ← Category.assoc, AffineGlobalCoordinates.coordinates_postcomp,
    MonObj.mul_comp, AffineEtaleReduction.coordinates_mul]
  rfl

end LocalDensityMass.RightInvariantAffine
