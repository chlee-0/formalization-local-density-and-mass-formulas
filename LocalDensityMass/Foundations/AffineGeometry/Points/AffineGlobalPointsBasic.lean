import LocalDensityMass.Foundations.AffineGeometry.Coordinates.AffineCoordinateCompositionBasic

/-! Complete Gamma-Spec point/group comparison,independent of the
dilatation comparison tail. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace LocalDensityMass.AffineEtaleReduction
open NaiveOrthogonal
universe u
variable {A : Type u} [CommRing A]
variable (R : Type u) [CommRing R] [Algebra A R]
attribute [local instance] Over.cartesianMonoidalCategory

/-- The Gamma–Spec unit over the given base, without scheme restrictions. -/
def globalUnitOver (X : Over (Base (A := A))) : X ⟶ affine (A := A) (globalRing X) :=
  (affineOverHomEquiv (globalRing X) X).symm (AlgHom.id A (globalRing X))

/-- The supplied affine scheme's points on every scheme are global-section points. -/
def globalPointsEquiv (X : Over (Base (A := A))) :
    (X ⟶ affine (A := A) R) ≃ (affine (A := A) (globalRing X) ⟶ affine (A := A) R) :=
  (affineOverHomEquiv R X).trans (coordinatesEquiv R).symm

/-- The inverse point comparison is precomposition with the unit. -/
theorem globalPointsEquiv_symm_apply (X : Over (Base (A := A)))
    (x : affine (A := A) (globalRing X) ⟶ affine (A := A) R) :
    (globalPointsEquiv R X).symm x = globalUnitOver X ≫ x := by
  apply (affineOverHomEquiv R X).injective
  change (affineOverHomEquiv R X) ((affineOverHomEquiv R X).symm (coordinates R x)) = _
  rw [Equiv.apply_symm_apply]
  conv_rhs => rw [← affineMap_coordinates R x]
  apply AlgHom.ext
  intro r
  change (coordinates R x) r =
    (globalHomEquiv X.left (CommRingCat.of R)
      ((globalUnitOver X).left ≫ Spec.map (CommRingCat.ofHom (coordinates R x).toRingHom))).hom r
  rw [globalHomEquiv_spec_comp]
  have hu : (globalHomEquiv X.left (CommRingCat.of (globalRing X)) (globalUnitOver X).left).hom =
      AlgHom.id A (globalRing X) := by
    exact congrArg AlgHom.toRingHom ((affineOverHomEquiv (globalRing X) X).apply_symm_apply _)
  change (coordinates R x) r =
    (globalHomEquiv X.left (CommRingCat.of (globalRing X)) (globalUnitOver X).left).hom
      ((coordinates R x) r)
  rw [hu]
  rfl

variable [GrpObj (affine (A := A) R)]
/-- This is the exact point-group law of the supplied group on all schemes. -/
def globalPointsMulEquiv (X : Over (Base (A := A))) :
    (X ⟶ affine (A := A) R) ≃* (affine (A := A) (globalRing X) ⟶ affine (A := A) R) where
  toEquiv := globalPointsEquiv R X
  map_mul' x y := by
    apply (globalPointsEquiv R X).symm.injective
    change (globalPointsEquiv R X).symm (globalPointsEquiv R X (x * y)) =
      (globalPointsEquiv R X).symm (globalPointsEquiv R X x * globalPointsEquiv R X y)
    rw [Equiv.symm_apply_apply, globalPointsEquiv_symm_apply, MonObj.comp_mul,
      ← globalPointsEquiv_symm_apply, ← globalPointsEquiv_symm_apply,
      Equiv.symm_apply_apply, Equiv.symm_apply_apply]

end LocalDensityMass.AffineEtaleReduction


namespace LocalDensityMass.AffineEtaleReduction
open NaiveOrthogonal
universe u
variable {A : Type u} [CommRing A] (R : Type u) [CommRing R] [Algebra A R]
attribute [local instance] Over.cartesianMonoidalCategory
variable [GrpObj (affine (A := A) R)]

/-- The group comparison retains every global coefficient. -/
theorem globalPointsMulEquiv_apply (X : Over (Base (A := A))) (p : X ⟶ affine (A := A) R) :
    globalPointsMulEquiv R X p = affineMap (affineOverHomEquiv R X p) := rfl

/-- Pullback on arbitrary schemes is the whole scalar precomposition. -/
theorem globalPointsMulEquiv_natural {X Y : Over (Base (A := A))}
    (f : X ⟶ Y) (p : Y ⟶ affine (A := A) R) :
    globalPointsMulEquiv R X (f ≫ p) =
      pointsMap R (globalPullback f) (globalPointsMulEquiv R Y p) := by
  change affineMap (affineOverHomEquiv R X (f ≫ p)) =
    affineMap (globalPullback f) ≫ affineMap (affineOverHomEquiv R Y p)
  rw [affineOverHomEquiv_comp,affineMap_comp]

/-- Spec postcomposition also preserves the full point comparison. -/
theorem globalPointsMulEquiv_spec_comp {B : Type u} [CommRing B] [Algebra A B]
    [GrpObj (affine (A := A) B)] (X : Over (Base (A := A)))
    (p : X ⟶ affine (A := A) B) (f : R →ₐ[A] B) :
    globalPointsMulEquiv R X (p ≫ affineMap f) =
      globalPointsMulEquiv B X p ≫ affineMap f := by
  change affineMap (affineOverHomEquiv R X (p ≫ affineMap f)) =
    affineMap (affineOverHomEquiv B X p) ≫ affineMap f
  rw [ComponentAffine.coordinates_spec_comp,affineMap_comp]
end LocalDensityMass.AffineEtaleReduction
