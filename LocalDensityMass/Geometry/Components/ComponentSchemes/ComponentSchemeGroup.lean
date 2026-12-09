import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentAlgebraPointGroup
import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentCoassociativity

/-! Component-target group represented on all schemes over κ.
Every algebraic group law is supplied by the retained operations. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open scoped TensorProduct CategoryTheory.MonObj CategoryTheory.Obj
namespace LocalDensityMass.BasedLattice
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ)
attribute [local instance] Over.cartesianMonoidalCategory

/-- Genuine coordinate-point group, for every ordinary κ-algebra. -/
def componentAlgebraPointGroup (m : ℕ) (T : Type u) [CommRing T] [Algebra κ T] :
    Group (L.invariantComponentAlgebra D m →ₐ[κ] T) :=
  ComponentAlgebra.groupStructure (L.invariantComponentComultiplication D m)
    (L.invariantComponentCounit D m) (L.invariantComponentInverse D m).toAlgHom
    (L.invariantComponentComultiplication_counit_left D m)
    (L.invariantComponentComultiplication_counit_right D m)
    (L.invariantComponentComultiplication_antipode_left D m)
    (L.invariantComponentComultiplication_coassoc D m)

attribute [local instance] componentAlgebraPointGroup

/-- Point maps preserve the constructed coordinate groups. -/
def componentAlgebraPointsMap (m : ℕ) {T U : Type u}
    [CommRing T] [Algebra κ T] [CommRing U] [Algebra κ U] (φ : T →ₐ[κ] U) :
    letI := L.componentAlgebraPointGroup D m T
    letI := L.componentAlgebraPointGroup D m U
    (L.invariantComponentAlgebra D m →ₐ[κ] T) →*
      (L.invariantComponentAlgebra D m →ₐ[κ] U) := by
  letI := L.componentAlgebraPointGroup D m T
  letI := L.componentAlgebraPointGroup D m U
  exact {
    toFun f := φ.comp f
    map_one' := ComponentAlgebra.pointOne_postcompose (L.invariantComponentCounit D m) φ
    map_mul' f g := ComponentAlgebra.pointMul_postcompose (L.invariantComponentComultiplication D m) φ f g }

/-- Same literal κ-target, without a new geometric model. -/
abbrev componentTargetObject (m : ℕ) : Over (NaiveOrthogonal.Base (A := κ)) :=
  Over.mk (L.invariantComponentProjection D m)

/-- Group-valued presheaf on every scheme over κ. -/
def componentPointPresheaf (m : ℕ) : (Over (NaiveOrthogonal.Base (A := κ)))ᵒᵖ ⥤ GrpCat.{u} where
  obj X := by
    letI := L.componentAlgebraPointGroup D m (NaiveOrthogonal.globalRing X.unop)
    exact GrpCat.of (L.invariantComponentAlgebra D m →ₐ[κ] NaiveOrthogonal.globalRing X.unop)
  map f := GrpCat.ofHom (L.componentAlgebraPointsMap D m (NaiveOrthogonal.globalPullback f.unop))
  map_id X := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro f
    apply AlgHom.ext
    intro b
    simp [componentAlgebraPointsMap, NaiveOrthogonal.globalPullback]
  map_comp f g := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro h
    apply AlgHom.ext
    intro b
    simp [componentAlgebraPointsMap, NaiveOrthogonal.globalPullback]
    rfl

/-- Gamma-Spec representation, without affine or finite-type test restrictions. -/
def componentSchemeRepresented (m : ℕ) :
    (L.componentPointPresheaf D m ⋙ forget GrpCat).RepresentableBy
      (L.componentTargetObject D m) where
  homEquiv {X} := NaiveOrthogonal.affineOverHomEquiv (L.invariantComponentAlgebra D m) X
  homEquiv_comp f g := by
    change NaiveOrthogonal.affineOverHomEquiv (L.invariantComponentAlgebra D m) _ (f ≫ g) =
      (NaiveOrthogonal.globalPullback f).comp
        (NaiveOrthogonal.affineOverHomEquiv (L.invariantComponentAlgebra D m) _ g)
    exact NaiveOrthogonal.affineOverHomEquiv_comp (L.invariantComponentAlgebra D m) f g

/-- GrpObj from the constructed coordinate group and representation. -/
def componentTargetGroup (m : ℕ) : GrpObj (L.componentTargetObject D m) :=
  GrpObj.ofRepresentableBy _ (L.componentPointPresheaf D m)
    (L.componentSchemeRepresented D m)

/-- All scheme points retain the coordinate group operations. -/
def componentSchemePointsMulEquiv (m : ℕ) (X : Over (NaiveOrthogonal.Base (A := κ))) :
    letI := L.componentTargetGroup D m
    letI := L.componentAlgebraPointGroup D m (NaiveOrthogonal.globalRing X)
    (X ⟶ L.componentTargetObject D m) ≃*
      (L.invariantComponentAlgebra D m →ₐ[κ] NaiveOrthogonal.globalRing X) := by
  letI := L.componentTargetGroup D m
  letI := L.componentAlgebraPointGroup D m (NaiveOrthogonal.globalRing X)
  exact {
    toEquiv := (L.componentSchemeRepresented D m).homEquiv
    map_mul' := ((yonedaGrpObjIsoOfRepresentableBy _ (L.componentPointPresheaf D m)
      (L.componentSchemeRepresented D m)).hom.app (op X)).hom.map_mul }

/-- The constructed all-scheme group product has the entire δ coordinates. -/
theorem componentSchemePoints_mul (m : ℕ) (X : Over (NaiveOrthogonal.Base (A := κ))) :
    letI := L.componentTargetGroup D m
    ∀ f g : X ⟶ L.componentTargetObject D m,
      NaiveOrthogonal.affineOverHomEquiv (L.invariantComponentAlgebra D m) X (f * g) =
        (Algebra.TensorProduct.productMap
          (NaiveOrthogonal.affineOverHomEquiv (L.invariantComponentAlgebra D m) X f)
          (NaiveOrthogonal.affineOverHomEquiv (L.invariantComponentAlgebra D m) X g)).comp
            (L.invariantComponentComultiplication D m) := by
  letI := L.componentTargetGroup D m
  intro f g
  exact (L.componentSchemePointsMulEquiv D m X).map_mul f g

end LocalDensityMass.BasedLattice
