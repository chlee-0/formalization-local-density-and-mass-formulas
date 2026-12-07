import LocalDensityMass.Geometry.Components.RationalDescent.ComponentGaloisHopfCore

/-! Same invariant target is a group on all algebra and scheme tests.
The entire Hopf equations are constructed by the component group. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.ComponentGalois
attribute [local instance] Over.cartesianMonoidalCategory
variable {k K : Type u} [Field k] [PerfectField k] [Field K] [Algebra k K]
  [IsAlgClosed K] [Algebra.IsAlgebraic k K]
  (E : Over (NaiveOrthogonal.Base (A := k))) [GrpObj E]
  [IsAffine E.left] [LocallyOfFiniteType E.hom]

/-- Point group over every receiving algebra, including zero/nonreduced. -/
def algebraPointGroup (T : Type u) [CommRing T] [Algebra k T] :
    Group (invariantAlgebra (K := K) E →ₐ[k] T) :=
  ComponentAlgebra.groupStructure (delta (K := K) E) (counit (K := K) E) (antipode (K := K) E).toAlgHom
    (delta_counit_left E) (delta_counit_right E) (delta_antipode_left E) (delta_coassoc E)
attribute [local instance] algebraPointGroup

/-- All algebra maps preserve the constructed groups. -/
def algebraPointMap {T U : Type u} [CommRing T] [Algebra k T] [CommRing U] [Algebra k U]
    (φ : T →ₐ[k] U) :
    (invariantAlgebra (K := K) E →ₐ[k] T) →* (invariantAlgebra (K := K) E →ₐ[k] U) where
  toFun f := φ.comp f
  map_one' := ComponentAlgebra.pointOne_postcompose (counit (K := K) E) φ
  map_mul' f g := ComponentAlgebra.pointMul_postcompose (delta (K := K) E) φ f g

/-- Group-valued presheaf on every scheme over k. -/
def pointPresheaf : (Over (NaiveOrthogonal.Base (A := k)))ᵒᵖ ⥤ GrpCat.{u} where
  obj X := GrpCat.of (invariantAlgebra (K := K) E →ₐ[k] NaiveOrthogonal.globalRing X.unop)
  map f := GrpCat.ofHom (algebraPointMap (K := K) E (NaiveOrthogonal.globalPullback f.unop))
  map_id X := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro f
    apply AlgHom.ext
    intro b
    simp [algebraPointMap,NaiveOrthogonal.globalPullback]
  map_comp f g := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro h
    apply AlgHom.ext
    intro b
    change ((g.unop.left ≫ f.unop.left).appTop.hom) (h b) =
      g.unop.left.appTop.hom (f.unop.left.appTop.hom (h b))
    rw [Scheme.Hom.comp_appTop]
    rfl

/-- Gamma-Spec representation. No affine/finite-type restriction on tests. -/
def schemeRepresented : (pointPresheaf (K := K) E ⋙ forget GrpCat).RepresentableBy
    (invariantScheme (K := K) E) where
  homEquiv {X} := NaiveOrthogonal.affineOverHomEquiv (invariantAlgebra (K := K) E) X
  homEquiv_comp f g := NaiveOrthogonal.affineOverHomEquiv_comp (invariantAlgebra (K := K) E) f g

/-- Base-field target group object, on the same old scheme. -/
def targetGroup : GrpObj (invariantScheme (K := K) E) :=
  GrpObj.ofRepresentableBy _ (pointPresheaf (K := K) E) (schemeRepresented (K := K) E)

/-- Every scheme test has the coordinate group, without global Gamma
smoothness, finite type, affineness or reducedness hypotheses. -/
def schemePointsMulEquiv (X : Over (NaiveOrthogonal.Base (A := k))) :
    letI := targetGroup (K := K) E
    (X ⟶ invariantScheme (K := K) E) ≃*
      (invariantAlgebra (K := K) E →ₐ[k] NaiveOrthogonal.globalRing X) := by
  letI := targetGroup (K := K) E
  exact {
    toEquiv := (schemeRepresented (K := K) E).homEquiv
    map_mul' := ((yonedaGrpObjIsoOfRepresentableBy _ (pointPresheaf (K := K) E)
      (schemeRepresented (K := K) E)).hom.app (op X)).hom.map_mul }

/-- Entire source-independent categorical point product retains delta. -/
theorem schemePoints_mul (X : Over (NaiveOrthogonal.Base (A := k))) :
    letI := targetGroup (K := K) E
    ∀ f g : X ⟶ invariantScheme (K := K) E,
      NaiveOrthogonal.affineOverHomEquiv (invariantAlgebra (K := K) E) X (f*g) =
        (Algebra.TensorProduct.productMap
          (NaiveOrthogonal.affineOverHomEquiv (invariantAlgebra (K := K) E) X f)
          (NaiveOrthogonal.affineOverHomEquiv (invariantAlgebra (K := K) E) X g)).comp (delta (K := K) E) := by
  letI := targetGroup (K := K) E
  intro f g
  exact (schemePointsMulEquiv (K := K) E X).map_mul f g

end LocalDensityMass.ComponentGalois
