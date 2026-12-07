import LocalDensityMass.Foundations.AffineGeometry.Morphisms.ReducedAffineGroupAlgebraBasic

noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open scoped TensorProduct CategoryTheory.MonObj CategoryTheory.Obj
universe u
namespace LocalDensityMass.ReducedAffineGroup
open AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] [Fintype k]
variable (R : Type u) [CommRing R] [Algebra k R]
attribute [local instance] ringReduced tensorReduced
variable [GrpObj (affine (A := k) R)]
variable {T U : Type u} [CommRing T] [Algebra k T] [CommRing U] [Algebra k U]
attribute [local instance] algebraPointGroup

def pointPresheaf : (Over (NaiveOrthogonal.Base (A := k)))ᵒᵖ ⥤ GrpCat.{u} where
  obj X := GrpCat.of (Ring R →ₐ[k] NaiveOrthogonal.globalRing X.unop)
  map f := GrpCat.ofHom (algebraPointsMap (k := k) R (NaiveOrthogonal.globalPullback f.unop))
  map_id X := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro f
    ext r
    simp [algebraPointsMap, NaiveOrthogonal.globalPullback]
  map_comp f g := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro h
    ext r
    simp [algebraPointsMap, NaiveOrthogonal.globalPullback] <;> rfl

def schemeRepresented : (pointPresheaf (k := k) R ⋙ forget GrpCat).RepresentableBy (object (k := k) R) where
  homEquiv {X} := NaiveOrthogonal.affineOverHomEquiv (Ring R) X
  homEquiv_comp f g := by
    exact NaiveOrthogonal.affineOverHomEquiv_comp (Ring R) f g

/-- Genuine reduced affine group object, with no restrictions on scheme tests. -/
def groupObject : GrpObj (object (k := k) R) :=
  GrpObj.ofRepresentableBy _ (pointPresheaf (k := k) R) (schemeRepresented (k := k) R)

/-- Every scheme test retains the coordinate group and entire operations. -/
def schemePointsMulEquiv (X : Over (NaiveOrthogonal.Base (A := k))) :
    letI := groupObject (k := k) R
    (X ⟶ object (k := k) R) ≃* (Ring R →ₐ[k] NaiveOrthogonal.globalRing X) := by
  letI := groupObject (k := k) R
  exact { toEquiv := (schemeRepresented (k := k) R).homEquiv
          map_mul' := ((yonedaGrpObjIsoOfRepresentableBy _ (pointPresheaf (k := k) R)
            (schemeRepresented (k := k) R)).hom.app (op X)).hom.map_mul }

/-- Whole coordinate multiplication identifies the categorical product. -/
theorem multiplication_tensor :
    letI := groupObject (k := k) R
    ComponentAffine.tensorComparison (Ring R) ≫ μ[object (k := k) R] = affineMap (reducedComultiplication (k := k) R) := by
  letI := groupObject (k := k) R
  apply ComponentAffine.multiplication_tensor
  intro f g
  exact (schemePointsMulEquiv (k := k) R _).map_mul f g

/-- The constructed categorical counit is the descended counit. -/
theorem extracted_counit :
    letI := groupObject (k := k) R
    counit (A := k) (Ring R) = reducedCounit (k := k) R := by
  letI := groupObject (k := k) R
  have hu : affineMap (reducedCounit (k := k) R) = (1 : affine (A := k) k ⟶ object (k := k) R) := by
    apply (schemePointsMulEquiv (k := k) R (affine (A := k) k)).injective
    rw [map_one]
    change NaiveOrthogonal.affineOverHomEquiv (Ring R) _ (affineMap (reducedCounit (k := k) R)) = _
    have h := ComponentAffine.coordinates_spec_comp (Ring R) k (affine (A := k) k)
      (𝟙 _) (reducedCounit (k := k) R)
    simp only [Category.id_comp] at h
    rw [h]
    apply AlgHom.ext
    intro r
    change (NaiveOrthogonal.affineOverHomEquiv k (affine (A := k) k) (𝟙 _))
      (reducedCounit (k := k) R r) = algebraMap k _ (reducedCounit (k := k) R r)
    exact (NaiveOrthogonal.affineOverHomEquiv k (affine (A := k) k) (𝟙 _)).commutes _
  change coordinates (Ring R) (1 : affine (A := k) k ⟶ object (k := k) R) = _
  rw [← hu, coordinates_affineMap]

/-- The constructed categorical product is the literal descended comultiplication. -/
theorem extracted_comultiplication :
    letI := groupObject (k := k) R
    comultiplication (A := k) (Ring R) = reducedComultiplication (k := k) R := by
  letI := groupObject (k := k) R
  have h := (ComponentAffine.extracted_comultiplication (B := Ring R)).symm.trans
    (multiplication_tensor (k := k) R)
  have hc := congrArg (coordinates (Ring R)) h
  simpa only [coordinates_affineMap] using hc

/-- Literal scheme inclusion of the reduction. -/
def inclusion : object (k := k) R ⟶ affine (A := k) R := affineMap (quotient (k := k) R)

/-- Both categorical unit and product diagrams are derived from entire old
coordinate equations. This is a subgroup-scheme inclusion. -/
theorem inclusion_isMonHom :
    letI := groupObject (k := k) R
    IsMonHom (inclusion (k := k) R) := by
  letI := groupObject (k := k) R
  apply ComponentAffine.isMonHom_from_coordinates (quotient (k := k) R)
    (counit (A := k) R) (comultiplication (A := k) R)
    (ComponentAffine.extracted_counit) (ComponentAffine.extracted_comultiplication)
  · rw [extracted_counit, reducedCounit_comp]
  · rw [extracted_comultiplication, reducedComultiplication_comp]

/-- The literal inclusion retains the true inverse diagram. -/
theorem inclusion_inv :
    letI := groupObject (k := k) R
    GrpObj.inv ≫ inclusion (k := k) R = inclusion (k := k) R ≫ GrpObj.inv := by
  letI := groupObject (k := k) R
  letI := inclusion_isMonHom (k := k) R
  exact GrpObj.inv_hom (inclusion (k := k) R)

omit [Fintype k] [GrpObj (affine (A := k) R)] in
/-- The reduction inclusion is genuinely Mono over Spec k. -/
theorem inclusion_mono : Mono (inclusion (k := k) R) := by
  constructor
  intro X f g h
  apply (NaiveOrthogonal.affineOverHomEquiv (Ring R) X).injective
  apply Ideal.Quotient.algHom_ext
  have hc := congrArg (NaiveOrthogonal.affineOverHomEquiv R X) h
  change NaiveOrthogonal.affineOverHomEquiv R X
      (f ≫ affineMap (quotient (k := k) R)) =
    NaiveOrthogonal.affineOverHomEquiv R X (g ≫ affineMap (quotient (k := k) R)) at hc
  rw [ComponentAffine.coordinates_spec_comp, ComponentAffine.coordinates_spec_comp] at hc
  exact hc

end LocalDensityMass.ReducedAffineGroup

namespace LocalDensityMass.ReducedAffineGroup
open MonoidalCategory
universe v
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {G H K : C} [MonObj G] [MonObj H] [MonObj K]

/-- A monoid inclusion reflects both operation diagrams. The composite
hom assumption is explicit. No hom statement about the source is postulated. -/
theorem isMonHom_of_mono_comp (f : G ⟶ H) (g : H ⟶ K)
    [Mono g] [IsMonHom g] [IsMonHom (f ≫ g)] : IsMonHom f := by
  constructor
  · apply (cancel_mono g).mp
    simpa only [Category.assoc] using
      (IsMonHom.one_hom (f ≫ g)).trans (IsMonHom.one_hom g).symm
  · apply (cancel_mono g).mp
    simp only [Category.assoc, IsMonHom.mul_hom]
    rw [← Category.assoc, tensorHom_comp_tensorHom]
end LocalDensityMass.ReducedAffineGroup
