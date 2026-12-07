import LocalDensityMass.Foundations.GroupCentres.AffineCenterPowerReduction
import LocalDensityMass.Geometry.Smoothening.AffineCenterElementaryHopf
import LocalDensityMass.Foundations.HopfAlgebras.AffinePrimitiveAdditiveMap

noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
namespace LocalDensityMass.AffineCenter
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {κ : Type u} [Field κ] [Fintype κ] [CharP κ 2]
  (G : Over (NaiveOrthogonal.Base (A := κ))) [GrpObj G] [IsAffine G.left] [LocallyOfFiniteType G.hom]

local instance primitiveSourceGroup : GrpObj (centralElementaryObject G) :=
  centralElementaryGroup G
local instance primitiveSourceAffine : IsAffine (centralElementaryObject G).left :=
  (centralElementary_geometry G).1

local instance primitiveCoordinateGroup : GrpObj (AffineEtaleReduction.affine (A := κ)
    (centralElementaryGamma G)) := AffineFieldFlat.coordinateGroup _
local instance primitiveSourceHopf : HopfAlgebra κ (centralElementaryGamma G) :=
  centralElementaryHopf G
local instance primitiveSourceGa : GrpObj (AdditiveGroupScheme.object κ) := AdditiveGroupScheme.groupObject κ

/-- Constructed E to Ga map, retaining both directions of Gamma isomorphism. -/
def centralPrimitiveMap (r : centralElementaryGamma G) :
    centralElementaryObject G ⟶ AdditiveGroupScheme.object κ :=
  (ComponentAffine.globalIso (centralElementaryObject G)).hom ≫
    AffinePrimitiveAdditiveMap.map (k := κ) _ r

theorem centralPrimitiveMap_isMonHom
    (r : centralElementaryGamma G) (hr : Bialgebra.IsPrimitiveElem κ r) :
    IsMonHom (centralPrimitiveMap G r) := by
  letI := (centralElementaryGamma_group_iso G).1
  letI := AffinePrimitiveAdditiveMap.primitive_isMonHom (k := κ) _ r hr
  change IsMonHom (_ ≫ AffinePrimitiveAdditiveMap.map (k := κ) _ r)
  infer_instance

theorem centralPrimitiveMap_value
    (r : centralElementaryGamma G)
    (X : Over (NaiveOrthogonal.Base (A := κ)))
    (p : X ⟶ centralElementaryObject G) :
    (AdditiveGroupScheme.schemePointsMulEquiv κ X
      (p ≫ centralPrimitiveMap G r)).toAdd =
      (NaiveOrthogonal.affineOverHomEquiv (centralElementaryGamma G) X
        (p ≫ (ComponentAffine.globalIso (centralElementaryObject G)).hom)) r := by
  change (AdditiveGroupScheme.schemePointsMulEquiv κ X (p ≫ _ ≫ _)).toAdd = _
  rw [← Category.assoc]
  exact AffinePrimitiveAdditiveMap.point_value _ r X _

theorem centralPrimitiveMap_injective :
    Function.Injective (centralPrimitiveMap G) := by
  intro r s h
  apply AffinePrimitiveAdditiveMap.map_injective (k := κ) _
  exact (cancel_epi (ComponentAffine.globalIso (centralElementaryObject G)).hom).mp h

/-- Source Gamma isomorphism transports all categorical group morphisms. -/
def centralCharactersGammaEquiv :
    {f : centralElementaryObject G ⟶ AdditiveGroupScheme.object κ // IsMonHom f} ≃
    {f : AffineEtaleReduction.affine (A := κ) (centralElementaryGamma G) ⟶
      AdditiveGroupScheme.object κ // IsMonHom f} := by
  let e := ComponentAffine.globalIso (centralElementaryObject G)
  letI : IsMonHom e.hom := (centralElementaryGamma_group_iso G).1
  letI : IsMonHom e.inv := (centralElementaryGamma_group_iso G).2
  exact {
    toFun := fun f => ⟨e.inv ≫ f.1,by letI := f.2; infer_instance⟩
    invFun := fun f => ⟨e.hom ≫ f.1,by letI := f.2; infer_instance⟩
    left_inv := fun f => Subtype.ext (by simp only [← Category.assoc,Iso.hom_inv_id,Category.id_comp])
    right_inv := fun f => Subtype.ext (by simp only [← Category.assoc,Iso.inv_hom_id,Category.id_comp]) }

/-- Primitive coordinates correspond to all constructed E group maps TO Ga.
No nonzero primitive, classification, Ga-to-E map or subgroup is supplied. -/
def centralPrimitiveCharactersEquiv :
    {r : centralElementaryGamma G // Bialgebra.IsPrimitiveElem κ r} ≃
    {f : centralElementaryObject G ⟶ AdditiveGroupScheme.object κ // IsMonHom f} :=
  (AffinePrimitiveAdditiveMap.charactersEquiv (k := κ) _).trans
    (centralCharactersGammaEquiv G).symm

end LocalDensityMass.AffineCenter
