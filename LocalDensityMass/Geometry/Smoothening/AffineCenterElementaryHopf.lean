import LocalDensityMass.Foundations.GroupCentres.AffineCenterPowerReduction
import LocalDensityMass.Geometry.Smoothening.AffineHopf

noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
namespace LocalDensityMass.AffineCenter
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {κ : Type u} [Field κ] [Fintype κ] [CharP κ 2]
  (G : Over (NaiveOrthogonal.Base (A := κ))) [GrpObj G] [IsAffine G.left] [LocallyOfFiniteType G.hom]

local instance gammaHopfSourceGroup : GrpObj (centralElementaryObject G) :=
  centralElementaryGroup G
local instance gammaHopfSourceAffine : IsAffine (centralElementaryObject G).left :=
  (centralElementary_geometry G).1

/-- Same base-field Gamma algebra, not a polynomial or Hopf model. -/
abbrev centralElementaryGamma := NaiveOrthogonal.globalRing
  (centralElementaryObject G)
local instance gammaHopfCoordinateGroup : GrpObj (AffineEtaleReduction.affine (A := κ)
    (centralElementaryGamma G)) := AffineFieldFlat.coordinateGroup _

/-- Group/whole Gamma-Spec isomorphism constructs Hopf data. -/
def centralElementaryHopf : HopfAlgebra κ (centralElementaryGamma G) :=
  AffineHopf.hopf _
local instance gammaHopfOwnHopf : HopfAlgebra κ (centralElementaryGamma G) :=
  centralElementaryHopf G

/-- Both group diagrams of both Gamma isomorphism directions. -/
theorem centralElementaryGamma_group_iso :
    IsMonHom (ComponentAffine.globalIso (centralElementaryObject G)).hom ∧
      IsMonHom (ComponentAffine.globalIso (centralElementaryObject G)).inv := by
  letI : IsMonHom (ComponentAffine.globalIso (centralElementaryObject G)).hom :=
    CategoryTheory.isMonHom_ofIso _
  exact ⟨inferInstance,CategoryTheory.instIsMonHomInvOfHom _⟩

theorem centralElementaryGamma_comul :
    Bialgebra.comulAlgHom κ (centralElementaryGamma G) =
      AffineEtaleReduction.comultiplication (A := κ) (centralElementaryGamma G) :=
  AffineHopf.comulAlgHom_eq_comultiplication _
theorem centralElementaryGamma_counit :
    Bialgebra.counitAlgHom κ (centralElementaryGamma G) =
      AffineEtaleReduction.counit (A := κ) (centralElementaryGamma G) :=
  AffineHopf.counitAlgHom_eq_counit _
theorem centralElementaryGamma_antipode :
    HopfAlgebra.antipode κ (A := centralElementaryGamma G) =
      (AffineEtaleReduction.coinverse (A := κ) (centralElementaryGamma G)).toLinearMap :=
  AffineHopf.antipode_eq_coinverse _

theorem centralElementaryGamma_primitive_iff (r : centralElementaryGamma G) :
    Bialgebra.IsPrimitiveElem κ r ↔ AffineEtaleReduction.comultiplication (A := κ)
      (centralElementaryGamma G) r = 1 ⊗ₜ[κ] r + r ⊗ₜ[κ] 1 :=
  AffineHopf.primitive_iff _ r

theorem centralElementaryGamma_primitive_counit
    (r : centralElementaryGamma G) (hr : Bialgebra.IsPrimitiveElem κ r) :
    AffineEtaleReduction.counit (A := κ) (centralElementaryGamma G) r = 0 :=
  AffineHopf.primitive_counit _ r hr

theorem centralElementaryGamma_primitive_coinverse
    (r : centralElementaryGamma G) (hr : Bialgebra.IsPrimitiveElem κ r) :
    AffineEtaleReduction.coinverse (A := κ) (centralElementaryGamma G) r = -r :=
  AffineHopf.primitive_coinverse _ r hr

end LocalDensityMass.AffineCenter
