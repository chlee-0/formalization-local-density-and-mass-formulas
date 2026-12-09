import LocalDensityMass.Foundations.AffineGeometry.Morphisms.ZeroDimensionalGroup
import LocalDensityMass.Geometry.Smoothening.AffineReducedFieldSmooth
import LocalDensityMass.Geometry.Smoothening.SmoothFieldReduced
import LocalDensityMass.Geometry.Smoothening.GroupSmoothFromNeighborhood

/-! The zero branch for an arbitrary smooth connected affine group over its
field. Reducedness and finite type are derived. No triviality, affine
model, algebraic-closure connectedness or unipotence certificate is supplied. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory
open scoped CategoryTheory.MonObj
namespace LocalDensityMass.SmoothConnectedZeroGroup
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k]
  (G : Over (NaiveOrthogonal.Base (A := k))) [GrpObj G] [IsAffine G.left]
  [Smooth G.hom] [ConnectedSpace G.left]
local instance zeroFinite : LocallyOfFiniteType G.hom := inferInstance
local instance zeroReduced : IsReduced G.left := by
  let R := NaiveOrthogonal.globalRing G
  letI : Algebra.Smooth k R := AffineReducedField.global_smooth G
  letI : _root_.IsReduced R := SmoothFieldReduced.reduced (K := k)
  letI : IsReduced ((Over.forget _).obj (AffineEtaleReduction.affine (A := k) R)) :=
    inferInstanceAs (IsReduced (Spec (CommRingCat.of R)))
  exact isReduced_of_isOpenImmersion ((Over.forget _).mapIso (ComponentAffine.globalIso G)).hom

/-- The whole coordinate algebra is scalar in dimension zero. -/
theorem coordinate_algebraMap_surjective (hd : topologicalKrullDim G.left = 0) :
    Function.Surjective (algebraMap k (NaiveOrthogonal.globalRing G)) :=
  ZeroDimensionalGroup.coordinate_algebraMap_surjective G hd

/-- Every scheme test, including nonreduced and nonaffine tests, sees the unit. -/
theorem point_eq_one (hd : topologicalKrullDim G.left = 0)
    (X : Over (NaiveOrthogonal.Base (A := k))) (p : X ⟶ G) : p = 1 :=
  ZeroDimensionalGroup.point_eq_one G hd X p

theorem identity_eq_one (hd : topologicalKrullDim G.left = 0) :
    (𝟙 G : G ⟶ G) = 1 := point_eq_one G hd G (𝟙 G)

/-- The structure map and group unit are both inverse maps. -/
def unitIso (hd : topologicalKrullDim G.left = 0) :
    G ≅ 𝟙_ (Over (NaiveOrthogonal.Base (A := k))) :=
  ZeroDimensionalGroup.unitIso G hd

theorem unitIso_group (hd : topologicalKrullDim G.left = 0) :
    IsMonHom (unitIso G hd).hom ∧ IsMonHom (unitIso G hd).inv := by
  let e := unitIso G hd
  letI : IsMonHom e.hom := inferInstanceAs (IsMonHom (CartesianMonoidalCategory.toUnit G))
  exact ⟨inferInstance,CategoryTheory.instIsMonHomInvOfHom e⟩

/-- Affine zero-space over the base field, without scalar extension. -/
def affineZeroIso (hd : topologicalKrullDim G.left = 0) :
    G ≅ ZeroDimensionalGroup.affineZero k :=
  ZeroDimensionalGroup.affineZeroIso G hd
end LocalDensityMass.SmoothConnectedZeroGroup
