import LocalDensityMass.Foundations.AffineGeometry.Morphisms.AffineGlobalIsoBasic
import LocalDensityMass.Foundations.FlatDescent.AffineFieldFlatness
import LocalDensityMass.Foundations.GroupCentres.AffineGroupCenter

/-! The whole centre of an arbitrary affine group over a field, defined by its
coordinate ideal. The closed inclusion is constructed here; group
structure, reduction, connectedness and positive dimension are separate steps. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace LocalDensityMass.AffineCenter
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {κ : Type u} [Field κ]
  (G : Over (NaiveOrthogonal.Base (A := κ))) [GrpObj G] [IsAffine G.left]

local instance identityCenterGroup : GrpObj (G) :=
  (inferInstance : GrpObj G)
local instance identityCenterAffine : IsAffine (G).left :=
  inferInstance
local instance identityCenterCoordinateGroup : GrpObj
    (AffineEtaleReduction.affine (A := κ)
      (NaiveOrthogonal.globalRing (G))) :=
  AffineFieldFlat.coordinateGroup _

/-- Ideal in the whole Gamma algebra of given group. -/
abbrev centerIdeal := AffineGroupCenter.ideal (k := κ)
  (NaiveOrthogonal.globalRing (G))
/-- Residue field closed centre scheme, without reduction or a model. -/
abbrev centerObject := AffineGroupCenter.object (k := κ)
  (NaiveOrthogonal.globalRing (G))
def centerInclusion : centerObject G ⟶
    G :=
  AffineGroupCenter.inclusion (k := κ) _ ≫
    (ComponentAffine.globalIso (G)).inv

theorem centerInclusion_closed :
    IsClosedImmersion (centerInclusion G).left := by
  letI := AffineGroupCenter.inclusion_closed (k := κ)
    (NaiveOrthogonal.globalRing (G))
  dsimp only [centerInclusion,Over.comp_left]
  infer_instance

/-- Centre inclusion commutes with every point over every
commutative algebra,including zero/nonreduced/nonflat algebras. -/
theorem centerPoint_commute (T : Type u) [CommRing T] [Algebra κ T]
    (p : AffineEtaleReduction.affine (A := κ) T ⟶ centerObject G)
    (q : AffineEtaleReduction.affine (A := κ) T ⟶ G) :
    Commute (p ≫ centerInclusion G) q := by
  let E := G
  let e := ComponentAffine.globalIso E
  letI : IsMonHom e.hom := CategoryTheory.isMonHom_ofIso e
  letI : IsMonHom e.inv := CategoryTheory.instIsMonHomInvOfHom e
  have h := AffineGroupCenter.inclusion_commute (k := κ) p (q ≫ e.hom)
  have hh := congrArg (fun f => f ≫ e.inv) h.eq
  change (p ≫ AffineGroupCenter.inclusion (k := κ) (NaiveOrthogonal.globalRing E) ≫ e.inv) * q =
    q * (p ≫ AffineGroupCenter.inclusion (k := κ) (NaiveOrthogonal.globalRing E) ≫ e.inv)
  simpa only [MonObj.mul_comp,Category.assoc,Iso.hom_inv_id,Category.comp_id] using hh

end LocalDensityMass.AffineCenter
