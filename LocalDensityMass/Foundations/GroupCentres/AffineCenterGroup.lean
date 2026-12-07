import LocalDensityMass.Foundations.GroupCentres.AffineCenter
import LocalDensityMass.Foundations.GroupCentres.AffineGroupCenterGroup

/-! Group and all-scheme universal centrality of the given group centre.
No reducedness,smoothness,positive dimension or central Ga is asserted. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace LocalDensityMass.AffineCenter
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {κ : Type u} [Field κ]
  (G : Over (NaiveOrthogonal.Base (A := κ))) [GrpObj G] [IsAffine G.left]

local instance centerGroupSourceIdentityGroup : GrpObj (G) :=
  (inferInstance : GrpObj G)
local instance centerGroupSourceIdentityAffine : IsAffine (G).left :=
  inferInstance
local instance centerGroupSourceCoordinateGroup : GrpObj
    (AffineEtaleReduction.affine (A := κ)
      (NaiveOrthogonal.globalRing (G))) :=
  AffineFieldFlat.coordinateGroup _


/-- Categorical group on the same centre quotient. -/
def centerGroup : GrpObj (centerObject G) :=
  AffineGroupCenter.groupObject (k := κ)
    (NaiveOrthogonal.globalRing (G))
local instance ownCenterGroup : GrpObj (centerObject G) :=
  centerGroup G

/-- Both categorical diagrams for the given source closed inclusion. -/
theorem centerInclusion_isMonHom :
    IsMonHom (centerInclusion G) := by
  let E := G
  let e := ComponentAffine.globalIso E
  letI : IsMonHom e.hom := CategoryTheory.isMonHom_ofIso e
  letI : IsMonHom e.inv := CategoryTheory.instIsMonHomInvOfHom e
  letI : IsMonHom (AffineGroupCenter.inclusion (k := κ) (NaiveOrthogonal.globalRing E)) :=
    AffineGroupCenter.inclusion_isMonHom (k := κ) (NaiveOrthogonal.globalRing E)
  change IsMonHom (AffineGroupCenter.inclusion (k := κ) (NaiveOrthogonal.globalRing E) ≫ e.inv)
  exact CategoryTheory.instIsMonHomComp
    (AffineGroupCenter.inclusion (k := κ) (NaiveOrthogonal.globalRing E)) e.inv

/-- The whole centre group is commutative on all schemes. -/
theorem center_isCommMonObj : IsCommMonObj (centerObject G) :=
  AffineGroupCenter.group_isCommMonObj (k := κ)
    (NaiveOrthogonal.globalRing (G))

/-- Every point of the centre commutes with every given group point,
including arbitrary nonaffine/nonreduced/nonflat scheme tests. -/
theorem centerSchemePoint_commute (X : Over (NaiveOrthogonal.Base (A := κ)))
    (p : X ⟶ centerObject G)
    (q : X ⟶ G) :
    Commute (p ≫ centerInclusion G) q := by
  let E := G
  let e := ComponentAffine.globalIso E
  letI : IsMonHom e.hom := CategoryTheory.isMonHom_ofIso e
  letI : IsMonHom e.inv := CategoryTheory.instIsMonHomInvOfHom e
  have h := AffineGroupCenter.schemePoints_commute (k := κ) (NaiveOrthogonal.globalRing E) X p (q ≫ e.hom)
  have hh := congrArg (fun f => f ≫ e.inv) h.eq
  change (p ≫ AffineGroupCenter.inclusion (k := κ) (NaiveOrthogonal.globalRing E) ≫ e.inv) * q =
    q * (p ≫ AffineGroupCenter.inclusion (k := κ) (NaiveOrthogonal.globalRing E) ≫ e.inv)
  simpa only [MonObj.mul_comp,Category.assoc,Iso.hom_inv_id,Category.comp_id] using hh

/-- Centrality persists after every scheme-test map. -/
theorem centerInclusion_universallyCentral
    (X : Over (NaiveOrthogonal.Base (A := κ))) (p : X ⟶ centerObject G)
    (Y : Over (NaiveOrthogonal.Base (A := κ))) (f : Y ⟶ X)
    (q : Y ⟶ G) :
    Commute (f ≫ (p ≫ centerInclusion G)) q := by
  simpa only [Category.assoc] using centerSchemePoint_commute G Y (f ≫ p) q

/-- The whole Gamma comparison transports universal centrality to
coordinates,using both inverses of the same source affine isomorphism. -/
theorem centerCoordinates_universallyCentral
    (X : Over (NaiveOrthogonal.Base (A := κ))) (p : X ⟶ G)
    (hp : ∀ (Y : Over (NaiveOrthogonal.Base (A := κ))) (f : Y ⟶ X)
      (q : Y ⟶ G), Commute (f ≫ p) q)
    (Y : Over (NaiveOrthogonal.Base (A := κ))) (f : Y ⟶ X)
    (q : Y ⟶ AffineEtaleReduction.affine (A := κ)
      (NaiveOrthogonal.globalRing (G))) :
    Commute (f ≫ (p ≫ (ComponentAffine.globalIso (G)).hom)) q := by
  let E := G
  let e := ComponentAffine.globalIso E
  letI : IsMonHom e.hom := CategoryTheory.isMonHom_ofIso e
  letI : IsMonHom e.inv := CategoryTheory.instIsMonHomInvOfHom e
  have h := congrArg (fun z => z ≫ e.hom) (hp Y f (q ≫ e.inv)).eq
  change (f ≫ (p ≫ e.hom))*q = q*(f ≫ (p ≫ e.hom))
  simpa only [MonObj.mul_comp,Category.assoc,Iso.inv_hom_id,Category.comp_id] using h

/-- True all-scheme centrality constructs a lift to the given
centre quotient. No ideal/group/Hopf or supplied centre certificate. -/
def centerUniversalLift (X : Over (NaiveOrthogonal.Base (A := κ)))
    (p : X ⟶ G)
    (hp : ∀ (Y : Over (NaiveOrthogonal.Base (A := κ))) (f : Y ⟶ X)
      (q : Y ⟶ G), Commute (f ≫ p) q) :
    X ⟶ centerObject G :=
  AffineGroupCenter.universalLift (k := κ)
    (NaiveOrthogonal.globalRing (G)) X
    (p ≫ (ComponentAffine.globalIso (G)).hom)
    (centerCoordinates_universallyCentral G X p hp)

theorem centerUniversalLift_comp (X : Over (NaiveOrthogonal.Base (A := κ)))
    (p : X ⟶ G)
    (hp : ∀ (Y : Over (NaiveOrthogonal.Base (A := κ))) (f : Y ⟶ X)
      (q : Y ⟶ G), Commute (f ≫ p) q) :
    centerUniversalLift G X p hp ≫ centerInclusion G = p := by
  let E := G
  let e := ComponentAffine.globalIso E
  change AffineGroupCenter.universalLift (k := κ) (NaiveOrthogonal.globalRing E) X
    (p ≫ e.hom) _ ≫ (AffineGroupCenter.inclusion (k := κ) (NaiveOrthogonal.globalRing E) ≫ e.inv) = p
  rw [← Category.assoc,AffineGroupCenter.universalLift_comp,Category.assoc,Iso.hom_inv_id,Category.comp_id]

theorem centerUniversalLift_unique (X : Over (NaiveOrthogonal.Base (A := κ)))
    (p : X ⟶ G)
    (hp : ∀ (Y : Over (NaiveOrthogonal.Base (A := κ))) (f : Y ⟶ X)
      (q : Y ⟶ G), Commute (f ≫ p) q)
    (q : X ⟶ centerObject G)
    (hq : q ≫ centerInclusion G = p) :
    q = centerUniversalLift G X p hp := by
  letI := centerInclusion_closed G
  letI : Mono (centerInclusion G).left := inferInstance
  letI : Mono (centerInclusion G) := Over.mono_of_mono_left _
  apply (cancel_mono (centerInclusion G)).mp
  rw [hq,centerUniversalLift_comp]

end LocalDensityMass.AffineCenter
