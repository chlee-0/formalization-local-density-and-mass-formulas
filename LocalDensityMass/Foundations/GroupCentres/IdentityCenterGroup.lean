import LocalDensityMass.Foundations.GroupCentres.AffineCenterGroup
import LocalDensityMass.Foundations.GroupCentres.IdentityCenter
import LocalDensityMass.Foundations.GroupCentres.AffineGroupCenterGroup

/-! Group and all-scheme universal centrality of the U⁰ centre.
No reducedness,smoothness,positive dimension or central Ga is asserted. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace LocalDensityMass.BasedLattice
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
local instance centerGroupSourceIdentityGroup : GrpObj (L.reducedKernelIdentityObject D m hm) :=
  L.reducedKernelIdentityGroup D m hm
local instance centerGroupSourceIdentityAffine : IsAffine (L.reducedKernelIdentityObject D m hm).left :=
  inferInstanceAs (IsAffine (Spec _))
local instance centerGroupSourceCoordinateGroup : GrpObj
    (AffineEtaleReduction.affine (A := κ)
      (NaiveOrthogonal.globalRing (L.reducedKernelIdentityObject D m hm))) :=
  AffineFieldFlat.coordinateGroup _


/-- Categorical group on the same centre quotient. -/
def latticeIdentityCenterGroup : GrpObj (L.identityCenterObject D m hm) :=
  AffineCenter.centerGroup (L.reducedKernelIdentityObject D m hm)
local instance ownCenterGroup : GrpObj (L.identityCenterObject D m hm) :=
  L.latticeIdentityCenterGroup D m hm

/-- Both categorical diagrams for the source closed inclusion. -/
theorem identityCenterInclusion_isMonHom :
    IsMonHom (L.identityCenterInclusion D m hm) :=
  AffineCenter.centerInclusion_isMonHom (L.reducedKernelIdentityObject D m hm)

/-- The whole centre group is commutative on all schemes. -/
theorem identityCenter_isCommMonObj : IsCommMonObj (L.identityCenterObject D m hm) :=
  AffineCenter.center_isCommMonObj (L.reducedKernelIdentityObject D m hm)

/-- Every point of the centre commutes with every U⁰ point,
including arbitrary nonaffine/nonreduced/nonflat scheme tests. -/
theorem identityCenterSchemePoint_commute (X : Over (NaiveOrthogonal.Base (A := κ)))
    (p : X ⟶ L.identityCenterObject D m hm)
    (q : X ⟶ L.reducedKernelIdentityObject D m hm) :
    Commute (p ≫ L.identityCenterInclusion D m hm) q :=
  AffineCenter.centerSchemePoint_commute (L.reducedKernelIdentityObject D m hm) X p q

/-- Centrality persists after every scheme-test map. -/
theorem identityCenterInclusion_universallyCentral
    (X : Over (NaiveOrthogonal.Base (A := κ))) (p : X ⟶ L.identityCenterObject D m hm)
    (Y : Over (NaiveOrthogonal.Base (A := κ))) (f : Y ⟶ X)
    (q : Y ⟶ L.reducedKernelIdentityObject D m hm) :
    Commute (f ≫ (p ≫ L.identityCenterInclusion D m hm)) q :=
  AffineCenter.centerInclusion_universallyCentral (L.reducedKernelIdentityObject D m hm) X p Y f q

/-- The whole Gamma comparison transports universal centrality to
coordinates,using both inverses of the same source affine isomorphism. -/
theorem identityCenterCoordinates_universallyCentral
    (X : Over (NaiveOrthogonal.Base (A := κ))) (p : X ⟶ L.reducedKernelIdentityObject D m hm)
    (hp : ∀ (Y : Over (NaiveOrthogonal.Base (A := κ))) (f : Y ⟶ X)
      (q : Y ⟶ L.reducedKernelIdentityObject D m hm), Commute (f ≫ p) q)
    (Y : Over (NaiveOrthogonal.Base (A := κ))) (f : Y ⟶ X)
    (q : Y ⟶ AffineEtaleReduction.affine (A := κ)
      (NaiveOrthogonal.globalRing (L.reducedKernelIdentityObject D m hm))) :
    Commute (f ≫ (p ≫ (ComponentAffine.globalIso (L.reducedKernelIdentityObject D m hm)).hom)) q :=
  AffineCenter.centerCoordinates_universallyCentral (L.reducedKernelIdentityObject D m hm) X p hp Y f q

/-- True all-scheme centrality constructs a lift to the same
centre quotient. No ideal/group/Hopf or supplied centre certificate. -/
def identityCenterUniversalLift (X : Over (NaiveOrthogonal.Base (A := κ)))
    (p : X ⟶ L.reducedKernelIdentityObject D m hm)
    (hp : ∀ (Y : Over (NaiveOrthogonal.Base (A := κ))) (f : Y ⟶ X)
      (q : Y ⟶ L.reducedKernelIdentityObject D m hm), Commute (f ≫ p) q) :
    X ⟶ L.identityCenterObject D m hm :=
  AffineCenter.centerUniversalLift (L.reducedKernelIdentityObject D m hm) X p hp

theorem identityCenterUniversalLift_comp (X : Over (NaiveOrthogonal.Base (A := κ)))
    (p : X ⟶ L.reducedKernelIdentityObject D m hm)
    (hp : ∀ (Y : Over (NaiveOrthogonal.Base (A := κ))) (f : Y ⟶ X)
      (q : Y ⟶ L.reducedKernelIdentityObject D m hm), Commute (f ≫ p) q) :
    L.identityCenterUniversalLift D m hm X p hp ≫ L.identityCenterInclusion D m hm = p :=
  AffineCenter.centerUniversalLift_comp (L.reducedKernelIdentityObject D m hm) X p hp

theorem identityCenterUniversalLift_unique (X : Over (NaiveOrthogonal.Base (A := κ)))
    (p : X ⟶ L.reducedKernelIdentityObject D m hm)
    (hp : ∀ (Y : Over (NaiveOrthogonal.Base (A := κ))) (f : Y ⟶ X)
      (q : Y ⟶ L.reducedKernelIdentityObject D m hm), Commute (f ≫ p) q)
    (q : X ⟶ L.identityCenterObject D m hm)
    (hq : q ≫ L.identityCenterInclusion D m hm = p) :
    q = L.identityCenterUniversalLift D m hm X p hp :=
  AffineCenter.centerUniversalLift_unique (L.reducedKernelIdentityObject D m hm) X p hp q hq

end LocalDensityMass.BasedLattice
