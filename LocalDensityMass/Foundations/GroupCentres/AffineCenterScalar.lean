import LocalDensityMass.Foundations.GroupCentres.CenterScalarDimension
import LocalDensityMass.Foundations.FlatDescent.FiniteFieldReducedTensorBasic
import LocalDensityMass.Foundations.GroupCentres.AffineCenterGroup
import LocalDensityMass.Foundations.FlatDescent.LeftTensorGroupPoints
import LocalDensityMass.Foundations.GroupCentres.GeometricCenterFactor

/-! Scalar coordinates and the whole centre of an arbitrary affine group.
Geometric detection uses honest reduced finite-type coordinates. The centre
and receiving schemes retain their nilpotents. -/
noncomputable section
open commutatorElement
open CategoryTheory AlgebraicGeometry MonoidalCategory
open scoped TensorProduct CategoryTheory.MonObj
namespace LocalDensityMass.AffineCenter
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {κ : Type u} [Field κ] [Fintype κ]
  (G : Over (NaiveOrthogonal.Base (A := κ))) [GrpObj G] [IsAffine G.left] [LocallyOfFiniteType G.hom] [IsReduced G.left]

local instance geometricCenterGroup : GrpObj (G) :=
  (inferInstance : GrpObj G)
local instance geometricCenterAffine : IsAffine (G).left :=
  inferInstance
local instance geometricCenterCoordinateGroup : GrpObj (AffineEtaleReduction.affine (A := κ)
    (NaiveOrthogonal.globalRing (G))) :=
  AffineFieldFlat.coordinateGroup _
local instance geometricCenterReduced : IsReduced (G).left :=
  (inferInstance : IsReduced G.left)
local instance geometricCenterRingFinite : Algebra.FiniteType κ
    (NaiveOrthogonal.globalRing (G)) :=
  ComponentAffine.globalFiniteType _
variable (K : Type u) [Field K] [Algebra κ K]

/-- Whole left scalar tensor of the same Gamma ring. -/
abbrev geometricCoordinateRing :=
  K ⊗[κ] NaiveOrthogonal.globalRing (G)

def geometricCoordinateObject : Over (NaiveOrthogonal.Base (A := K)) :=
  AffineEtaleReduction.affine (A := K) (geometricCoordinateRing G K)

/-- Group inherited from the categorical scalar pullback. -/
def geometricCoordinateGroup : GrpObj (geometricCoordinateObject G K) :=
  LeftTensorGroup.groupObject (k := κ) (NaiveOrthogonal.globalRing (G)) K
local instance geometricCenterScalarGroup : GrpObj (geometricCoordinateObject G K) :=
  geometricCoordinateGroup G K
local instance geometricCenterLiteralScalarGroup : GrpObj
    (AffineEtaleReduction.affine (A := K) (geometricCoordinateRing G K)) :=
  geometricCoordinateGroup G K

/-- The underlying scalar pullback of the given group, with both Gamma iso maps. -/
def geometricCoordinateIso :
    (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (G) ≅ geometricCoordinateObject G K :=
  ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).mapIso
    (ComponentAffine.globalIso (G))).trans
      (LeftTensorGroup.iso (k := κ) (NaiveOrthogonal.globalRing (G)) K)

local instance geometricCenterPullbackGroup : GrpObj
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (G)) := Functor.grpObjObj
local instance geometricCenterPullbackCoordinateGroup : GrpObj
    (GroupFiberNeighborhood.fiberObject (A := κ)
      (NaiveOrthogonal.globalRing (G)) K) :=
  GroupFiberNeighborhood.fiberGroup (A := κ) _ K

/-- The same scalar identification preserves both categorical group diagrams. -/
theorem geometricCoordinateIso_isMonHom :
    IsMonHom (geometricCoordinateIso G K).hom := by
  let E := G
  let e := ComponentAffine.globalIso E
  let B := Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)
  letI : IsMonHom e.hom := CategoryTheory.isMonHom_ofIso e
  letI : GrpObj (B.obj (AffineEtaleReduction.affine (A := κ) (NaiveOrthogonal.globalRing E))) :=
    Functor.grpObjObj (F := B)
  letI : IsMonHom (B.map e.hom) := Functor.map.instIsMonHom (F := B) _ _ _
  letI : IsMonHom (LeftTensorGroup.iso (k := κ) (NaiveOrthogonal.globalRing E) K).hom :=
    CategoryTheory.isMonHom_ofIso _
  change IsMonHom (B.map e.hom ≫ (LeftTensorGroup.iso (k := κ) (NaiveOrthogonal.globalRing E) K).hom)
  exact CategoryTheory.instIsMonHomComp _ _

/-- Every receiving K-algebra point is the given group point with
both scalar projections, not a replacement group or operation certificate. -/
def geometricCoordinatePoints
    (T : Type u) [CommRing T] [Algebra K T] [Algebra κ T] [IsScalarTower κ K T] :
    (AffineEtaleReduction.affine (A := K) T ⟶ geometricCoordinateObject G K) ≃*
      (AffineEtaleReduction.affine (A := κ) T ⟶ G) := by
  let E := G
  let e := ComponentAffine.globalIso E
  letI : IsMonHom e.hom := CategoryTheory.isMonHom_ofIso e
  letI : IsMonHom e.symm.hom := CategoryTheory.instIsMonHomInvOfHom e
  exact (LeftTensorGroup.points (k := κ) (NaiveOrthogonal.globalRing E) K T).trans
    (ScalarFiber.postIsoPoints e.symm (AffineEtaleReduction.affine (A := κ) T))

/-- Finite-field reducedness supplies the entire scalar ring. -/
theorem geometricCoordinate_reduced :
    IsReduced (geometricCoordinateRing G K) :=
  FiniteFieldReducedTensor.reduced κ K _
local instance geometricCenterScalarReduced : IsReduced (geometricCoordinateRing G K) :=
  geometricCoordinate_reduced G K
local instance geometricCenterScalarFinite : Algebra.FiniteType K
    (geometricCoordinateRing G K) := inferInstance

/-- The whole centre of that scalar group, no radicalization. -/
abbrev geometricCenterObject : Over (NaiveOrthogonal.Base (A := K)) :=
  AffineGroupCenter.object (k := K) (geometricCoordinateRing G K)

variable [IsAlgClosed K]

/-- Geometric second-centrality constructs the commutator centre factor
of the same scalar group. No whole-centre factor/certificate is an input. -/
def geometricCommutatorCenterFactor
    (a : 𝟙_ (Over (NaiveOrthogonal.Base (A := K))) ⟶ geometricCoordinateObject G K)
    (h : ∀ (p q : AffineEtaleReduction.affine (A := K) K ⟶ geometricCoordinateObject G K),
      Commute ⁅p,GroupCommutatorFamily.constant _ a _⁆ q) :
    geometricCoordinateObject G K ⟶ geometricCenterObject G K :=
  GeometricCenterFactor.familyFactor _ a h

theorem geometricCommutatorCenterFactor_comp
    (a : 𝟙_ (Over (NaiveOrthogonal.Base (A := K))) ⟶ geometricCoordinateObject G K)
    (h : ∀ (p q : AffineEtaleReduction.affine (A := K) K ⟶ geometricCoordinateObject G K),
      Commute ⁅p,GroupCommutatorFamily.constant _ a _⁆ q) :
    geometricCommutatorCenterFactor G K a h ≫
      AffineGroupCenter.inclusion (k := K) (geometricCoordinateRing G K) =
        GroupCommutatorFamily.family (geometricCoordinateObject G K) a :=
  GeometricCenterFactor.familyFactor_comp _ a h

/-- The factor is anchored at the whole centre group unit. -/
theorem geometricCommutatorCenterFactor_unit
    (a : 𝟙_ (Over (NaiveOrthogonal.Base (A := K))) ⟶ geometricCoordinateObject G K)
    (h : ∀ (p q : AffineEtaleReduction.affine (A := K) K ⟶ geometricCoordinateObject G K),
      Commute ⁅p,GroupCommutatorFamily.constant _ a _⁆ q) :
    letI := AffineGroupCenter.groupObject (k := K) (geometricCoordinateRing G K)
    η[geometricCoordinateObject G K] ≫
      geometricCommutatorCenterFactor G K a h = 1 :=
  GeometricCenterFactor.familyFactor_unit _ a h

/--  all-scheme centrality,including infinitesimal tests and every further map. -/
theorem geometricCommutator_universallyCentral
    (a : 𝟙_ (Over (NaiveOrthogonal.Base (A := K))) ⟶ geometricCoordinateObject G K)
    (h : ∀ (p q : AffineEtaleReduction.affine (A := K) K ⟶ geometricCoordinateObject G K),
      Commute ⁅p,GroupCommutatorFamily.constant _ a _⁆ q)
    (X Y : Over (NaiveOrthogonal.Base (A := K))) (p : X ⟶ geometricCoordinateObject G K)
    (b : Y ⟶ X) (q : Y ⟶ geometricCoordinateObject G K) :
    Commute (b ≫ (p ≫ GroupCommutatorFamily.family (geometricCoordinateObject G K) a)) q :=
  GeometricCenterFactor.family_universallyCentral _ a h X Y p b q

local instance centreScalarGroup : GrpObj (G) :=
  (inferInstance : GrpObj G)
local instance centreScalarAffine : IsAffine (G).left :=
  inferInstance
local instance centreScalarCoordinateGroup : GrpObj (AffineEtaleReduction.affine (A := κ)
    (NaiveOrthogonal.globalRing (G))) :=
  AffineFieldFlat.coordinateGroup _
local instance centreScalarReduced : IsReduced (G).left :=
  (inferInstance : IsReduced G.left)
local instance centreScalarRingFinite : Algebra.FiniteType κ
    (NaiveOrthogonal.globalRing (G)) :=
  ComponentAffine.globalFiniteType _
variable (K : Type u) [Field K] [Algebra κ K]

local instance centreScalarLiteralGroup : GrpObj
    (AffineEtaleReduction.affine (A := K) (geometricCoordinateRing G K)) :=
  geometricCoordinateGroup G K

/-- Whole residue field centre scalar extension equals the centre of
same scalar group. No reducedness/base-change certificate is received. -/
def centerScalarTensorIso :
    geometricCenterObject G K ≅ AffineEtaleReduction.affine (A := K)
      (K ⊗[κ] AffineGroupCenter.Ring (k := κ)
        (NaiveOrthogonal.globalRing (G))) :=
  CenterScalarBaseChange.tensorSchemeIso (k := κ)
    (NaiveOrthogonal.globalRing (G)) K

def centerScalarIso :
    geometricCenterObject G K ≅
      (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
        (centerObject G) :=
  CenterScalarBaseChange.schemeIso (k := κ)
    (NaiveOrthogonal.globalRing (G)) K

/-- The whole tensor-centre comparison retains its inclusion
into same scalar group coordinate group. -/
theorem centerScalarTensorIso_triangle :
    (centerScalarTensorIso G K).inv ≫
      AffineGroupCenter.inclusion (k := K) (geometricCoordinateRing G K) =
        AffineEtaleReduction.affineMap (CenterScalarBaseChange.extendedQuotient (k := κ)
          (NaiveOrthogonal.globalRing (G)) K) :=
  CenterScalarBaseChange.tensorSchemeIso_inv_triangle (k := κ)
    (NaiveOrthogonal.globalRing (G)) K

/-- The whole centre dimension is unchanged by ANY field extension;
neither whole centre is asserted reduced or smooth. -/
theorem geometricCenter_dimension :
    topologicalKrullDim (geometricCenterObject G K).left =
      topologicalKrullDim (centerObject G).left :=
  (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _).trans
    ((CenterScalarDimension.krullDim (k := κ)
      (NaiveOrthogonal.globalRing (G)) K).trans
        (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _).symm)

end LocalDensityMass.AffineCenter
