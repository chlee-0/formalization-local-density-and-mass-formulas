import LocalDensityMass.Invariants.AffineCenterPowerExponent
import LocalDensityMass.Foundations.GroupCentres.AffineCenterPositivity
import LocalDensityMass.Geometry.Kernel.IdentityComponent.PowerKernelPositiveDimension
import LocalDensityMass.Foundations.GroupCentres.AffineCenterPowerReduction

noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
namespace LocalDensityMass.AffineCenter
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {κ : Type u} [Field κ] [Fintype κ]
  (G : Over (NaiveOrthogonal.Base (A := κ))) [GrpObj G] [IsAffine G.left] [LocallyOfFiniteType G.hom]
variable [CharP κ 2] [Smooth G.hom] (hG : SchemeLinear.IsUnipotent G)
  [hconn : ConnectedSpace (geometricCoordinateObject G (AlgebraicClosure κ)).left]
include hG hconn

local instance positiveTwoGroup : GrpObj (G) :=
  (inferInstance : GrpObj G)
local instance positiveTwoCenterGroup : GrpObj (connectedCenterObject G) :=
  connectedCenterGroup G
local instance positiveTwoCenterComm : IsCommMonObj (connectedCenterObject G) :=
  connectedCenter_isCommMonObj G
local instance positiveTwoWholeGroup : GrpObj (centralTwoKernelObject G) :=
  centralTwoKernelGroup G
local instance positiveTwoWholeAffine : IsAffine (centralTwoKernelObject G).left :=
  (centralTwoKernel_geometry G).1
local instance positiveTwoWholeFinite : LocallyOfFiniteType (centralTwoKernelObject G).hom :=
  (centralTwoKernel_geometry G).2

local instance positiveTwoCenterAffine : IsAffine (connectedCenterObject G).left :=
  (connectedCenter_geometry G).1
local instance positiveTwoCenterFinite : LocallyOfFiniteType (connectedCenterObject G).hom :=
  (connectedCenter_geometry G).2.1
local instance positiveTwoCenterReduced : IsReduced (connectedCenterObject G).left :=
  (connectedCenter_geometry G).2.2
local instance positiveTwoCenterConnected : ConnectedSpace (connectedCenterObject G).left :=
  connectedCenter_connected G

/-- positive-dimensional central C and common finite exponent force
STRICT positive dimension of its whole square kernel. -/
theorem centralTwoKernel_positive_dimension
    (hU : 0 < topologicalKrullDim (G).left) :
    0 < topologicalKrullDim (centralTwoKernelObject G).left :=
  PowerKernelPositiveDimension.positive (connectedCenterObject G)
    (connectedCenter_positive_dimension_of_smooth G hG (hconn := hconn) hU)
    (center_uniform_whole_twoPower G hG)

/-- The justified reduced identity subgroup is therefore nontrivial
and positive-dimensional. No subgroup-size or exponent certificate is supplied. -/
theorem centralElementary_positive_dimension
    (hU : 0 < topologicalKrullDim (G).left) :
    0 < topologicalKrullDim (centralElementaryObject G).left := by
  rw [centralElementary_dimension G]
  exact centralTwoKernel_positive_dimension G hG (hconn := hconn) hU

local instance positiveTwoElementaryGroup : GrpObj (centralElementaryObject G) :=
  centralElementaryGroup G
local instance positiveTwoElementaryComm : IsCommMonObj (centralElementaryObject G) :=
  centralElementary_isCommMonObj G
local instance positiveTwoElementaryAffine : IsAffine (centralElementaryObject G).left :=
  (centralElementary_geometry G).1
local instance positiveTwoElementaryFinite : LocallyOfFiniteType (centralElementaryObject G).hom :=
  (centralElementary_geometry G).2.1
local instance positiveTwoElementaryReduced : IsReduced (centralElementaryObject G).left :=
  (centralElementary_geometry G).2.2
local instance positiveTwoElementaryConnected : ConnectedSpace (centralElementaryObject G).left :=
  centralElementary_connected G

/-- Scheme-theoretic nontriviality, not merely an unspecified field point. -/
theorem centralElementary_identity_ne_one
    (hU : 0 < topologicalKrullDim (G).left) :
    (𝟙 (centralElementaryObject G)) ≠ 1 := by
  intro h
  exact (ne_of_gt (centralElementary_positive_dimension G hG (hconn := hconn) hU))
    (PowerKernelPositiveDimension.dimension_zero_of_identity _ h)
end LocalDensityMass.AffineCenter
