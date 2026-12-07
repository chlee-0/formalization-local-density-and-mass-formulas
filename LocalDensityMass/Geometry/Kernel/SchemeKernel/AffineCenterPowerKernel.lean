import LocalDensityMass.Foundations.GroupCentres.AffineCenterReduction
import LocalDensityMass.Geometry.Kernel.SchemeKernel.CommutativePowerKernel

/-! The whole central 2-kernel of the given group’s C=(Z_red)⁰.
This constructs the kernel before any assertion about its reduction or dimension. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
namespace LocalDensityMass.AffineCenter
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {κ : Type u} [Field κ] [Fintype κ]
  (G : Over (NaiveOrthogonal.Base (A := κ))) [GrpObj G] [IsAffine G.left] [LocallyOfFiniteType G.hom]

local instance centralPowerGroup : GrpObj (G) :=
  (inferInstance : GrpObj G)
local instance centralPowerCenterGroup : GrpObj (connectedCenterObject G) :=
  connectedCenterGroup G
local instance centralPowerCenterCommutative : IsCommMonObj
    (connectedCenterObject G) := connectedCenter_isCommMonObj G
local instance centralPowerCenterAffine : IsAffine (connectedCenterObject G).left :=
  (connectedCenter_geometry G).1
local instance centralPowerCenterFinite : LocallyOfFiniteType
    (connectedCenterObject G).hom :=
  (connectedCenter_geometry G).2.1

/-- Same C's square morphism; commutativity is proved by inclusion. -/
abbrev centralSquare :=
  CommutativePowerKernel.power (connectedCenterObject G) 2
theorem centralSquare_isMonHom : IsMonHom (centralSquare G) :=
  CommutativePowerKernel.power_isMonHom _ 2

/-- Literal unreduced scheme-theoretic 2-kernel over the base field. -/
abbrev centralTwoKernelObject :=
  CommutativePowerKernel.object (connectedCenterObject G) 2
def centralTwoKernelGroup : GrpObj (centralTwoKernelObject G) :=
  CommutativePowerKernel.groupObject _ 2
local instance centralPowerKernelGroup : GrpObj (centralTwoKernelObject G) :=
  centralTwoKernelGroup G
abbrev centralTwoKernelToCenter :=
  CommutativePowerKernel.inclusion (connectedCenterObject G) 2

theorem centralTwoKernelToCenter_isMonHom :
    IsMonHom (centralTwoKernelToCenter G) :=
  CommutativePowerKernel.inclusion_isMonHom _ 2
theorem centralTwoKernelToCenter_closed :
    IsClosedImmersion (centralTwoKernelToCenter G).left :=
  CommutativePowerKernel.inclusion_closed _ 2

/-- Its inclusion into the given G, not an independently supplied subgroup. -/
def centralTwoKernelInclusion : centralTwoKernelObject G ⟶
    G :=
  centralTwoKernelToCenter G ≫ connectedCenterInclusion G

theorem centralTwoKernelInclusion_isMonHom :
    IsMonHom (centralTwoKernelInclusion G) := by
  letI := centralTwoKernelToCenter_isMonHom G
  letI := connectedCenterInclusion_isMonHom G
  exact CategoryTheory.instIsMonHomComp _ _
theorem centralTwoKernelInclusion_closed :
    IsClosedImmersion (centralTwoKernelInclusion G).left := by
  letI := centralTwoKernelToCenter_closed G
  letI := connectedCenterInclusion_closed G
  change IsClosedImmersion (_ ≫ _)
  infer_instance

theorem centralTwoKernel_geometry :
    IsAffine (centralTwoKernelObject G).left ∧
      LocallyOfFiniteType (centralTwoKernelObject G).hom :=
  CommutativePowerKernel.geometry _ 2

/-- The unit pullback gives a UNIQUE true lift exactly when the entire point squares to one. -/
theorem centralTwoKernel_lift_iff
    (X : Over (NaiveOrthogonal.Base (A := κ))) (p : X ⟶ connectedCenterObject G) :
    (∃! q : X ⟶ centralTwoKernelObject G,
      q ≫ centralTwoKernelToCenter G = p) ↔ p ^ 2 = 1 :=
  CommutativePowerKernel.existsUnique_lift _ 2 X p

theorem centralTwoKernel_isCommMonObj :
    IsCommMonObj (centralTwoKernelObject G) :=
  CommutativePowerKernel.isCommMonObj _ 2

/-- Whole-kernel exponent two on every scheme test, including infinitesimal tests. -/
theorem centralTwoKernel_points_square
    (X : Over (NaiveOrthogonal.Base (A := κ))) (p : X ⟶ centralTwoKernelObject G) :
    p ^ 2 = 1 := CommutativePowerKernel.points_pow _ 2 X p

theorem centralTwoKernel_whole_square :
    (𝟙 (centralTwoKernelObject G)) ^ 2 = 1 :=
  CommutativePowerKernel.whole_power _ 2

/-- Inherited centrality after every further map, with no affine-test restriction. -/
theorem centralTwoKernel_universallyCentral
    (X : Over (NaiveOrthogonal.Base (A := κ))) (p : X ⟶ centralTwoKernelObject G)
    (Y : Over (NaiveOrthogonal.Base (A := κ))) (f : Y ⟶ X)
    (q : Y ⟶ G) :
    Commute (f ≫ (p ≫ centralTwoKernelInclusion G)) q := by
  simpa only [centralTwoKernelInclusion,Category.assoc] using
    connectedCenterInclusion_universallyCentral G X
      (p ≫ centralTwoKernelToCenter G) Y f q

end LocalDensityMass.AffineCenter
