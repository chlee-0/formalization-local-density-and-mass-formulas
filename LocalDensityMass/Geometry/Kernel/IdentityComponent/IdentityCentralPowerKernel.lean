import LocalDensityMass.Geometry.Kernel.SchemeKernel.AffineCenterPowerKernel
import LocalDensityMass.Foundations.GroupCentres.IdentityCenterUnipotence
import LocalDensityMass.Geometry.Kernel.SchemeKernel.CommutativePowerKernel

/-! The whole central 2-kernel of the same base-field C=(Z_red)⁰.
This constructs the kernel before any assertion about its reduction or dimension. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
namespace LocalDensityMass.BasedLattice
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
local instance elementaryKernelAmbientAffine : IsAffine (L.reducedKernelIdentityObject D m hm).left :=
  inferInstanceAs (IsAffine (Spec _))
local instance elementaryKernelAmbientFinite : LocallyOfFiniteType (L.reducedKernelIdentityObject D m hm).hom := by
  letI := (L.residualReducedKernel_geometry D m hm).2.1
  letI := L.reducedKernelIdentityInclusion_closed D m hm
  rw [← (L.reducedKernelIdentityInclusion D m hm).w]
  infer_instance

local instance centralPowerGroup : GrpObj (L.reducedKernelIdentityObject D m hm) :=
  L.reducedKernelIdentityGroup D m hm
local instance centralPowerCenterGroup : GrpObj (L.identityConnectedCenterObject D m hm) :=
  L.identityConnectedCenterGroup D m hm
local instance centralPowerCenterCommutative : IsCommMonObj
    (L.identityConnectedCenterObject D m hm) := L.identityConnectedCenter_isCommMonObj D m hm
local instance centralPowerCenterAffine : IsAffine (L.identityConnectedCenterObject D m hm).left :=
  (L.identityConnectedCenter_geometry D m hm).1
local instance centralPowerCenterFinite : LocallyOfFiniteType
    (L.identityConnectedCenterObject D m hm).hom :=
  (L.identityConnectedCenter_geometry D m hm).2.1

/-- Same C's square morphism; commutativity is proved by inclusion. -/
abbrev identityCentralSquare :=
  CommutativePowerKernel.power (L.identityConnectedCenterObject D m hm) 2
theorem identityCentralSquare_isMonHom : IsMonHom (L.identityCentralSquare D m hm) :=
  AffineCenter.centralSquare_isMonHom (L.reducedKernelIdentityObject D m hm)

/-- Unreduced scheme-theoretic 2-kernel over residue field. -/
abbrev identityCentralTwoKernelObject :=
  CommutativePowerKernel.object (L.identityConnectedCenterObject D m hm) 2
def identityCentralTwoKernelGroup : GrpObj (L.identityCentralTwoKernelObject D m hm) :=
  AffineCenter.centralTwoKernelGroup (L.reducedKernelIdentityObject D m hm)
local instance centralPowerKernelGroup : GrpObj (L.identityCentralTwoKernelObject D m hm) :=
  L.identityCentralTwoKernelGroup D m hm
abbrev identityCentralTwoKernelToCenter :=
  CommutativePowerKernel.inclusion (L.identityConnectedCenterObject D m hm) 2

theorem identityCentralTwoKernelToCenter_isMonHom :
    IsMonHom (L.identityCentralTwoKernelToCenter D m hm) :=
  AffineCenter.centralTwoKernelToCenter_isMonHom (L.reducedKernelIdentityObject D m hm)
theorem identityCentralTwoKernelToCenter_closed :
    IsClosedImmersion (L.identityCentralTwoKernelToCenter D m hm).left :=
  AffineCenter.centralTwoKernelToCenter_closed (L.reducedKernelIdentityObject D m hm)

/-- Its inclusion into same U⁰, not an independently supplied subgroup. -/
def identityCentralTwoKernelInclusion : L.identityCentralTwoKernelObject D m hm ⟶
    L.reducedKernelIdentityObject D m hm :=
  AffineCenter.centralTwoKernelInclusion (L.reducedKernelIdentityObject D m hm)

theorem identityCentralTwoKernelInclusion_isMonHom :
    IsMonHom (L.identityCentralTwoKernelInclusion D m hm) :=
  AffineCenter.centralTwoKernelInclusion_isMonHom (L.reducedKernelIdentityObject D m hm)
theorem identityCentralTwoKernelInclusion_closed :
    IsClosedImmersion (L.identityCentralTwoKernelInclusion D m hm).left :=
  AffineCenter.centralTwoKernelInclusion_closed (L.reducedKernelIdentityObject D m hm)

theorem identityCentralTwoKernel_geometry :
    IsAffine (L.identityCentralTwoKernelObject D m hm).left ∧
      LocallyOfFiniteType (L.identityCentralTwoKernelObject D m hm).hom :=
  AffineCenter.centralTwoKernel_geometry (L.reducedKernelIdentityObject D m hm)

/-- The unit pullback gives a UNIQUE true lift exactly when the entire point squares to one. -/
theorem identityCentralTwoKernel_lift_iff
    (X : Over (NaiveOrthogonal.Base (A := κ))) (p : X ⟶ L.identityConnectedCenterObject D m hm) :
    (∃! q : X ⟶ L.identityCentralTwoKernelObject D m hm,
      q ≫ L.identityCentralTwoKernelToCenter D m hm = p) ↔ p ^ 2 = 1 :=
  AffineCenter.centralTwoKernel_lift_iff (L.reducedKernelIdentityObject D m hm) X p

theorem identityCentralTwoKernel_isCommMonObj :
    IsCommMonObj (L.identityCentralTwoKernelObject D m hm) :=
  AffineCenter.centralTwoKernel_isCommMonObj (L.reducedKernelIdentityObject D m hm)

/-- Whole-kernel exponent two on every scheme test, including infinitesimal tests. -/
theorem identityCentralTwoKernel_points_square
    (X : Over (NaiveOrthogonal.Base (A := κ))) (p : X ⟶ L.identityCentralTwoKernelObject D m hm) :
    p ^ 2 = 1 :=
  AffineCenter.centralTwoKernel_points_square (L.reducedKernelIdentityObject D m hm) X p

theorem identityCentralTwoKernel_whole_square :
    (𝟙 (L.identityCentralTwoKernelObject D m hm)) ^ 2 = 1 :=
  AffineCenter.centralTwoKernel_whole_square (L.reducedKernelIdentityObject D m hm)

/-- Inherited centrality after every further map, with no affine-test restriction. -/
theorem identityCentralTwoKernel_universallyCentral
    (X : Over (NaiveOrthogonal.Base (A := κ))) (p : X ⟶ L.identityCentralTwoKernelObject D m hm)
    (Y : Over (NaiveOrthogonal.Base (A := κ))) (f : Y ⟶ X)
    (q : Y ⟶ L.reducedKernelIdentityObject D m hm) :
    Commute (f ≫ (p ≫ L.identityCentralTwoKernelInclusion D m hm)) q :=
  AffineCenter.centralTwoKernel_universallyCentral (L.reducedKernelIdentityObject D m hm) X p Y f q

end LocalDensityMass.BasedLattice
