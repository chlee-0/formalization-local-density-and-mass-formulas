import LocalDensityMass.Foundations.GroupCentres.AffineCenterPowerReduction
import LocalDensityMass.Geometry.Kernel.IdentityComponent.IdentityCentralPowerKernel

/-! Reduction and identity component of the central 2-kernel.
The constructed smooth connected exponent-two group may still be trivial. -/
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
local instance elementaryReductionAmbientAffine : IsAffine (L.reducedKernelIdentityObject D m hm).left :=
  inferInstanceAs (IsAffine (Spec _))
local instance elementaryReductionAmbientFinite : LocallyOfFiniteType (L.reducedKernelIdentityObject D m hm).hom := by
  letI := (L.residualReducedKernel_geometry D m hm).2.1
  letI := L.reducedKernelIdentityInclusion_closed D m hm
  rw [← (L.reducedKernelIdentityInclusion D m hm).w]
  infer_instance

local instance elementaryGroup : GrpObj (L.reducedKernelIdentityObject D m hm) :=
  L.reducedKernelIdentityGroup D m hm
local instance elementaryCenterGroup : GrpObj (L.identityConnectedCenterObject D m hm) :=
  L.identityConnectedCenterGroup D m hm
local instance elementaryCenterComm : IsCommMonObj (L.identityConnectedCenterObject D m hm) :=
  L.identityConnectedCenter_isCommMonObj D m hm
local instance elementaryWholeGroup : GrpObj (L.identityCentralTwoKernelObject D m hm) :=
  L.identityCentralTwoKernelGroup D m hm
local instance elementaryWholeAffine : IsAffine (L.identityCentralTwoKernelObject D m hm).left :=
  (L.identityCentralTwoKernel_geometry D m hm).1
local instance elementaryWholeFinite : LocallyOfFiniteType (L.identityCentralTwoKernelObject D m hm).hom :=
  (L.identityCentralTwoKernel_geometry D m hm).2

/-- Nilradical quotient of the whole central 2-kernel, with no reduced-kernel assumption. -/
abbrev identityCentralTwoKernelReducedObject :=
  AffineGroupReduction.object (L.identityCentralTwoKernelObject D m hm)
def identityCentralTwoKernelReducedGroup : GrpObj (L.identityCentralTwoKernelReducedObject D m hm) :=
  AffineCenter.centralTwoKernelReducedGroup (L.reducedKernelIdentityObject D m hm)
local instance elementaryReducedGroup : GrpObj (L.identityCentralTwoKernelReducedObject D m hm) :=
  L.identityCentralTwoKernelReducedGroup D m hm
abbrev identityCentralTwoKernelReduction :=
  AffineGroupReduction.inclusion (L.identityCentralTwoKernelObject D m hm)

theorem identityCentralTwoKernelReduced_geometry :
    IsAffine (L.identityCentralTwoKernelReducedObject D m hm).left ∧
      LocallyOfFiniteType (L.identityCentralTwoKernelReducedObject D m hm).hom ∧
      IsReduced (L.identityCentralTwoKernelReducedObject D m hm).left :=
  AffineCenter.centralTwoKernelReduced_geometry (L.reducedKernelIdentityObject D m hm)
local instance elementaryReducedAffine : IsAffine (L.identityCentralTwoKernelReducedObject D m hm).left :=
  (L.identityCentralTwoKernelReduced_geometry D m hm).1
local instance elementaryReducedFinite : LocallyOfFiniteType (L.identityCentralTwoKernelReducedObject D m hm).hom :=
  (L.identityCentralTwoKernelReduced_geometry D m hm).2.1
local instance elementaryReducedReduced : IsReduced (L.identityCentralTwoKernelReducedObject D m hm).left :=
  (L.identityCentralTwoKernelReduced_geometry D m hm).2.2
local instance elementaryReductionHom : IsMonHom (L.identityCentralTwoKernelReduction D m hm) :=
  AffineGroupReduction.inclusion_isMonHom _
local instance elementaryReductionClosed : IsClosedImmersion (L.identityCentralTwoKernelReduction D m hm).left :=
  AffineGroupReduction.inclusion_closed _

/-- The base-field identity component of that justified reduction. -/
abbrev identityCentralElementaryObject := ComponentGalois.identityObject
  (K := AlgebraicClosure κ) (L.identityCentralTwoKernelReducedObject D m hm)
def identityCentralElementaryGroup : GrpObj (L.identityCentralElementaryObject D m hm) :=
  AffineCenter.centralElementaryGroup (L.reducedKernelIdentityObject D m hm)
local instance elementaryOwnGroup : GrpObj (L.identityCentralElementaryObject D m hm) :=
  L.identityCentralElementaryGroup D m hm
abbrev identityCentralElementaryToReduced := ComponentGalois.identityInclusion
  (K := AlgebraicClosure κ) (L.identityCentralTwoKernelReducedObject D m hm)
local instance elementaryIdentityHom : IsMonHom (L.identityCentralElementaryToReduced D m hm) :=
  ComponentGalois.identityInclusion_isMonHom _
local instance elementaryIdentityOpen : IsOpenImmersion (L.identityCentralElementaryToReduced D m hm).left :=
  ComponentGalois.identityInclusion_open _
local instance elementaryIdentityClosed : IsClosedImmersion (L.identityCentralElementaryToReduced D m hm).left :=
  ComponentGalois.identityInclusion_closed _

def identityCentralElementaryToWhole : L.identityCentralElementaryObject D m hm ⟶
    L.identityCentralTwoKernelObject D m hm :=
  AffineCenter.centralElementaryToWhole (L.reducedKernelIdentityObject D m hm)

theorem identityCentralElementaryToWhole_isMonHom :
    IsMonHom (L.identityCentralElementaryToWhole D m hm) :=
  AffineCenter.centralElementaryToWhole_isMonHom (L.reducedKernelIdentityObject D m hm)
theorem identityCentralElementaryToWhole_closed :
    IsClosedImmersion (L.identityCentralElementaryToWhole D m hm).left :=
  AffineCenter.centralElementaryToWhole_closed (L.reducedKernelIdentityObject D m hm)

/-- Reducedness is proved ONLY for this new subgroup, never for the whole 2-kernel. -/
theorem identityCentralElementary_geometry :
    IsAffine (L.identityCentralElementaryObject D m hm).left ∧
      LocallyOfFiniteType (L.identityCentralElementaryObject D m hm).hom ∧
      IsReduced (L.identityCentralElementaryObject D m hm).left :=
  AffineCenter.centralElementary_geometry (L.reducedKernelIdentityObject D m hm)
local instance elementaryOwnAffine : IsAffine (L.identityCentralElementaryObject D m hm).left :=
  (L.identityCentralElementary_geometry D m hm).1

theorem identityCentralElementary_connected :
    ConnectedSpace (L.identityCentralElementaryObject D m hm).left :=
  AffineCenter.centralElementary_connected (L.reducedKernelIdentityObject D m hm)
theorem identityCentralElementary_smooth :
    Smooth (L.identityCentralElementaryObject D m hm).hom :=
  AffineCenter.centralElementary_smooth (L.reducedKernelIdentityObject D m hm)

/-- Reduction homeomorphism and the open subgroup's UNIT stalk give
the whole kernel's dimension. No positive-dimension certificate is supplied. -/
theorem identityCentralElementary_dimension :
    topologicalKrullDim (L.identityCentralElementaryObject D m hm).left =
      topologicalKrullDim (L.identityCentralTwoKernelObject D m hm).left :=
  AffineCenter.centralElementary_dimension (L.reducedKernelIdentityObject D m hm)

/-- A true closed group inclusion into same U⁰. -/
def identityCentralElementaryInclusion : L.identityCentralElementaryObject D m hm ⟶
    L.reducedKernelIdentityObject D m hm :=
  AffineCenter.centralElementaryInclusion (L.reducedKernelIdentityObject D m hm)

theorem identityCentralElementaryInclusion_isMonHom :
    IsMonHom (L.identityCentralElementaryInclusion D m hm) :=
  AffineCenter.centralElementaryInclusion_isMonHom (L.reducedKernelIdentityObject D m hm)
theorem identityCentralElementaryInclusion_closed :
    IsClosedImmersion (L.identityCentralElementaryInclusion D m hm).left :=
  AffineCenter.centralElementaryInclusion_closed (L.reducedKernelIdentityObject D m hm)

theorem identityCentralElementary_universallyCentral
    (X : Over (NaiveOrthogonal.Base (A := κ))) (p : X ⟶ L.identityCentralElementaryObject D m hm)
    (Y : Over (NaiveOrthogonal.Base (A := κ))) (f : Y ⟶ X)
    (q : Y ⟶ L.reducedKernelIdentityObject D m hm) :
    Commute (f ≫ (p ≫ L.identityCentralElementaryInclusion D m hm)) q :=
  AffineCenter.centralElementary_universallyCentral (L.reducedKernelIdentityObject D m hm) X p Y f q

/-- Commutativity is reflected by the closed inclusion into C's kernel. -/
theorem identityCentralElementary_isCommMonObj :
    IsCommMonObj (L.identityCentralElementaryObject D m hm) :=
  AffineCenter.centralElementary_isCommMonObj (L.reducedKernelIdentityObject D m hm)

/-- The entire exponent-two law descends through the closed inclusion;
it is not inferred from reduced or geometric test points. -/
theorem identityCentralElementary_points_square
    (X : Over (NaiveOrthogonal.Base (A := κ))) (p : X ⟶ L.identityCentralElementaryObject D m hm) :
    p ^ 2 = 1 :=
  AffineCenter.centralElementary_points_square (L.reducedKernelIdentityObject D m hm) X p

theorem identityCentralElementary_whole_square :
    (𝟙 (L.identityCentralElementaryObject D m hm)) ^ 2 = 1 :=
  AffineCenter.centralElementary_whole_square (L.reducedKernelIdentityObject D m hm)

end LocalDensityMass.BasedLattice
