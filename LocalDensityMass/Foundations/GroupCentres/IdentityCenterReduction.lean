import LocalDensityMass.Foundations.GroupCentres.AffineCenterReduction
import LocalDensityMass.Foundations.GroupCentres.IdentityCenterGroup
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.AffineGroupReductionBasic
import LocalDensityMass.Geometry.Smoothening.FiniteFieldReducedGroupSmooth
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.OpenSubgroupUnitDimension

/-! Milne, *Algebraic Groups*, 14.55: reduce the whole centre of same U⁰, then take
its base-field identity component. No positive dimension or Ga is
assumed or asserted. The possibly nonreduced whole centre remains unchanged. -/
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
local instance extractedCenterReductionFinite : LocallyOfFiniteType (L.reducedKernelIdentityObject D m hm).hom := by
  letI := (L.residualReducedKernel_geometry D m hm).2.1
  letI := L.reducedKernelIdentityInclusion_closed D m hm
  rw [← (L.reducedKernelIdentityInclusion D m hm).w]
  infer_instance

local instance centerReductionSourceIdentityGroup : GrpObj (L.reducedKernelIdentityObject D m hm) :=
  L.reducedKernelIdentityGroup D m hm
local instance centerReductionSourceIdentityAffine : IsAffine (L.reducedKernelIdentityObject D m hm).left :=
  inferInstanceAs (IsAffine (Spec _))
local instance centerReductionSourceCoordinateGroup : GrpObj
    (AffineEtaleReduction.affine (A := κ)
      (NaiveOrthogonal.globalRing (L.reducedKernelIdentityObject D m hm))) :=
  AffineFieldFlat.coordinateGroup _



local instance reducedCenterWholeGroup : GrpObj (L.identityCenterObject D m hm) :=
  L.latticeIdentityCenterGroup D m hm
local instance reducedCenterWholeAffine : IsAffine (L.identityCenterObject D m hm).left :=
  inferInstanceAs (IsAffine (Spec _))
local instance reducedCenterIdentityFinite : LocallyOfFiniteType
    (L.reducedKernelIdentityObject D m hm).hom := by
  letI := (L.residualReducedKernel_geometry D m hm).2.1
  letI := L.reducedKernelIdentityInclusion_closed D m hm
  rw [← (L.reducedKernelIdentityInclusion D m hm).w]
  infer_instance

/-- The whole centre is finite type by its closed inclusion in same U⁰. -/
theorem identityCenter_finiteType : LocallyOfFiniteType
    (L.identityCenterObject D m hm).hom :=
  AffineCenter.center_finiteType (L.reducedKernelIdentityObject D m hm)
local instance reducedCenterWholeFinite : LocallyOfFiniteType
    (L.identityCenterObject D m hm).hom := L.identityCenter_finiteType D m hm

/-- Nilradical reduction of the whole centre. -/
abbrev identityReducedCenterObject :=
  AffineGroupReduction.object (L.identityCenterObject D m hm)
def identityReducedCenterToCenter : L.identityReducedCenterObject D m hm ⟶
    L.identityCenterObject D m hm :=
  AffineCenter.reducedCenterToCenter (L.reducedKernelIdentityObject D m hm)
def identityReducedCenterInclusion : L.identityReducedCenterObject D m hm ⟶
    L.reducedKernelIdentityObject D m hm :=
  AffineCenter.reducedCenterInclusion (L.reducedKernelIdentityObject D m hm)

def identityReducedCenterGroup : GrpObj (L.identityReducedCenterObject D m hm) :=
  AffineCenter.reducedCenterGroup (L.reducedKernelIdentityObject D m hm)
local instance reducedCenterOwnGroup : GrpObj (L.identityReducedCenterObject D m hm) :=
  L.identityReducedCenterGroup D m hm

theorem identityReducedCenter_geometry :
    IsAffine (L.identityReducedCenterObject D m hm).left ∧
      LocallyOfFiniteType (L.identityReducedCenterObject D m hm).hom ∧
      IsReduced (L.identityReducedCenterObject D m hm).left :=
  AffineCenter.reducedCenter_geometry (L.reducedKernelIdentityObject D m hm)
local instance reducedCenterOwnAffine : IsAffine (L.identityReducedCenterObject D m hm).left :=
  (L.identityReducedCenter_geometry D m hm).1
local instance reducedCenterOwnFinite : LocallyOfFiniteType
    (L.identityReducedCenterObject D m hm).hom :=
  (L.identityReducedCenter_geometry D m hm).2.1
local instance reducedCenterOwnReduced : IsReduced (L.identityReducedCenterObject D m hm).left :=
  (L.identityReducedCenter_geometry D m hm).2.2

/-- Both categorical diagrams for the composite reduced-centre inclusion. -/
theorem identityReducedCenterInclusion_isMonHom :
    IsMonHom (L.identityReducedCenterInclusion D m hm) :=
  AffineCenter.reducedCenterInclusion_isMonHom (L.reducedKernelIdentityObject D m hm)

theorem identityReducedCenterInclusion_closed :
    IsClosedImmersion (L.identityReducedCenterInclusion D m hm).left :=
  AffineCenter.reducedCenterInclusion_closed (L.reducedKernelIdentityObject D m hm)

/-- Universal centrality retains every scheme and every further test map. -/
theorem identityReducedCenterInclusion_universallyCentral
    (X : Over (NaiveOrthogonal.Base (A := κ))) (p : X ⟶ L.identityReducedCenterObject D m hm)
    (Y : Over (NaiveOrthogonal.Base (A := κ))) (f : Y ⟶ X)
    (q : Y ⟶ L.reducedKernelIdentityObject D m hm) :
    Commute (f ≫ (p ≫ L.identityReducedCenterInclusion D m hm)) q :=
  AffineCenter.reducedCenterInclusion_universallyCentral (L.reducedKernelIdentityObject D m hm) X p Y f q

/-- Smoothness is proved for the REDUCED group,never inferred for the whole centre. -/
theorem identityReducedCenter_smooth :
    Smooth (L.identityReducedCenterObject D m hm).hom :=
  AffineCenter.reducedCenter_smooth (L.reducedKernelIdentityObject D m hm)

/-- The reduction inclusion preserves whole-centre topological dimension. -/
theorem identityReducedCenter_dimension :
    topologicalKrullDim (L.identityReducedCenterObject D m hm).left =
      topologicalKrullDim (L.identityCenterObject D m hm).left :=
  AffineCenter.reducedCenter_dimension (L.reducedKernelIdentityObject D m hm)

/-- The base-field identity quotient of the reduced centre. -/
abbrev identityConnectedCenterObject := ComponentGalois.identityObject
  (K := AlgebraicClosure κ) (L.identityReducedCenterObject D m hm)
def identityConnectedCenterToReduced : L.identityConnectedCenterObject D m hm ⟶
    L.identityReducedCenterObject D m hm :=
  AffineCenter.connectedCenterToReduced (L.reducedKernelIdentityObject D m hm)
def identityConnectedCenterInclusion : L.identityConnectedCenterObject D m hm ⟶
    L.reducedKernelIdentityObject D m hm :=
  AffineCenter.connectedCenterInclusion (L.reducedKernelIdentityObject D m hm)

def identityConnectedCenterGroup : GrpObj (L.identityConnectedCenterObject D m hm) :=
  AffineCenter.connectedCenterGroup (L.reducedKernelIdentityObject D m hm)
local instance connectedCenterOwnGroup : GrpObj (L.identityConnectedCenterObject D m hm) :=
  L.identityConnectedCenterGroup D m hm

theorem identityConnectedCenter_connected :
    ConnectedSpace (L.identityConnectedCenterObject D m hm).left :=
  AffineCenter.connectedCenter_connected (L.reducedKernelIdentityObject D m hm)

theorem identityConnectedCenter_geometry :
    IsAffine (L.identityConnectedCenterObject D m hm).left ∧
      LocallyOfFiniteType (L.identityConnectedCenterObject D m hm).hom ∧
      IsReduced (L.identityConnectedCenterObject D m hm).left :=
  AffineCenter.connectedCenter_geometry (L.reducedKernelIdentityObject D m hm)

theorem identityConnectedCenterInclusion_isMonHom :
    IsMonHom (L.identityConnectedCenterInclusion D m hm) :=
  AffineCenter.connectedCenterInclusion_isMonHom (L.reducedKernelIdentityObject D m hm)

theorem identityConnectedCenterInclusion_closed :
    IsClosedImmersion (L.identityConnectedCenterInclusion D m hm).left :=
  AffineCenter.connectedCenterInclusion_closed (L.reducedKernelIdentityObject D m hm)

theorem identityConnectedCenterInclusion_universallyCentral
    (X : Over (NaiveOrthogonal.Base (A := κ))) (p : X ⟶ L.identityConnectedCenterObject D m hm)
    (Y : Over (NaiveOrthogonal.Base (A := κ))) (f : Y ⟶ X)
    (q : Y ⟶ L.reducedKernelIdentityObject D m hm) :
    Commute (f ≫ (p ≫ L.identityConnectedCenterInclusion D m hm)) q :=
  AffineCenter.connectedCenterInclusion_universallyCentral (L.reducedKernelIdentityObject D m hm) X p Y f q

theorem identityConnectedCenter_smooth :
    Smooth (L.identityConnectedCenterObject D m hm).hom :=
  AffineCenter.connectedCenter_smooth (L.reducedKernelIdentityObject D m hm)

/-- The open subgroup has the entire reduced centre's dimension. -/
theorem identityConnectedCenter_dimension_reduced :
    topologicalKrullDim (L.identityConnectedCenterObject D m hm).left =
      topologicalKrullDim (L.identityReducedCenterObject D m hm).left :=
  AffineCenter.connectedCenter_dimension_reduced (L.reducedKernelIdentityObject D m hm)

/-- Reduction and the open identity subgroup preserve whole-centre dimension.
No positivity or finiteness certificate is supplied. -/
theorem identityConnectedCenter_dimension :
    topologicalKrullDim (L.identityConnectedCenterObject D m hm).left =
      topologicalKrullDim (L.identityCenterObject D m hm).left :=
  AffineCenter.connectedCenter_dimension (L.reducedKernelIdentityObject D m hm)

/-- Commutativity follows from centrality and the closed Mono. -/
theorem identityConnectedCenter_isCommMonObj :
    IsCommMonObj (L.identityConnectedCenterObject D m hm) :=
  AffineCenter.connectedCenter_isCommMonObj (L.reducedKernelIdentityObject D m hm)

end LocalDensityMass.BasedLattice
