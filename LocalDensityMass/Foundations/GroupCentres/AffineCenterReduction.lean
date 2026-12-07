import LocalDensityMass.Geometry.Components.RationalDescent.ComponentGaloisIdentityGeometryCore
import LocalDensityMass.Foundations.GroupCentres.AffineCenterGroup
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.AffineGroupReductionBasic
import LocalDensityMass.Geometry.Smoothening.FiniteFieldReducedGroupSmooth
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.OpenSubgroupUnitDimension

/-! Milne, *Algebraic Groups*, 14.55: reduce the whole centre of the given affine group, then take
its base-field identity component. No positive dimension or Ga is
assumed or asserted. The possibly nonreduced whole centre remains unchanged. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace LocalDensityMass.AffineCenter
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {κ : Type u} [Field κ] [Fintype κ]
  (G : Over (NaiveOrthogonal.Base (A := κ))) [GrpObj G] [IsAffine G.left] [LocallyOfFiniteType G.hom]

local instance centerReductionSourceIdentityGroup : GrpObj (G) :=
  (inferInstance : GrpObj G)
local instance centerReductionSourceIdentityAffine : IsAffine (G).left :=
  inferInstance
local instance centerReductionSourceCoordinateGroup : GrpObj
    (AffineEtaleReduction.affine (A := κ)
      (NaiveOrthogonal.globalRing (G))) :=
  AffineFieldFlat.coordinateGroup _



local instance reducedCenterWholeGroup : GrpObj (centerObject G) :=
  centerGroup G
local instance reducedCenterWholeAffine : IsAffine (centerObject G).left :=
  inferInstanceAs (IsAffine (Spec _))
/-- The whole centre is finite type by its closed inclusion in the given affine group. -/
theorem center_finiteType : LocallyOfFiniteType
    (centerObject G).hom := by
  letI := centerInclusion_closed G
  rw [← (centerInclusion G).w]
  infer_instance
local instance reducedCenterWholeFinite : LocallyOfFiniteType
    (centerObject G).hom := center_finiteType G

/-- Nilradical reduction of the whole centre. -/
abbrev reducedCenterObject :=
  AffineGroupReduction.object (centerObject G)
def reducedCenterToCenter : reducedCenterObject G ⟶
    centerObject G :=
  AffineGroupReduction.inclusion (centerObject G)
def reducedCenterInclusion : reducedCenterObject G ⟶
    G :=
  reducedCenterToCenter G ≫ centerInclusion G

def reducedCenterGroup : GrpObj (reducedCenterObject G) :=
  AffineGroupReduction.groupObject (centerObject G)
local instance reducedCenterOwnGroup : GrpObj (reducedCenterObject G) :=
  reducedCenterGroup G

theorem reducedCenter_geometry :
    IsAffine (reducedCenterObject G).left ∧
      LocallyOfFiniteType (reducedCenterObject G).hom ∧
      IsReduced (reducedCenterObject G).left :=
  AffineGroupReduction.geometry (centerObject G)
local instance reducedCenterOwnAffine : IsAffine (reducedCenterObject G).left :=
  (reducedCenter_geometry G).1
local instance reducedCenterOwnFinite : LocallyOfFiniteType
    (reducedCenterObject G).hom :=
  (reducedCenter_geometry G).2.1
local instance reducedCenterOwnReduced : IsReduced (reducedCenterObject G).left :=
  (reducedCenter_geometry G).2.2

/-- Both categorical diagrams for the composite reduced-centre inclusion. -/
theorem reducedCenterInclusion_isMonHom :
    IsMonHom (reducedCenterInclusion G) := by
  letI : IsMonHom (reducedCenterToCenter G) :=
    AffineGroupReduction.inclusion_isMonHom (centerObject G)
  letI := centerInclusion_isMonHom G
  exact CategoryTheory.instIsMonHomComp _ _

theorem reducedCenterInclusion_closed :
    IsClosedImmersion (reducedCenterInclusion G).left := by
  letI : IsClosedImmersion (reducedCenterToCenter G).left :=
    AffineGroupReduction.inclusion_closed (centerObject G)
  letI := centerInclusion_closed G
  change IsClosedImmersion (_ ≫ _)
  infer_instance

/-- Universal centrality retains every scheme and every further test map. -/
theorem reducedCenterInclusion_universallyCentral
    (X : Over (NaiveOrthogonal.Base (A := κ))) (p : X ⟶ reducedCenterObject G)
    (Y : Over (NaiveOrthogonal.Base (A := κ))) (f : Y ⟶ X)
    (q : Y ⟶ G) :
    Commute (f ≫ (p ≫ reducedCenterInclusion G)) q := by
  simpa only [reducedCenterInclusion,Category.assoc] using
    centerInclusion_universallyCentral G X
      (p ≫ reducedCenterToCenter G) Y f q

/-- Smoothness is proved for the REDUCED group,never inferred for the whole centre. -/
theorem reducedCenter_smooth :
    Smooth (reducedCenterObject G).hom :=
  FiniteFieldReducedGroupSmooth.smooth _

/-- The reduction inclusion preserves whole-centre topological dimension. -/
theorem reducedCenter_dimension :
    topologicalKrullDim (reducedCenterObject G).left =
      topologicalKrullDim (centerObject G).left :=
  AffineGroupReduction.dimension (centerObject G)

/-- The base-field identity quotient of the reduced centre. -/
abbrev connectedCenterObject := ComponentGalois.identityObject
  (K := AlgebraicClosure κ) (reducedCenterObject G)
def connectedCenterToReduced : connectedCenterObject G ⟶
    reducedCenterObject G := ComponentGalois.identityInclusion _
def connectedCenterInclusion : connectedCenterObject G ⟶
    G :=
  connectedCenterToReduced G ≫ reducedCenterInclusion G

def connectedCenterGroup : GrpObj (connectedCenterObject G) :=
  ComponentGalois.identityGroup _
local instance connectedCenterOwnGroup : GrpObj (connectedCenterObject G) :=
  connectedCenterGroup G

theorem connectedCenter_connected :
    ConnectedSpace (connectedCenterObject G).left :=
  ComponentGalois.identity_connected (K := AlgebraicClosure κ) _

theorem connectedCenter_geometry :
    IsAffine (connectedCenterObject G).left ∧
      LocallyOfFiniteType (connectedCenterObject G).hom ∧
      IsReduced (connectedCenterObject G).left := by
  letI : IsOpenImmersion (connectedCenterToReduced G).left :=
    ComponentGalois.identityInclusion_open (K := AlgebraicClosure κ)
      (reducedCenterObject G)
  letI : IsClosedImmersion (connectedCenterToReduced G).left :=
    ComponentGalois.identityInclusion_closed (K := AlgebraicClosure κ)
      (reducedCenterObject G)
  refine ⟨inferInstanceAs (IsAffine (Spec _)),?_,?_⟩
  · rw [← (connectedCenterToReduced G).w]
    infer_instance
  · exact isReduced_of_isOpenImmersion (connectedCenterToReduced G).left

theorem connectedCenterInclusion_isMonHom :
    IsMonHom (connectedCenterInclusion G) := by
  letI : IsMonHom (connectedCenterToReduced G) :=
    ComponentGalois.identityInclusion_isMonHom (K := AlgebraicClosure κ)
      (reducedCenterObject G)
  letI := reducedCenterInclusion_isMonHom G
  exact CategoryTheory.instIsMonHomComp _ _

theorem connectedCenterInclusion_closed :
    IsClosedImmersion (connectedCenterInclusion G).left := by
  letI : IsClosedImmersion (connectedCenterToReduced G).left :=
    ComponentGalois.identityInclusion_closed (K := AlgebraicClosure κ)
      (reducedCenterObject G)
  letI := reducedCenterInclusion_closed G
  change IsClosedImmersion (_ ≫ _)
  infer_instance

theorem connectedCenterInclusion_universallyCentral
    (X : Over (NaiveOrthogonal.Base (A := κ))) (p : X ⟶ connectedCenterObject G)
    (Y : Over (NaiveOrthogonal.Base (A := κ))) (f : Y ⟶ X)
    (q : Y ⟶ G) :
    Commute (f ≫ (p ≫ connectedCenterInclusion G)) q := by
  simpa only [connectedCenterInclusion,Category.assoc] using
    reducedCenterInclusion_universallyCentral G X
      (p ≫ connectedCenterToReduced G) Y f q

theorem connectedCenter_smooth :
    Smooth (connectedCenterObject G).hom := by
  letI := reducedCenter_smooth G
  exact ComponentGalois.identity_smooth (K := AlgebraicClosure κ) _

/-- The open subgroup has the entire reduced centre's dimension. -/
theorem connectedCenter_dimension_reduced :
    topologicalKrullDim (connectedCenterObject G).left =
      topologicalKrullDim (reducedCenterObject G).left := by
  letI := (connectedCenter_geometry G).1
  letI : IsMonHom (connectedCenterToReduced G) :=
    ComponentGalois.identityInclusion_isMonHom (K := AlgebraicClosure κ) _
  letI : IsOpenImmersion (connectedCenterToReduced G).left :=
    ComponentGalois.identityInclusion_open (K := AlgebraicClosure κ) _
  exact GroupGammaUnitFibre.openSubgroup_dimension (connectedCenterToReduced G)

/-- Reduction and the open identity subgroup preserve whole-centre dimension.
No positivity or finiteness certificate is supplied. -/
theorem connectedCenter_dimension :
    topologicalKrullDim (connectedCenterObject G).left =
      topologicalKrullDim (centerObject G).left :=
  (connectedCenter_dimension_reduced G).trans
    (reducedCenter_dimension G)

/-- Commutativity follows from centrality and the closed Mono. -/
theorem connectedCenter_isCommMonObj :
    IsCommMonObj (connectedCenterObject G) := by
  letI := connectedCenterInclusion_isMonHom G
  letI := connectedCenterInclusion_closed G
  letI : Mono (connectedCenterInclusion G).left := inferInstance
  letI : Mono (connectedCenterInclusion G) := Over.mono_of_mono_left _
  apply (isCommMonObj_iff_isMulCommutative _).mpr
  intro X
  refine ⟨⟨?_⟩⟩
  intro p q
  apply (cancel_mono (connectedCenterInclusion G)).mp
  have h := connectedCenterInclusion_universallyCentral G X p X (𝟙 X)
    (q ≫ connectedCenterInclusion G)
  simpa only [Category.id_comp,MonObj.mul_comp] using h.eq

end LocalDensityMass.AffineCenter
