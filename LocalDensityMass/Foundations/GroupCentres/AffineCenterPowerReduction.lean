import LocalDensityMass.Geometry.Kernel.SchemeKernel.AffineCenterPowerKernel

/-! Reduction and identity component of the central 2-kernel.
The constructed smooth connected exponent-two group may still be trivial. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
namespace LocalDensityMass.AffineCenter
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {κ : Type u} [Field κ] [Fintype κ]
  (G : Over (NaiveOrthogonal.Base (A := κ))) [GrpObj G] [IsAffine G.left] [LocallyOfFiniteType G.hom]

local instance elementaryGroup : GrpObj (G) :=
  (inferInstance : GrpObj G)
local instance elementaryCenterGroup : GrpObj (connectedCenterObject G) :=
  connectedCenterGroup G
local instance elementaryCenterComm : IsCommMonObj (connectedCenterObject G) :=
  connectedCenter_isCommMonObj G
local instance elementaryWholeGroup : GrpObj (centralTwoKernelObject G) :=
  centralTwoKernelGroup G
local instance elementaryWholeAffine : IsAffine (centralTwoKernelObject G).left :=
  (centralTwoKernel_geometry G).1
local instance elementaryWholeFinite : LocallyOfFiniteType (centralTwoKernelObject G).hom :=
  (centralTwoKernel_geometry G).2

/-- Nilradical quotient of the whole central 2-kernel, with no reduced-kernel assumption. -/
abbrev centralTwoKernelReducedObject :=
  AffineGroupReduction.object (centralTwoKernelObject G)
def centralTwoKernelReducedGroup : GrpObj (centralTwoKernelReducedObject G) :=
  AffineGroupReduction.groupObject _
local instance elementaryReducedGroup : GrpObj (centralTwoKernelReducedObject G) :=
  centralTwoKernelReducedGroup G
abbrev centralTwoKernelReduction :=
  AffineGroupReduction.inclusion (centralTwoKernelObject G)

theorem centralTwoKernelReduced_geometry :
    IsAffine (centralTwoKernelReducedObject G).left ∧
      LocallyOfFiniteType (centralTwoKernelReducedObject G).hom ∧
      IsReduced (centralTwoKernelReducedObject G).left :=
  AffineGroupReduction.geometry _
local instance elementaryReducedAffine : IsAffine (centralTwoKernelReducedObject G).left :=
  (centralTwoKernelReduced_geometry G).1
local instance elementaryReducedFinite : LocallyOfFiniteType (centralTwoKernelReducedObject G).hom :=
  (centralTwoKernelReduced_geometry G).2.1
local instance elementaryReducedReduced : IsReduced (centralTwoKernelReducedObject G).left :=
  (centralTwoKernelReduced_geometry G).2.2
local instance elementaryReductionHom : IsMonHom (centralTwoKernelReduction G) :=
  AffineGroupReduction.inclusion_isMonHom _
local instance elementaryReductionClosed : IsClosedImmersion (centralTwoKernelReduction G).left :=
  AffineGroupReduction.inclusion_closed _

/-- The base-field identity component of that justified reduction. -/
abbrev centralElementaryObject := ComponentGalois.identityObject
  (K := AlgebraicClosure κ) (centralTwoKernelReducedObject G)
def centralElementaryGroup : GrpObj (centralElementaryObject G) :=
  ComponentGalois.identityGroup _
local instance elementaryOwnGroup : GrpObj (centralElementaryObject G) :=
  centralElementaryGroup G
abbrev centralElementaryToReduced := ComponentGalois.identityInclusion
  (K := AlgebraicClosure κ) (centralTwoKernelReducedObject G)
local instance elementaryIdentityHom : IsMonHom (centralElementaryToReduced G) :=
  ComponentGalois.identityInclusion_isMonHom _
local instance elementaryIdentityOpen : IsOpenImmersion (centralElementaryToReduced G).left :=
  ComponentGalois.identityInclusion_open _
local instance elementaryIdentityClosed : IsClosedImmersion (centralElementaryToReduced G).left :=
  ComponentGalois.identityInclusion_closed _

def centralElementaryToWhole : centralElementaryObject G ⟶
    centralTwoKernelObject G :=
  centralElementaryToReduced G ≫ centralTwoKernelReduction G

theorem centralElementaryToWhole_isMonHom :
    IsMonHom (centralElementaryToWhole G) :=
  CategoryTheory.instIsMonHomComp _ _
theorem centralElementaryToWhole_closed :
    IsClosedImmersion (centralElementaryToWhole G).left := by
  change IsClosedImmersion (_ ≫ _)
  infer_instance

/-- Reducedness is proved ONLY for this new subgroup, never for the whole 2-kernel. -/
theorem centralElementary_geometry :
    IsAffine (centralElementaryObject G).left ∧
      LocallyOfFiniteType (centralElementaryObject G).hom ∧
      IsReduced (centralElementaryObject G).left := by
  refine ⟨inferInstanceAs (IsAffine (Spec _)),?_,?_⟩
  · rw [← (centralElementaryToReduced G).w]
    infer_instance
  · exact isReduced_of_isOpenImmersion (centralElementaryToReduced G).left
local instance elementaryOwnAffine : IsAffine (centralElementaryObject G).left :=
  (centralElementary_geometry G).1

theorem centralElementary_connected :
    ConnectedSpace (centralElementaryObject G).left :=
  ComponentGalois.identity_connected (K := AlgebraicClosure κ) _
theorem centralElementary_smooth :
    Smooth (centralElementaryObject G).hom := by
  letI := FiniteFieldReducedGroupSmooth.smooth (centralTwoKernelReducedObject G)
  exact ComponentGalois.identity_smooth (K := AlgebraicClosure κ) _

/-- Reduction homeomorphism and the open subgroup's UNIT stalk give
the whole kernel's dimension. No positive-dimension certificate is supplied. -/
theorem centralElementary_dimension :
    topologicalKrullDim (centralElementaryObject G).left =
      topologicalKrullDim (centralTwoKernelObject G).left :=
  (GroupGammaUnitFibre.openSubgroup_dimension (centralElementaryToReduced G)).trans
    (AffineGroupReduction.dimension (centralTwoKernelObject G))

/-- A true closed group inclusion into the given G. -/
def centralElementaryInclusion : centralElementaryObject G ⟶
    G :=
  centralElementaryToWhole G ≫ centralTwoKernelInclusion G

theorem centralElementaryInclusion_isMonHom :
    IsMonHom (centralElementaryInclusion G) := by
  letI := centralElementaryToWhole_isMonHom G
  letI := centralTwoKernelInclusion_isMonHom G
  exact CategoryTheory.instIsMonHomComp _ _
theorem centralElementaryInclusion_closed :
    IsClosedImmersion (centralElementaryInclusion G).left := by
  letI := centralElementaryToWhole_closed G
  letI := centralTwoKernelInclusion_closed G
  change IsClosedImmersion (_ ≫ _)
  infer_instance

theorem centralElementary_universallyCentral
    (X : Over (NaiveOrthogonal.Base (A := κ))) (p : X ⟶ centralElementaryObject G)
    (Y : Over (NaiveOrthogonal.Base (A := κ))) (f : Y ⟶ X)
    (q : Y ⟶ G) :
    Commute (f ≫ (p ≫ centralElementaryInclusion G)) q := by
  simpa only [centralElementaryInclusion,Category.assoc] using
    centralTwoKernel_universallyCentral G X
      (p ≫ centralElementaryToWhole G) Y f q

/-- Commutativity is reflected by the closed inclusion into C's kernel. -/
theorem centralElementary_isCommMonObj :
    IsCommMonObj (centralElementaryObject G) := by
  letI := centralTwoKernel_isCommMonObj G
  let j := centralElementaryToWhole G
  letI : IsMonHom j := centralElementaryToWhole_isMonHom G
  letI : IsClosedImmersion j.left := centralElementaryToWhole_closed G
  letI : Mono j.left := inferInstance
  letI : Mono j := Over.mono_of_mono_left _
  apply (isCommMonObj_iff_isMulCommutative _).mpr
  intro X
  refine ⟨⟨?_⟩⟩
  intro p q
  apply (cancel_mono j).mp
  rw [MonObj.mul_comp, MonObj.mul_comp, mul_comm]

/-- The entire exponent-two law descends through the closed inclusion;
it is not inferred from reduced or geometric test points. -/
theorem centralElementary_points_square
    (X : Over (NaiveOrthogonal.Base (A := κ))) (p : X ⟶ centralElementaryObject G) :
    p ^ 2 = 1 := by
  let j := centralElementaryToWhole G
  letI : IsMonHom j := centralElementaryToWhole_isMonHom G
  letI : IsClosedImmersion j.left := centralElementaryToWhole_closed G
  letI : Mono j.left := inferInstance
  letI : Mono j := Over.mono_of_mono_left _
  apply (cancel_mono j).mp
  rw [MonObj.pow_comp, MonObj.one_comp]
  exact centralTwoKernel_points_square G X (p ≫ j)

theorem centralElementary_whole_square :
    (𝟙 (centralElementaryObject G)) ^ 2 = 1 :=
  centralElementary_points_square G _ _

end LocalDensityMass.AffineCenter
