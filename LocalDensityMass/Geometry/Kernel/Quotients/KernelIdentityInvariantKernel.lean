import LocalDensityMass.Geometry.Kernel.SchemeKernel.GroupSchemeKernelLift
import LocalDensityMass.Geometry.Kernel.Quotients.KernelIdentityInvariantGroup
import LocalDensityMass.Geometry.Kernel.IdentityComponent.KernelIdentityIntersection

/-! The whole scheme kernel of same invariant projection. It contains
U⁰ and maps as a closed group into the full phi kernel.
Reduced tests have unique lifts to the retained intersection J. Equality
with U⁰, reducedness of this kernel and quotient properties are not asserted. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
local instance invariantKernelAmbientRing : CommRing (L.componentResidueRing D m) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  exact Algebra.TensorProduct.instCommRing
local instance invariantKernelAmbientAlgebra : Algebra κ (L.componentResidueRing D m) :=
  L.componentResidueRingAlgebra D m
local instance invariantKernelAmbientAffineGroup : GrpObj
    (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) :=
  L.componentResidueGroupObject D m
local instance invariantKernelG0Group : GrpObj (L.identityKernelObject D m) :=
  L.identityKernelGroup D m
local instance invariantKernelG0AffineGroup : GrpObj
    (AffineEtaleReduction.affine (A := κ) (L.identityKernelRing D m)) :=
  L.identityKernelGroup D m
local instance invariantKernelQGroup : GrpObj (L.identityRightInvariantObject D m hm) :=
  L.identityRightInvariantGroup D m hm
local instance invariantKernelPiHom : IsMonHom (L.identityRightInvariantProjection D m hm) :=
  L.identityRightInvariantProjection_isMonHom D m hm

/-- Unit pullback of same residue field invariant projection. -/
def identityRightInvariantKernelObject :=
  GroupSchemeKernel.object (L.identityRightInvariantProjection D m hm)
def identityRightInvariantKernelInclusion :
    L.identityRightInvariantKernelObject D m hm ⟶ L.identityKernelObject D m :=
  GroupSchemeKernel.inclusion (L.identityRightInvariantProjection D m hm)
def identityRightInvariantKernelGroup : GrpObj (L.identityRightInvariantKernelObject D m hm) :=
  GroupSchemeKernel.groupObject (L.identityRightInvariantProjection D m hm)
local instance invariantKernelOwnGroup : GrpObj (L.identityRightInvariantKernelObject D m hm) :=
  L.identityRightInvariantKernelGroup D m hm

theorem identityRightInvariantKernelInclusion_isMonHom :
    IsMonHom (L.identityRightInvariantKernelInclusion D m hm) :=
  GroupSchemeKernel.inclusion_isMonHom _
theorem identityRightInvariantKernelInclusion_closed :
    IsClosedImmersion (L.identityRightInvariantKernelInclusion D m hm).left :=
  GroupSchemeKernel.inclusion_closed _
theorem identityRightInvariantKernelInclusion_identity :
    L.identityRightInvariantKernelInclusion D m hm ≫
      L.identityRightInvariantProjection D m hm = 1 :=
  GroupSchemeKernel.inclusion_identity _

/-- Affine finite-type kernel, even though Spec(B) is not yet known finite type. -/
theorem identityRightInvariantKernel_geometry :
    IsAffine (L.identityRightInvariantKernelObject D m hm).left ∧
      LocallyOfFiniteType (L.identityRightInvariantKernelObject D m hm).hom := by
  letI : IsAffine (L.identityKernelObject D m).left := inferInstanceAs (IsAffine (Spec _))
  letI := L.identityKernelProjection_smooth D m hm
  exact GroupSchemeKernel.geometry _

/-- Exact ALL-scheme point kernel of pi, including nonreduced tests. -/
def identityRightInvariantKernelPointsMulEquiv
    (X : Over (NaiveOrthogonal.Base (A := κ))) :
    (X ⟶ L.identityRightInvariantKernelObject D m hm) ≃*
      (GroupSchemeKernel.pointHom (L.identityRightInvariantProjection D m hm) X).ker :=
  GroupSchemeKernel.pointsMulEquiv _ X

theorem identityRightInvariantKernelPoints_normal
    (X : Over (NaiveOrthogonal.Base (A := κ))) :
    (GroupSchemeKernel.pointHom (L.identityRightInvariantProjection D m hm) X).ker.Normal :=
  GroupSchemeKernel.pointKernel_normal _ X

local instance invariantKernelU0Group : GrpObj (L.reducedKernelIdentityObject D m hm) :=
  L.reducedKernelIdentityGroup D m hm
local instance invariantKernelU0Hom : IsMonHom (L.reducedKernelIdentityToIdentity D m hm) :=
  L.reducedKernelIdentityToIdentity_isMonHom D m hm
local instance invariantKernelU0Closed : IsClosedImmersion (L.reducedKernelIdentityToIdentity D m hm).left :=
  L.reducedKernelIdentityToIdentity_closed D m hm

/-- The prior whole subgroup-unit triangle gives an U⁰-to-kernel map. -/
def reducedKernelIdentityToInvariantKernel : L.reducedKernelIdentityObject D m hm ⟶
    L.identityRightInvariantKernelObject D m hm :=
  GroupSchemeKernel.lift _ (L.reducedKernelIdentityToIdentity D m hm)
    (by rw [L.identityRightInvariantProjection_subgroup_unit, MonObj.one_comp])
theorem reducedKernelIdentityToInvariantKernel_triangle :
    L.reducedKernelIdentityToInvariantKernel D m hm ≫
      L.identityRightInvariantKernelInclusion D m hm = L.reducedKernelIdentityToIdentity D m hm :=
  GroupSchemeKernel.lift_inclusion _ _ _
theorem reducedKernelIdentityToInvariantKernel_isMonHom :
    IsMonHom (L.reducedKernelIdentityToInvariantKernel D m hm) :=
  GroupSchemeKernel.lift_isMonHom _ _ _
theorem reducedKernelIdentityToInvariantKernel_closed :
    IsClosedImmersion (L.reducedKernelIdentityToInvariantKernel D m hm).left :=
  GroupSchemeKernel.lift_closed _ _ _

local instance invariantKernelAmbientGroup : GrpObj (L.componentResidueObject D m) :=
  L.componentResidueGroupObject D m
local instance invariantKernelHGroup : GrpObj (L.residualProductTarget D) := L.residualProductGroup D
local instance invariantKernelG0Hom : IsMonHom (L.identityKernelInclusion D m) :=
  L.identityKernelInclusion_isMonHom D m
local instance invariantKernelPhiHom : IsMonHom (L.residualProductMap D m hm) :=
  L.residualProductMap_isMonHom D m hm
local instance invariantKernelInclusionHom : IsMonHom (L.identityRightInvariantKernelInclusion D m hm) :=
  L.identityRightInvariantKernelInclusion_isMonHom D m hm
local instance invariantKernelFullGroup : GrpObj (L.residualKernelObject D m hm) :=
  L.residualKernelGroup D m hm

/-- Whole residual group factor/triangle puts the pi-kernel in the phi-kernel. -/
theorem identityRightInvariantKernel_residual_identity :
    (L.identityRightInvariantKernelInclusion D m hm ≫ L.identityKernelInclusion D m) ≫
      L.residualProductMap D m hm = 1 := by
  letI := L.identityRightInvariantResidualFactor_isMonHom D m hm
  rw [Category.assoc, ← L.identityRightInvariantResidualFactor_triangle D m hm,
    ← Category.assoc, L.identityRightInvariantKernelInclusion_identity, MonObj.one_comp]

def identityRightInvariantKernelToFullKernel : L.identityRightInvariantKernelObject D m hm ⟶
    L.residualKernelObject D m hm :=
  GroupSchemeKernel.lift _
    (L.identityRightInvariantKernelInclusion D m hm ≫ L.identityKernelInclusion D m)
    (L.identityRightInvariantKernel_residual_identity D m hm)
theorem identityRightInvariantKernelToFullKernel_triangle :
    L.identityRightInvariantKernelToFullKernel D m hm ≫ L.residualKernelInclusion D m hm =
      L.identityRightInvariantKernelInclusion D m hm ≫ L.identityKernelInclusion D m :=
  GroupSchemeKernel.lift_inclusion _ _ _
theorem identityRightInvariantKernelToFullKernel_isMonHom :
    IsMonHom (L.identityRightInvariantKernelToFullKernel D m hm) := by
  letI : IsMonHom (L.identityRightInvariantKernelInclusion D m hm ≫ L.identityKernelInclusion D m) :=
    CategoryTheory.instIsMonHomComp _ _
  exact GroupSchemeKernel.lift_isMonHom _ _ _
theorem identityRightInvariantKernelToFullKernel_closed :
    IsClosedImmersion (L.identityRightInvariantKernelToFullKernel D m hm).left := by
  letI := L.identityRightInvariantKernelInclusion_closed D m hm
  letI := L.identityKernelInclusion_closed D m
  haveI : IsClosedImmersion
      (L.identityRightInvariantKernelInclusion D m hm ≫ L.identityKernelInclusion D m).left :=
    inferInstanceAs (IsClosedImmersion (_ ≫ _))
  exact GroupSchemeKernel.lift_closed _ _ _

local instance invariantKernelReducedGroup : GrpObj (L.residualReducedKernelObject D m hm) :=
  L.residualReducedKernelGroup D m hm
local instance invariantKernelJGroup : GrpObj (L.reducedKernelIdentityIntersection D m hm) :=
  L.reducedKernelIdentityIntersectionGroup D m hm
local instance invariantKernelG0Closed : IsClosedImmersion (L.identityKernelInclusion D m).left :=
  L.identityKernelInclusion_closed D m
local instance invariantKernelG0Mono : Mono (L.identityKernelInclusion D m) := Over.mono_of_mono_left _
local instance invariantKernelJToIdentityHom : IsMonHom (L.reducedKernelIdentityIntersectionToIdentity D m hm) :=
  L.reducedKernelIdentityIntersectionToIdentity_isMonHom D m hm

/-- Every reduced-Gamma test point of the whole pi-kernel has a unique J lift.
The reducedness condition is only on this test, not on the pi-kernel. -/
theorem identityRightInvariantKernel_reduced_test_lift
    (X : Over (NaiveOrthogonal.Base (A := κ))) [_root_.IsReduced (NaiveOrthogonal.globalRing X)]
    (p : X ⟶ L.identityRightInvariantKernelObject D m hm) :
    ∃! q : X ⟶ L.reducedKernelIdentityIntersection D m hm,
      q ≫ L.reducedKernelIdentityIntersectionToIdentity D m hm =
        p ≫ L.identityRightInvariantKernelInclusion D m hm := by
  let g := p ≫ L.identityRightInvariantKernelInclusion D m hm
  have hg : (g ≫ L.identityKernelInclusion D m) ≫ L.residualProductMap D m hm = 1 := by
    rw [Category.assoc, Category.assoc, ← Category.assoc (L.identityRightInvariantKernelInclusion D m hm),
      L.identityRightInvariantKernel_residual_identity, MonObj.comp_one]
  let u := (L.residualReducedKernelPointsMulEquiv D m hm X).symm ⟨g ≫ L.identityKernelInclusion D m, hg⟩
  have hu : u ≫ L.residualReducedKernelSourceInclusion D m hm = g ≫ L.identityKernelInclusion D m := by
    exact congrArg Subtype.val ((L.residualReducedKernelPointsMulEquiv D m hm X).apply_symm_apply _)
  refine ⟨L.reducedKernelIdentityIntersectionLift D m hm u g hu,
    L.reducedKernelIdentityIntersectionLift_snd D m hm u g hu, ?_⟩
  intro q hq
  have hj := L.reducedKernelIdentityIntersection_isPullback D m hm
  apply hj.hom_ext
  · letI := L.residualReducedKernelSourceInclusion_closed D m hm
    letI : Mono (L.residualReducedKernelSourceInclusion D m hm) := Over.mono_of_mono_left _
    apply (cancel_mono (L.residualReducedKernelSourceInclusion D m hm)).mp
    rw [Category.assoc, ← L.reducedKernelIdentityIntersection_triangle,
      ← Category.assoc, hq, L.reducedKernelIdentityIntersectionLift_fst, hu]
  · exact hq.trans (L.reducedKernelIdentityIntersectionLift_snd D m hm u g hu).symm

end LocalDensityMass.BasedLattice
