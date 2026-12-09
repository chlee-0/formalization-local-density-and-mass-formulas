import LocalDensityMass.Geometry.Kernel.SchemeKernel.GroupKernelFactorPullback
import LocalDensityMass.Geometry.Kernel.IdentityComponent.KernelIdentityOrbitKernel
import LocalDensityMass.Geometry.Kernel.SchemeKernel.GroupKernelPair
import LocalDensityMass.Geometry.Residual.ResidualIdentityFactor

/-! Whole kernels P of Gtilde0-to-H0 and K of Q-to-H0. Pi
constructs an FF-FP comparison P-to-K with whole kernel U0. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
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
local instance kernelQuotientGGroup : GrpObj (L.identityKernelObject D m) := L.identityKernelGroup D m
local instance kernelQuotientGGroupAffine : GrpObj (AffineEtaleReduction.affine (A := κ) (L.identityKernelRing D m)) := L.identityKernelGroup D m
local instance kernelQuotientQGroup : GrpObj (L.identityRightInvariantObject D m hm) := L.identityRightInvariantGroup D m hm
local instance kernelQuotientHGroup : GrpObj (L.residualIdentityObject D) := L.residualIdentityGroup D
local instance kernelQuotientPiHom : IsMonHom (L.identityRightInvariantProjection D m hm) := L.identityRightInvariantProjection_isMonHom D m hm
local instance kernelQuotientQHom : IsMonHom (L.identityRightInvariantResidualIdentityFactor D m hm) := L.identityRightInvariantResidualIdentityFactor_isMonHom D m hm
local instance kernelQuotientGHom : IsMonHom (L.identityResidualMapToIdentity D m hm) := L.identityResidualMapToIdentity_isMonHom D m hm

/-- Whole source and quotient unit fibres, without taking reductions. -/
def residualIdentityKernelObject := GroupSchemeKernel.object (L.identityResidualMapToIdentity D m hm)
def quotientResidualIdentityKernelObject := GroupSchemeKernel.object (L.identityRightInvariantResidualIdentityFactor D m hm)
def residualIdentityKernelGroup : GrpObj (L.residualIdentityKernelObject D m hm) := GroupSchemeKernel.groupObject _
def quotientResidualIdentityKernelGroup : GrpObj (L.quotientResidualIdentityKernelObject D m hm) := GroupSchemeKernel.groupObject _
local instance kernelQuotientPGroup : GrpObj (L.residualIdentityKernelObject D m hm) := L.residualIdentityKernelGroup D m hm
local instance kernelQuotientKGroup : GrpObj (L.quotientResidualIdentityKernelObject D m hm) := L.quotientResidualIdentityKernelGroup D m hm

def residualIdentityKernelInclusion : L.residualIdentityKernelObject D m hm ⟶ L.identityKernelObject D m := GroupSchemeKernel.inclusion _
def quotientResidualIdentityKernelInclusion : L.quotientResidualIdentityKernelObject D m hm ⟶ L.identityRightInvariantObject D m hm := GroupSchemeKernel.inclusion _

theorem residualIdentityKernel_geometry : IsAffine (L.residualIdentityKernelObject D m hm).left ∧
    LocallyOfFiniteType (L.residualIdentityKernelObject D m hm).hom := by
  letI : IsAffine (L.identityKernelObject D m).left := inferInstanceAs (IsAffine (Spec _))
  letI := L.identityKernelProjection_smooth D m hm
  exact GroupSchemeKernel.geometry _
theorem quotientResidualIdentityKernel_geometry : IsAffine (L.quotientResidualIdentityKernelObject D m hm).left ∧
    LocallyOfFiniteType (L.quotientResidualIdentityKernelObject D m hm).hom := by
  letI := (L.identityRightInvariantObject_geometry D m hm).1
  letI := (L.identityRightInvariantObject_geometry D m hm).2
  exact GroupSchemeKernel.geometry _

/-- Constructed whole-kernel comparison from the entire pi triangle. -/
def residualIdentityKernelComparison : L.residualIdentityKernelObject D m hm ⟶
    L.quotientResidualIdentityKernelObject D m hm :=
  GroupKernelFactor.comparison (L.identityRightInvariantProjection D m hm) (L.identityRightInvariantResidualIdentityFactor D m hm) (L.identityResidualMapToIdentity D m hm) (L.identityRightInvariantResidualIdentityFactor_source D m hm)
theorem residualIdentityKernelComparison_triangle :
    L.residualIdentityKernelComparison D m hm ≫ L.quotientResidualIdentityKernelInclusion D m hm =
      L.residualIdentityKernelInclusion D m hm ≫ L.identityRightInvariantProjection D m hm :=
  GroupKernelFactor.comparison_triangle (L.identityRightInvariantProjection D m hm) (L.identityRightInvariantResidualIdentityFactor D m hm) (L.identityResidualMapToIdentity D m hm) _
theorem residualIdentityKernelComparison_isMonHom : IsMonHom (L.residualIdentityKernelComparison D m hm) :=
  GroupKernelFactor.comparison_isMonHom (L.identityRightInvariantProjection D m hm) (L.identityRightInvariantResidualIdentityFactor D m hm) (L.identityResidualMapToIdentity D m hm) _
local instance kernelQuotientComparisonHom : IsMonHom (L.residualIdentityKernelComparison D m hm) := L.residualIdentityKernelComparison_isMonHom D m hm

theorem residualIdentityKernelComparison_isPullback :
    IsPullback (L.residualIdentityKernelInclusion D m hm) (L.residualIdentityKernelComparison D m hm)
      (L.identityRightInvariantProjection D m hm) (L.quotientResidualIdentityKernelInclusion D m hm) :=
  GroupKernelFactor.isPullback (L.identityRightInvariantProjection D m hm) (L.identityRightInvariantResidualIdentityFactor D m hm) (L.identityResidualMapToIdentity D m hm) _
theorem residualIdentityKernelComparison_scheme_isPullback :
    IsPullback (L.residualIdentityKernelInclusion D m hm).left (L.residualIdentityKernelComparison D m hm).left
      (L.identityRightInvariantProjection D m hm).left (L.quotientResidualIdentityKernelInclusion D m hm).left :=
  GroupKernelFactor.scheme_isPullback (L.identityRightInvariantProjection D m hm) (L.identityRightInvariantResidualIdentityFactor D m hm) (L.identityResidualMapToIdentity D m hm) _

/-- Base change of proved pi geometry, not a cover certificate. -/
theorem residualIdentityKernelComparison_fppf :
    Flat (L.residualIdentityKernelComparison D m hm).left ∧
      Surjective (L.residualIdentityKernelComparison D m hm).left ∧
      LocallyOfFinitePresentation (L.residualIdentityKernelComparison D m hm).left :=
  GroupKernelFactor.comparison_fppf (L.identityRightInvariantProjection D m hm) (L.identityRightInvariantResidualIdentityFactor D m hm) (L.identityResidualMapToIdentity D m hm) _
    (L.identityRightInvariantProjection_flat_surjective D m hm).1
    (L.identityRightInvariantProjection_flat_surjective D m hm).2
    (L.identityRightInvariantProjection_finitePresentation D m hm)
theorem residualIdentityKernelComparison_faithfullyFlat :
    (L.residualIdentityKernelComparison D m hm).left.appTop.hom.FaithfullyFlat := by
  letI := (L.residualIdentityKernel_geometry D m hm).1
  letI := (L.quotientResidualIdentityKernel_geometry D m hm).1
  exact (Flat.flat_and_surjective_iff_faithfullyFlat_of_isAffine _).mp
    ⟨(L.residualIdentityKernelComparison_fppf D m hm).1,(L.residualIdentityKernelComparison_fppf D m hm).2.1⟩

local instance kernelQuotientNGroup : GrpObj (L.reducedKernelIdentityObject D m hm) := L.reducedKernelIdentityGroup D m hm
local instance kernelQuotientOldGroup : GrpObj (L.identityRightInvariantKernelObject D m hm) := L.identityRightInvariantKernelGroup D m hm
local instance kernelQuotientNewGroup : GrpObj (GroupSchemeKernel.object (L.residualIdentityKernelComparison D m hm)) := GroupSchemeKernel.groupObject _

private abbrev kernelQuotientIso : L.identityRightInvariantKernelObject D m hm ≅
    GroupSchemeKernel.object (L.residualIdentityKernelComparison D m hm) :=
  GroupKernelFactor.kernelIso (L.identityRightInvariantProjection D m hm)
    (L.identityRightInvariantResidualIdentityFactor D m hm) (L.identityResidualMapToIdentity D m hm)
    (L.identityRightInvariantResidualIdentityFactor_source D m hm)
local instance kernelQuotientHom : IsMonHom (L.kernelQuotientIso D m hm).hom :=
  (GroupKernelFactor.kernelIso_group (L.identityRightInvariantProjection D m hm)
    (L.identityRightInvariantResidualIdentityFactor D m hm) (L.identityResidualMapToIdentity D m hm)
    (L.identityRightInvariantResidualIdentityFactor_source D m hm)).1
local instance kernelQuotientInv : IsMonHom (L.kernelQuotientIso D m hm).inv :=
  (GroupKernelFactor.kernelIso_group (L.identityRightInvariantProjection D m hm)
    (L.identityRightInvariantResidualIdentityFactor D m hm) (L.identityResidualMapToIdentity D m hm)
    (L.identityRightInvariantResidualIdentityFactor_source D m hm)).2

/-- U0, the entire old pi-kernel, is the whole comparison kernel. -/
def residualIdentityKernelU0Iso : L.reducedKernelIdentityObject D m hm ≅
    GroupSchemeKernel.object (L.residualIdentityKernelComparison D m hm) :=
  L.u0InvariantKernelIso D m hm ≪≫ L.kernelQuotientIso D m hm

theorem residualIdentityKernelU0Iso_group :
    IsMonHom (L.residualIdentityKernelU0Iso D m hm).hom ∧ IsMonHom (L.residualIdentityKernelU0Iso D m hm).inv := by
  letI := (L.u0InvariantKernelIso_group D m hm).1
  letI := (L.u0InvariantKernelIso_group D m hm).2
  exact ⟨CategoryTheory.instIsMonHomComp _ _,CategoryTheory.instIsMonHomComp _ _⟩

def residualIdentityKernelU0Inclusion : L.reducedKernelIdentityObject D m hm ⟶
    L.residualIdentityKernelObject D m hm :=
  (L.residualIdentityKernelU0Iso D m hm).hom ≫ GroupSchemeKernel.inclusion _
theorem residualIdentityKernelU0Inclusion_comp_inclusion :
    L.residualIdentityKernelU0Inclusion D m hm ≫ L.residualIdentityKernelInclusion D m hm =
      L.reducedKernelIdentityToIdentity D m hm := by
  let e := L.u0InvariantKernelIso D m hm
  let f := (L.kernelQuotientIso D m hm).hom
  let i := GroupSchemeKernel.inclusion (L.residualIdentityKernelComparison D m hm)
  let j := L.residualIdentityKernelInclusion D m hm
  have h₁ : f ≫ i = GroupKernelFactor.oldToSource (L.identityRightInvariantProjection D m hm)
      (L.identityRightInvariantResidualIdentityFactor D m hm) (L.identityResidualMapToIdentity D m hm)
      (L.identityRightInvariantResidualIdentityFactor_source D m hm) :=
    GroupKernelFactor.oldToKernel_triangle _ _ _ _
  have h₂ : (f ≫ i) ≫ j = L.identityRightInvariantKernelInclusion D m hm :=
    (congrArg (fun z => z ≫ j) h₁).trans (GroupKernelFactor.oldToSource_triangle _ _ _ _)
  change ((e.hom ≫ f) ≫ i) ≫ j = _
  exact (Category.assoc (e.hom ≫ f) i j).trans
    ((Category.assoc e.hom f (i ≫ j)).trans
      ((congrArg (fun z => e.hom ≫ z) ((Category.assoc f i j).symm.trans h₂)).trans
        (L.reducedKernelIdentityToInvariantKernel_triangle D m hm)))



/-- U0 right translations present P over the whole quotient kernel. -/
def residualKernelQuotientPairIso :
    L.residualIdentityKernelObject D m hm ⊗ L.reducedKernelIdentityObject D m hm ≅
      pullback (L.residualIdentityKernelComparison D m hm) (L.residualIdentityKernelComparison D m hm) :=
  tensorIso (Iso.refl _) (L.residualIdentityKernelU0Iso D m hm) ≪≫
    GroupKernelPair.iso (L.residualIdentityKernelComparison D m hm)
theorem residualKernelQuotientPairIso_fst :
    (L.residualKernelQuotientPairIso D m hm).hom ≫ pullback.fst
      (L.residualIdentityKernelComparison D m hm) (L.residualIdentityKernelComparison D m hm) = fst _ _ := by
  rw [residualKernelQuotientPairIso,Iso.trans_hom,GroupKernelPair.iso,Category.assoc,
    GroupKernelPair.toPair_fst,tensorIso_hom]
  exact (tensorHom_fst (Iso.refl (L.residualIdentityKernelObject D m hm)).hom
    (L.residualIdentityKernelU0Iso D m hm).hom).trans (Category.comp_id _)
theorem residualKernelQuotientPairIso_snd :
    (L.residualKernelQuotientPairIso D m hm).hom ≫ pullback.snd
      (L.residualIdentityKernelComparison D m hm) (L.residualIdentityKernelComparison D m hm) =
        fst _ _ * (snd _ _ ≫ L.residualIdentityKernelU0Inclusion D m hm) := by
  rw [residualKernelQuotientPairIso,Iso.trans_hom,GroupKernelPair.iso,Category.assoc,
    GroupKernelPair.toPair_snd,tensorIso_hom,MonObj.comp_mul]
  have hf := tensorHom_fst (Iso.refl (L.residualIdentityKernelObject D m hm)).hom
    (L.residualIdentityKernelU0Iso D m hm).hom
  have hs := tensorHom_snd (Iso.refl (L.residualIdentityKernelObject D m hm)).hom
    (L.residualIdentityKernelU0Iso D m hm).hom
  rw [hf,← Category.assoc,hs,Category.assoc,Iso.refl_hom,Category.comp_id]
  rfl

theorem residualKernelQuotient_local_lifts (X : Over (NaiveOrthogonal.Base (A := κ)))
    (x : X ⟶ L.quotientResidualIdentityKernelObject D m hm) :
    ∃ (Y : Over (NaiveOrthogonal.Base (A := κ))) (c : Y ⟶ X) (g : Y ⟶ L.residualIdentityKernelObject D m hm),
      Flat c.left ∧ Surjective c.left ∧ LocallyOfFinitePresentation c.left ∧
        g ≫ L.residualIdentityKernelComparison D m hm = c ≫ x := by
  let f := L.residualIdentityKernelComparison D m hm
  obtain ⟨hF,hS,hP⟩ := L.residualIdentityKernelComparison_fppf D m hm
  exact ⟨GroupKernelPair.cover f x,GroupKernelPair.coverMap f x,GroupKernelPair.coverLift f x,
    (GroupKernelPair.cover_fppf f x hF hS hP).1,(GroupKernelPair.cover_fppf f x hF hS hP).2.1,
    (GroupKernelPair.cover_fppf f x hF hS hP).2.2,GroupKernelPair.cover_triangle f x⟩


local instance kernelQuotientAmbientRing : CommRing (L.componentResidueRing D m) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  exact Algebra.TensorProduct.instCommRing
local instance kernelQuotientAmbientAlgebra : Algebra κ (L.componentResidueRing D m) := L.componentResidueRingAlgebra D m
local instance kernelQuotientAmbientGroup : GrpObj (L.componentResidueObject D m) := L.componentResidueGroupObject D m
local instance kernelQuotientAmbientAffineGroup : GrpObj (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) := L.componentResidueGroupObject D m
local instance kernelQuotientFullHGroup : GrpObj (L.residualProductTarget D) := L.residualProductGroup D
local instance kernelQuotientPhiHom : IsMonHom (L.residualProductMap D m hm) := L.residualProductMap_isMonHom D m hm
local instance kernelQuotientFullGroup : GrpObj (L.residualKernelObject D m hm) := L.residualKernelGroup D m hm
local instance kernelQuotientOwnInclusionHom : IsMonHom (L.residualIdentityKernelInclusion D m hm) := GroupSchemeKernel.inclusion_isMonHom _
local instance kernelQuotientGInclusionHom : IsMonHom (L.identityKernelInclusion D m) := L.identityKernelInclusion_isMonHom D m
local instance kernelQuotientOwnInclusionMono : Mono (L.residualIdentityKernelInclusion D m hm) := GroupSchemeKernel.inclusion_mono _
local instance kernelQuotientFullInclusionMono : Mono (L.residualKernelInclusion D m hm) := GroupSchemeKernel.inclusion_mono _
local instance kernelQuotientHInclusionHom : IsMonHom (L.residualIdentityInclusion D) := L.residualIdentityInclusion_isMonHom D
local instance kernelQuotientHInclusionMono : Mono (L.residualIdentityInclusion D) := by
  letI := L.residualIdentityInclusion_open D
  exact Over.mono_of_mono_left _

theorem residualIdentityKernel_residual_identity :
    (L.residualIdentityKernelInclusion D m hm ≫ L.identityKernelInclusion D m) ≫
      L.residualProductMap D m hm = 1 := by
  have he : L.identityResidualMapToIdentity D m hm ≫ L.residualIdentityInclusion D =
      L.identityKernelInclusion D m ≫ L.residualProductMap D m hm :=
    L.identityResidualMapToIdentity_triangle D m hm
  rw [Category.assoc,← he,← Category.assoc]
  rw [show L.residualIdentityKernelInclusion D m hm ≫ L.identityResidualMapToIdentity D m hm = 1
    from GroupSchemeKernel.inclusion_identity _,MonObj.one_comp]

def residualIdentityKernelToFull : L.residualIdentityKernelObject D m hm ⟶ L.residualKernelObject D m hm :=
  GroupSchemeKernel.lift _ (L.residualIdentityKernelInclusion D m hm ≫ L.identityKernelInclusion D m)
    (L.residualIdentityKernel_residual_identity D m hm)
theorem residualIdentityKernelToFull_triangle :
    L.residualIdentityKernelToFull D m hm ≫ L.residualKernelInclusion D m hm =
      L.residualIdentityKernelInclusion D m hm ≫ L.identityKernelInclusion D m :=
  GroupSchemeKernel.lift_inclusion _ _ _
theorem residualIdentityKernelToFull_isMonHom : IsMonHom (L.residualIdentityKernelToFull D m hm) := by
  letI : IsMonHom (L.residualIdentityKernelInclusion D m hm ≫ L.identityKernelInclusion D m) :=
    CategoryTheory.instIsMonHomComp _ _
  exact GroupSchemeKernel.lift_isMonHom _ _ _

/-- A whole pair in the full-kernel/source intersection constructs
its P lift; target identity mono reflects the entire unit equation. -/
def residualIdentityFullIntersectionLift {X : Over (NaiveOrthogonal.Base (A := κ))}
    (u : X ⟶ L.residualKernelObject D m hm) (g : X ⟶ L.identityKernelObject D m)
    (hu : u ≫ L.residualKernelInclusion D m hm = g ≫ L.identityKernelInclusion D m) :
    X ⟶ L.residualIdentityKernelObject D m hm :=
  GroupSchemeKernel.lift _ g (by
    apply (cancel_mono (L.residualIdentityInclusion D)).mp
    have he : L.identityResidualMapToIdentity D m hm ≫ L.residualIdentityInclusion D =
        L.identityKernelInclusion D m ≫ L.residualProductMap D m hm :=
      L.identityResidualMapToIdentity_triangle D m hm
    rw [Category.assoc,he,← Category.assoc,← hu,Category.assoc,
      show L.residualKernelInclusion D m hm ≫ L.residualProductMap D m hm = 1
        from GroupSchemeKernel.inclusion_identity _,MonObj.comp_one,MonObj.one_comp])
theorem residualIdentityFullIntersectionLift_snd {X : Over (NaiveOrthogonal.Base (A := κ))}
    (u : X ⟶ L.residualKernelObject D m hm) (g : X ⟶ L.identityKernelObject D m) (hu) :
    L.residualIdentityFullIntersectionLift D m hm u g hu ≫ L.residualIdentityKernelInclusion D m hm = g :=
  GroupSchemeKernel.lift_inclusion _ _ _
theorem residualIdentityFullIntersectionLift_fst {X : Over (NaiveOrthogonal.Base (A := κ))}
    (u : X ⟶ L.residualKernelObject D m hm) (g : X ⟶ L.identityKernelObject D m) (hu) :
    L.residualIdentityFullIntersectionLift D m hm u g hu ≫ L.residualIdentityKernelToFull D m hm = u := by
  apply (cancel_mono (L.residualKernelInclusion D m hm)).mp
  rw [Category.assoc,L.residualIdentityKernelToFull_triangle,← Category.assoc,
    L.residualIdentityFullIntersectionLift_snd,hu]

/-- Whole nonreduced P equals the full-kernel intersection. -/
def residualIdentityFullIntersectionIso : L.residualIdentityKernelObject D m hm ≅
    pullback (L.residualKernelInclusion D m hm) (L.identityKernelInclusion D m) where
  hom := pullback.lift (L.residualIdentityKernelToFull D m hm) (L.residualIdentityKernelInclusion D m hm)
    (L.residualIdentityKernelToFull_triangle D m hm)
  inv := L.residualIdentityFullIntersectionLift D m hm (pullback.fst _ _) (pullback.snd _ _) (pullback.condition)
  hom_inv_id := by
    apply (cancel_mono (L.residualIdentityKernelInclusion D m hm)).mp
    rw [Category.assoc,L.residualIdentityFullIntersectionLift_snd,pullback.lift_snd,Category.id_comp]
  inv_hom_id := by
    apply pullback.hom_ext
    · rw [Category.assoc,pullback.lift_fst,L.residualIdentityFullIntersectionLift_fst,Category.id_comp]
    · rw [Category.assoc,pullback.lift_snd,L.residualIdentityFullIntersectionLift_snd,Category.id_comp]
theorem residualIdentityFullIntersection_isPullback :
    IsPullback (L.residualIdentityKernelToFull D m hm) (L.residualIdentityKernelInclusion D m hm)
      (L.residualKernelInclusion D m hm) (L.identityKernelInclusion D m) :=
  IsPullback.of_iso_pullback ⟨L.residualIdentityKernelToFull_triangle D m hm⟩
    (L.residualIdentityFullIntersectionIso D m hm) (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
theorem residualIdentityKernelToFull_open_closed :
    IsOpenImmersion (L.residualIdentityKernelToFull D m hm).left ∧
      IsClosedImmersion (L.residualIdentityKernelToFull D m hm).left := by
  have hs := (L.residualIdentityFullIntersection_isPullback D m hm).map (Over.forget _)
  exact ⟨MorphismProperty.of_isPullback (P := @IsOpenImmersion) hs.flip (L.identityKernelInclusion_open D m),
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) hs.flip (L.identityKernelInclusion_closed D m)⟩



/-- Equal comparison values on every scheme differ by a UNIQUE U0
point, not by a reduced substitute for the kernel. -/
theorem residualKernelQuotient_unique_difference (X : Over (NaiveOrthogonal.Base (A := κ)))
    (p q : X ⟶ L.residualIdentityKernelObject D m hm)
    (h : p ≫ L.residualIdentityKernelComparison D m hm = q ≫ L.residualIdentityKernelComparison D m hm) :
    ∃! u : X ⟶ L.reducedKernelIdentityObject D m hm,
      p * (u ≫ L.residualIdentityKernelU0Inclusion D m hm) = q := by
  let e := L.residualIdentityKernelU0Iso D m hm
  obtain ⟨u,hu,huniq⟩ := GroupKernelPair.unique_difference (L.residualIdentityKernelComparison D m hm) X p q h
  refine ⟨u ≫ e.inv,?_,?_⟩
  · have he : (u ≫ e.inv) ≫ L.residualIdentityKernelU0Inclusion D m hm =
        u ≫ GroupSchemeKernel.inclusion (L.residualIdentityKernelComparison D m hm) := by
      change (u ≫ e.inv) ≫ (e.hom ≫ _) = _
      simp only [Category.assoc,Iso.inv_hom_id_assoc]
    change p * ((u ≫ e.inv) ≫ L.residualIdentityKernelU0Inclusion D m hm) = q
    rw [he]; exact hu
  · intro v hv
    have he : v ≫ e.hom = u := huniq (v ≫ e.hom) (by
      simpa only [Category.assoc,residualIdentityKernelU0Inclusion] using hv)
    calc
      v = (v ≫ e.hom) ≫ e.inv := by simp only [Category.assoc,Iso.hom_inv_id,Category.comp_id]
      _ = u ≫ e.inv := by rw [he]

/-- Every field pullback retains the comparison as an fppf cover. -/
theorem residualKernelQuotient_field_fppf (E : Type u) [Field E] [Algebra κ E] :
    let T := Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) E)
    Flat (T.map (L.residualIdentityKernelComparison D m hm)).left ∧
      Surjective (T.map (L.residualIdentityKernelComparison D m hm)).left ∧
      LocallyOfFinitePresentation (T.map (L.residualIdentityKernelComparison D m hm)).left := by
  obtain ⟨hF,hS,hP⟩ := L.residualIdentityKernelComparison_fppf D m hm
  exact ⟨MorphismProperty.overPullbackMap (P := @Flat) _ _ hF,
    MorphismProperty.overPullbackMap (P := @Surjective) _ _ hS,
    MorphismProperty.overPullbackMap (P := @LocallyOfFinitePresentation) _ _ hP⟩

end LocalDensityMass.BasedLattice
