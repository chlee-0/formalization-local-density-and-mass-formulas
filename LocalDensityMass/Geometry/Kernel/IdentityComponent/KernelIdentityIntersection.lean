import LocalDensityMass.Geometry.Components.KernelComparison.KernelIdentityComponent
import LocalDensityMass.Geometry.Residual.ResidualKappaUnitriangular
import LocalDensityMass.Geometry.Kernel.Unipotence.IdentityKernelUnitriangular

/-! The base-intersection U ∩ Gtilde⁰, with both projections.
This does not assert that the intersection is connected or equals U⁰. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
local instance intersectionUGroup : GrpObj (L.residualReducedKernelObject D m hm) :=
  L.residualReducedKernelGroup D m hm
local instance intersectionAmbientRing : CommRing (L.componentResidueRing D m) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  exact Algebra.TensorProduct.instCommRing
local instance intersectionAmbientAlgebra : Algebra κ (L.componentResidueRing D m) := L.componentResidueRingAlgebra D m
local instance intersectionAmbientGroup : GrpObj (L.componentResidueObject D m) := L.componentResidueGroupObject D m
local instance intersectionAmbientAffineGroup : GrpObj (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) := L.componentResidueGroupObject D m
local instance intersectionAmbientIdentityAffineGroup : GrpObj (AffineEtaleReduction.affine (A := κ) (L.identityKernelRing D m)) := L.identityKernelGroup D m
local instance intersectionAmbientIdentityGroup : GrpObj (L.identityKernelObject D m) := L.identityKernelGroup D m
local instance intersectionAmbientIdentityHom : IsMonHom (L.identityKernelInclusion D m) := L.identityKernelInclusion_isMonHom D m
local instance intersectionOwnGroup : GrpObj (L.reducedKernelIdentityObject D m hm) := L.reducedKernelIdentityGroup D m hm
local instance intersectionOwnConnected : ConnectedSpace (L.reducedKernelIdentityObject D m hm).left := L.reducedKernelIdentity_connected D m hm
local instance intersectionOwnInclusionHom : IsMonHom (L.reducedKernelIdentityInclusion D m hm) := L.reducedKernelIdentityInclusion_isMonHom D m hm
local instance intersectionUHom : IsMonHom (L.residualReducedKernelSourceInclusion D m hm) := L.residualReducedKernelSourceInclusion_isMonHom D m hm


local instance intersectionPiGroup : GrpObj (L.componentTargetObject D m) := L.componentTargetGroup D m
local instance intersectionPiHom : IsMonHom (L.identityPi D m) :=
  L.residueComponentGroupMap_isMonHom D m

/-- Restrict the ambient component map to same U. -/
def reducedKernelAmbientComponentMap : L.residualReducedKernelObject D m hm ⟶
    L.componentTargetObject D m :=
  L.residualReducedKernelSourceInclusion D m hm ≫ L.identityPi D m
local instance intersectionCompositeHom : IsMonHom (L.reducedKernelAmbientComponentMap D m hm) :=
  CategoryTheory.instIsMonHomComp _ _

/-- Unit fibre in U of the ambient component map. -/
def reducedKernelIdentityIntersection :=
  GroupSchemeKernel.object (L.reducedKernelAmbientComponentMap D m hm)
def reducedKernelIdentityIntersectionGroup : GrpObj (L.reducedKernelIdentityIntersection D m hm) :=
  GroupSchemeKernel.groupObject _
def reducedKernelIdentityIntersectionInclusion :
    L.reducedKernelIdentityIntersection D m hm ⟶ L.residualReducedKernelObject D m hm :=
  GroupSchemeKernel.inclusion _
local instance intersectionGroup : GrpObj (L.reducedKernelIdentityIntersection D m hm) :=
  L.reducedKernelIdentityIntersectionGroup D m hm
local instance intersectionInclusionHom : IsMonHom (L.reducedKernelIdentityIntersectionInclusion D m hm) :=
  GroupSchemeKernel.inclusion_isMonHom _

/-- Whole kernel equation, without a pointwise image premise. -/
theorem reducedKernelIdentityIntersection_identity :
    L.reducedKernelIdentityIntersectionInclusion D m hm ≫
      L.reducedKernelAmbientComponentMap D m hm = 1 := GroupSchemeKernel.inclusion_identity _

/-- The second projection to retained Gtilde⁰. -/
def reducedKernelIdentityIntersectionToIdentity :
    L.reducedKernelIdentityIntersection D m hm ⟶ L.identityKernelObject D m :=
  Classical.choose (L.scheme_identityKernel_allScheme_factor D m _
    (L.reducedKernelIdentityIntersectionInclusion D m hm ≫
      L.residualReducedKernelSourceInclusion D m hm)
    (by rw [Category.assoc]; exact L.reducedKernelIdentityIntersection_identity D m hm))

theorem reducedKernelIdentityIntersection_triangle :
    L.reducedKernelIdentityIntersectionToIdentity D m hm ≫ L.identityKernelInclusion D m =
      L.reducedKernelIdentityIntersectionInclusion D m hm ≫
        L.residualReducedKernelSourceInclusion D m hm :=
  (Classical.choose_spec (L.scheme_identityKernel_allScheme_factor D m _ _
    (by rw [Category.assoc]; exact L.reducedKernelIdentityIntersection_identity D m hm))).1

/-- Every test pair with equal whole ambient images has a unique intersection lift. -/
def reducedKernelIdentityIntersectionLift
    {X : Over (NaiveOrthogonal.Base (A := κ))}
    (p : X ⟶ L.residualReducedKernelObject D m hm)
    (q : X ⟶ L.identityKernelObject D m)
    (h : p ≫ L.residualReducedKernelSourceInclusion D m hm = q ≫ L.identityKernelInclusion D m) :
    X ⟶ L.reducedKernelIdentityIntersection D m hm :=
  (GroupSchemeKernel.pointsEquiv (L.reducedKernelAmbientComponentMap D m hm) X).symm
    ⟨p, by
      change p ≫ (L.residualReducedKernelSourceInclusion D m hm ≫ L.identityPi D m) = 1
      rw [← Category.assoc,h,Category.assoc,L.identityKernelInclusion_identity,MonObj.comp_one]⟩

theorem reducedKernelIdentityIntersectionLift_fst
    {X : Over (NaiveOrthogonal.Base (A := κ))} (p : X ⟶ L.residualReducedKernelObject D m hm)
    (q : X ⟶ L.identityKernelObject D m) (h) :
    L.reducedKernelIdentityIntersectionLift D m hm p q h ≫
      L.reducedKernelIdentityIntersectionInclusion D m hm = p := pullback.lift_fst _ _ _

local instance intersectionOldClosed : IsClosedImmersion (L.identityKernelInclusion D m).left :=
  L.identityKernelInclusion_closed D m
local instance intersectionUnitClosed : IsClosedImmersion η[L.componentTargetObject D m].left := GroupSchemeKernel.unit_closed
local instance intersectionUnitMono : Mono η[L.componentTargetObject D m] := Over.mono_of_mono_left _
local instance intersectionIdentityMono : Mono (L.identityKernelInclusion D m) :=
  Over.mono_of_mono_left _
local instance intersectionInclusionMono : Mono (L.reducedKernelIdentityIntersectionInclusion D m hm) :=
  inferInstanceAs (Mono (pullback.fst (L.reducedKernelAmbientComponentMap D m hm) _))

theorem reducedKernelIdentityIntersectionLift_snd
    {X : Over (NaiveOrthogonal.Base (A := κ))} (p : X ⟶ L.residualReducedKernelObject D m hm)
    (q : X ⟶ L.identityKernelObject D m) (h) :
    L.reducedKernelIdentityIntersectionLift D m hm p q h ≫
      L.reducedKernelIdentityIntersectionToIdentity D m hm = q := by
  apply (cancel_mono (L.identityKernelInclusion D m)).mp
  rw [Category.assoc,L.reducedKernelIdentityIntersection_triangle,← Category.assoc,
    L.reducedKernelIdentityIntersectionLift_fst,h]

/-- Isomorphism to the pullback of both inclusions. -/
def reducedKernelIdentityIntersectionPullbackIso :
    L.reducedKernelIdentityIntersection D m hm ≅
      pullback (L.residualReducedKernelSourceInclusion D m hm) (L.identityKernelInclusion D m) where
  hom := pullback.lift (L.reducedKernelIdentityIntersectionInclusion D m hm)
    (L.reducedKernelIdentityIntersectionToIdentity D m hm)
    (L.reducedKernelIdentityIntersection_triangle D m hm).symm
  inv := L.reducedKernelIdentityIntersectionLift D m hm (pullback.fst _ _)
    (pullback.snd _ _) (pullback.condition)
  hom_inv_id := by
    apply (cancel_mono (L.reducedKernelIdentityIntersectionInclusion D m hm)).mp
    rw [Category.assoc,L.reducedKernelIdentityIntersectionLift_fst,pullback.lift_fst,Category.id_comp]
  inv_hom_id := by
    apply pullback.hom_ext
    · rw [Category.assoc,pullback.lift_fst,L.reducedKernelIdentityIntersectionLift_fst,Category.id_comp]
    · rw [Category.assoc,pullback.lift_snd,L.reducedKernelIdentityIntersectionLift_snd,Category.id_comp]

/-- Both entire projections form a true categorical intersection square. -/
theorem reducedKernelIdentityIntersection_isPullback :
    IsPullback (L.reducedKernelIdentityIntersectionInclusion D m hm)
      (L.reducedKernelIdentityIntersectionToIdentity D m hm)
      (L.residualReducedKernelSourceInclusion D m hm) (L.identityKernelInclusion D m) :=
  IsPullback.of_iso_pullback ⟨(L.reducedKernelIdentityIntersection_triangle D m hm).symm⟩
    (L.reducedKernelIdentityIntersectionPullbackIso D m hm)
    (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)

/-- The whole scheme intersection, retaining both scheme projections. -/
theorem reducedKernelIdentityIntersection_scheme_isPullback :
    IsPullback (L.reducedKernelIdentityIntersectionInclusion D m hm).left
      (L.reducedKernelIdentityIntersectionToIdentity D m hm).left
      (L.residualReducedKernelSourceInclusion D m hm).left (L.identityKernelInclusion D m).left :=
  (L.reducedKernelIdentityIntersection_isPullback D m hm).map (Over.forget _)

theorem reducedKernelIdentityIntersectionInclusion_open :
    IsOpenImmersion (L.reducedKernelIdentityIntersectionInclusion D m hm).left :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    (L.reducedKernelIdentityIntersection_scheme_isPullback D m hm).flip
    (L.identityKernelInclusion_open D m)

theorem reducedKernelIdentityIntersectionInclusion_closed :
    IsClosedImmersion (L.reducedKernelIdentityIntersectionInclusion D m hm).left :=
  GroupSchemeKernel.inclusion_closed _

/-- Intersection Smoothness follows from its open inclusion into same U. -/
theorem reducedKernelIdentityIntersection_smooth :
    Smooth (L.reducedKernelIdentityIntersection D m hm).hom := by
  letI := L.reducedKernelIdentityIntersectionInclusion_open D m hm
  letI := L.residualReducedKernelProjection_smooth D m hm
  have he : (L.reducedKernelIdentityIntersectionInclusion D m hm).left ≫
      (L.residualReducedKernelObject D m hm).hom =
        (L.reducedKernelIdentityIntersection D m hm).hom :=
    (L.reducedKernelIdentityIntersectionInclusion D m hm).w
  rw [← he]
  infer_instance

/-- All scheme tests see the ambient-component kernel group. -/
def reducedKernelIdentityIntersectionPoints (X : Over (NaiveOrthogonal.Base (A := κ))) :=
  GroupSchemeKernel.pointsMulEquiv (L.reducedKernelAmbientComponentMap D m hm) X

theorem reducedKernelIdentityIntersection_normal (X : Over (NaiveOrthogonal.Base (A := κ))) :
    (GroupSchemeKernel.pointHom (L.reducedKernelAmbientComponentMap D m hm) X).ker.Normal := inferInstance

/-- U⁰ maps to the intersection with both projections. -/
def reducedKernelIdentityToIntersection :
    L.reducedKernelIdentityObject D m hm ⟶ L.reducedKernelIdentityIntersection D m hm :=
  L.reducedKernelIdentityIntersectionLift D m hm
    (L.reducedKernelIdentityInclusion D m hm) (L.reducedKernelIdentityToIdentity D m hm)
    (L.reducedKernelIdentityToIdentity_triangle D m hm).symm

theorem reducedKernelIdentityToIntersection_fst :
    L.reducedKernelIdentityToIntersection D m hm ≫
      L.reducedKernelIdentityIntersectionInclusion D m hm =
        L.reducedKernelIdentityInclusion D m hm := L.reducedKernelIdentityIntersectionLift_fst D m hm _ _ _

theorem reducedKernelIdentityToIntersection_snd :
    L.reducedKernelIdentityToIntersection D m hm ≫
      L.reducedKernelIdentityIntersectionToIdentity D m hm =
        L.reducedKernelIdentityToIdentity D m hm := L.reducedKernelIdentityIntersectionLift_snd D m hm _ _ _

/-- Genuine group laws of the positive intersection inclusion, reflected by the kernel mono. -/
theorem reducedKernelIdentityToIntersection_isMonHom :
    IsMonHom (L.reducedKernelIdentityToIntersection D m hm) := by
  constructor
  · apply (cancel_mono (L.reducedKernelIdentityIntersectionInclusion D m hm)).mp
    rw [Category.assoc,L.reducedKernelIdentityToIntersection_fst,IsMonHom.one_hom,IsMonHom.one_hom]
  · apply (cancel_mono (L.reducedKernelIdentityIntersectionInclusion D m hm)).mp
    rw [Category.assoc,L.reducedKernelIdentityToIntersection_fst,IsMonHom.mul_hom,
      Category.assoc,IsMonHom.mul_hom,← Category.assoc,tensorHom_comp_tensorHom,
      L.reducedKernelIdentityToIntersection_fst]

/-- Both intersection projections are base-group maps. -/
theorem reducedKernelIdentityIntersectionInclusion_isMonHom :
    IsMonHom (L.reducedKernelIdentityIntersectionInclusion D m hm) :=
  GroupSchemeKernel.inclusion_isMonHom _

theorem reducedKernelIdentityIntersectionToIdentity_isMonHom :
    IsMonHom (L.reducedKernelIdentityIntersectionToIdentity D m hm) := by
  constructor
  · apply (cancel_mono (L.identityKernelInclusion D m)).mp
    rw [Category.assoc,L.reducedKernelIdentityIntersection_triangle,
      IsMonHom.one_hom,IsMonHom.one_hom]
  · apply (cancel_mono (L.identityKernelInclusion D m)).mp
    calc
      (μ ≫ L.reducedKernelIdentityIntersectionToIdentity D m hm) ≫ L.identityKernelInclusion D m =
          μ ≫ (L.reducedKernelIdentityIntersectionInclusion D m hm ≫
            L.residualReducedKernelSourceInclusion D m hm) := by
        rw [Category.assoc,L.reducedKernelIdentityIntersection_triangle]
      _ = ((L.reducedKernelIdentityIntersectionInclusion D m hm ≫ L.residualReducedKernelSourceInclusion D m hm) ⊗ₘ
          (L.reducedKernelIdentityIntersectionInclusion D m hm ≫ L.residualReducedKernelSourceInclusion D m hm)) ≫ μ := IsMonHom.mul_hom _
      _ = ((L.reducedKernelIdentityIntersectionToIdentity D m hm ⊗ₘ
          L.reducedKernelIdentityIntersectionToIdentity D m hm) ≫ μ) ≫ L.identityKernelInclusion D m := by
        rw [Category.assoc,IsMonHom.mul_hom,← Category.assoc,tensorHom_comp_tensorHom,
          L.reducedKernelIdentityIntersection_triangle]

/-- Full pair lifting is unique on every test, including nonreduced tests. -/
theorem reducedKernelIdentityIntersectionLift_unique
    {X : Over (NaiveOrthogonal.Base (A := κ))} (p : X ⟶ L.residualReducedKernelObject D m hm)
    (q : X ⟶ L.identityKernelObject D m) (h)
    (r : X ⟶ L.reducedKernelIdentityIntersection D m hm)
    (hr : r ≫ L.reducedKernelIdentityIntersectionInclusion D m hm = p) :
    r = L.reducedKernelIdentityIntersectionLift D m hm p q h := by
  apply (cancel_mono (L.reducedKernelIdentityIntersectionInclusion D m hm)).mp
  rw [hr,L.reducedKernelIdentityIntersectionLift_fst]

/-- Closed subgroup geometry, derived from same U. -/
theorem reducedKernelIdentityIntersection_geometry :
    IsAffine (L.reducedKernelIdentityIntersection D m hm).left ∧
      LocallyOfFiniteType (L.reducedKernelIdentityIntersection D m hm).hom := by
  letI := (L.residualReducedKernel_geometry D m hm).1
  letI := (L.residualReducedKernel_geometry D m hm).2.1
  exact GroupSchemeKernel.geometry _

/-- The intersection also has its residue field closed group embedding. -/
theorem reducedKernelIdentityIntersection_unitriangular :
    Unitriangular.HasClosedGroupEmbedding (L.reducedKernelIdentityIntersection D m hm) := by
  obtain ⟨N,f,hf,hg⟩ := L.reducedKernel_unitriangular D m hm
  letI := Unitriangular.groupObject κ N
  letI := hg
  letI := hf
  letI := L.reducedKernelIdentityIntersectionInclusion_closed D m hm
  refine ⟨N,L.reducedKernelIdentityIntersectionInclusion D m hm ≫ f,?_,CategoryTheory.instIsMonHomComp _ _⟩
  change IsClosedImmersion (_ ≫ _)
  infer_instance

end LocalDensityMass.BasedLattice
