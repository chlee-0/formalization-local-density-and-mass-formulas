import LocalDensityMass.Geometry.Residual.GeometricReductivity
import LocalDensityMass.Geometry.Kernel.SchemeKernel.ResidualKernelFiniteness
import LocalDensityMass.Geometry.Residual.ResidualIdentityFlatness

/-! The same U⁰ is the maximum smooth connected closed
normal rational-unipotent subgroup of the same Gtilde⁰. Closed-field
point lifts transport normal images; whole reduced and connected scheme
factorizations then construct the unique group lift. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory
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
local instance radicalGGroup : GrpObj (L.identityKernelObject D m) :=
  L.identityKernelGroup D m
local instance radicalGAffineGroup : GrpObj
    (AffineEtaleReduction.affine (A := κ) (L.identityKernelRing D m)) :=
  L.identityKernelGroup D m
local instance radicalHGroup : GrpObj (L.residualIdentityObject D) :=
  L.residualIdentityGroup D
local instance radicalNGroup : GrpObj (L.reducedKernelIdentityObject D m hm) :=
  L.reducedKernelIdentityGroup D m hm
local instance radicalUGroup : GrpObj (L.residualReducedKernelObject D m hm) :=
  L.residualReducedKernelGroup D m hm
local instance radicalGAffine : IsAffine (L.identityKernelObject D m).left :=
  inferInstanceAs (IsAffine (Spec (CommRingCat.of (L.identityKernelRing D m))))
include hm in
def radicalGFT : LocallyOfFiniteType (L.identityKernelObject D m).hom := by
  letI := L.identityKernelProjection_smooth D m hm
  infer_instance
local instance radicalHAffine : IsAffine (L.residualIdentityObject D).left :=
  (L.residualIdentity_geometry D).1
local instance radicalHFT : LocallyOfFiniteType (L.residualIdentityObject D).hom :=
  (L.residualIdentity_geometry D).2
local instance radicalPhiHom : IsMonHom (L.identityResidualMapToIdentity D m hm) :=
  L.identityResidualMapToIdentity_isMonHom D m hm
local instance radicalNInclusionHom : IsMonHom (L.reducedKernelIdentityToIdentity D m hm) :=
  L.reducedKernelIdentityToIdentity_isMonHom D m hm
local instance radicalNInclusionClosed : IsClosedImmersion
    (L.reducedKernelIdentityToIdentity D m hm).left :=
  L.reducedKernelIdentityToIdentity_closed D m hm
local instance radicalNInclusionMono : Mono (L.reducedKernelIdentityToIdentity D m hm) :=
  Over.mono_of_mono_left _

/-- U⁰, with its inclusion and every-test normality. -/
def reducedKernelIdentityNormalUnipotentSubgroup :
    SchemeLinear.NormalUnipotentSubgroup (L.identityKernelObject D m) where
  object := L.reducedKernelIdentityObject D m hm
  group := L.reducedKernelIdentityGroup D m hm
  inclusion := L.reducedKernelIdentityToIdentity D m hm
  group_hom := L.reducedKernelIdentityToIdentity_isMonHom D m hm
  closed := L.reducedKernelIdentityToIdentity_closed D m hm
  affine := inferInstanceAs (IsAffine (Spec (CommRingCat.of (L.reducedKernelIdentityRing D m hm))))
  smooth := L.reducedKernelIdentity_smooth D m hm
  connected := L.reducedKernelIdentity_connected D m hm
  unipotent := L.reducedKernelIdentity_unipotent D m hm
  normal := L.reducedKernelIdentityToIdentity_normal D m hm

/-- Scheme-surjectivity gives closure-valued point lifts of same phi⁰.
This makes no assertion of surjectivity on general scheme tests. -/
theorem identityResidualMapToIdentity_closure_points_surjective :
    Function.Surjective (GroupSchemeKernel.pointHom
      (L.identityResidualMapToIdentity D m hm)
      (AffineEtaleReduction.affine (A := κ) (AlgebraicClosure κ))) := by
  letI := L.radicalGFT D m hm
  letI := L.identityResidualMapToIdentity_surjective D m hm
  exact AffineGeometricFinite.closure_points_surjective _

variable (M : SchemeLinear.NormalUnipotentSubgroup (L.identityKernelObject D m))

/-- True closed-field point lifts transport normality of the subgroup
image through the residual identity map. -/
theorem identityNormalUnipotent_residual_normal :
    (GroupSchemeKernel.pointHom (M.inclusion ≫ L.identityResidualMapToIdentity D m hm)
      (AffineEtaleReduction.affine (A := κ) (AlgebraicClosure κ))).range.Normal := by
  let X := AffineEtaleReduction.affine (A := κ) (AlgebraicClosure κ)
  have he : GroupSchemeKernel.pointHom (M.inclusion ≫ L.identityResidualMapToIdentity D m hm) X =
      (GroupSchemeKernel.pointHom (L.identityResidualMapToIdentity D m hm) X).comp
        (GroupSchemeKernel.pointHom M.inclusion X) := by
    ext p
    exact (Category.assoc _ _ _).symm
  rw [he,MonoidHom.range_comp]
  exact Subgroup.Normal.map (M.normal X) _
    (L.identityResidualMapToIdentity_closure_points_surjective D m hm)

/-- H0 exclusion kills the entire residual map of each base
normal unipotent subgroup. No image subgroup scheme is postulated. -/
theorem identityNormalUnipotent_residual_eq_one :
    M.inclusion ≫ L.identityResidualMapToIdentity D m hm = 1 :=
  L.residualIdentity_smooth_unipotent_normal_eq_one D M.object M.unipotent _
    (L.identityNormalUnipotent_residual_normal D m hm M)

local instance radicalPGroup : GrpObj (L.residualIdentityKernelObject D m hm) :=
  L.residualIdentityKernelGroup D m hm
local instance radicalAmbientRing : CommRing (L.componentResidueRing D m) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  exact Algebra.TensorProduct.instCommRing
local instance radicalAmbientAlgebra : Algebra κ (L.componentResidueRing D m) :=
  L.componentResidueRingAlgebra D m
local instance radicalAmbientGroup : GrpObj (L.componentResidueObject D m) :=
  L.componentResidueGroupObject D m
local instance radicalAmbientAffineGroup : GrpObj
    (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) :=
  L.componentResidueGroupObject D m
local instance radicalGInclusionHom : IsMonHom (L.identityKernelInclusion D m) :=
  L.identityKernelInclusion_isMonHom D m
local instance radicalGInclusionMono : Mono (L.identityKernelInclusion D m) := by
  letI := L.identityKernelInclusion_open D m
  exact Over.mono_of_mono_left _
local instance radicalUInclusionHom : IsMonHom (L.residualReducedKernelSourceInclusion D m hm) :=
  L.residualReducedKernelSourceInclusion_isMonHom D m hm
local instance radicalUInclusionMono : Mono (L.residualReducedKernelSourceInclusion D m hm) := by
  letI := L.residualReducedKernelSourceInclusion_closed D m hm
  exact Over.mono_of_mono_left _
local instance radicalNToUHom : IsMonHom (L.reducedKernelIdentityInclusion D m hm) :=
  L.reducedKernelIdentityInclusion_isMonHom D m hm
local instance radicalNToUOpen : IsOpenImmersion (L.reducedKernelIdentityInclusion D m hm).left :=
  L.reducedKernelIdentityInclusion_open D m hm
local instance radicalNToUClosed : IsClosedImmersion (L.reducedKernelIdentityInclusion D m hm).left :=
  L.reducedKernelIdentityInclusion_closed D m hm
local instance radicalMReduced : IsReduced M.object.left := AffineReducedField.smooth_reduced M.object

/-- Whole H0 triviality gives a same full-kernel lift. -/
def identityNormalUnipotentToKernel : M.object ⟶ L.residualIdentityKernelObject D m hm :=
  GroupSchemeKernel.lift _ M.inclusion
    (L.identityNormalUnipotent_residual_eq_one D m hm M)

theorem identityNormalUnipotentToKernel_triangle :
    L.identityNormalUnipotentToKernel D m hm M ≫
      L.residualIdentityKernelInclusion D m hm = M.inclusion :=
  GroupSchemeKernel.lift_inclusion _ _ _

/-- Smooth test reducedness lifts the entire map to same U, by its
nilradical quotient. The ambient triangle is retained. -/
def identityNormalUnipotentToReduced : M.object ⟶ L.residualReducedKernelObject D m hm :=
  L.residualKernelReducedPointHom D m hm M.object
    (L.identityNormalUnipotentToKernel D m hm M)

theorem identityNormalUnipotentToReduced_triangle :
    L.identityNormalUnipotentToReduced D m hm M ≫
      L.residualReducedKernelSourceInclusion D m hm =
        M.inclusion ≫ L.identityKernelInclusion D m := by
  rw [identityNormalUnipotentToReduced,
    L.residualKernelReducedPointHom_comp_inclusion D m hm M.object,
    L.identityNormalUnipotentToKernel_triangle D m hm M]

theorem identityNormalUnipotentToReduced_isMonHom :
    IsMonHom (L.identityNormalUnipotentToReduced D m hm M) :=
  GroupSchemeKernel.factor_isMonHom (L.residualReducedKernelSourceInclusion D m hm)
    (M.inclusion ≫ L.identityKernelInclusion D m) _
    (L.identityNormalUnipotentToReduced_triangle D m hm M)

local instance radicalToReducedHom : IsMonHom (L.identityNormalUnipotentToReduced D m hm M) :=
  L.identityNormalUnipotentToReduced_isMonHom D m hm M

/-- Connected test geometry and the true clopen U⁰ inclusion construct
the whole base-factor, with its group laws. -/
def identityNormalUnipotentFactor : M.object ⟶ L.reducedKernelIdentityObject D m hm :=
  ConnectedOpenSubgroup.factor (L.reducedKernelIdentityInclusion D m hm)
    (L.identityNormalUnipotentToReduced D m hm M)

theorem identityNormalUnipotentFactor_reduced_triangle :
    L.identityNormalUnipotentFactor D m hm M ≫
      L.reducedKernelIdentityInclusion D m hm =
        L.identityNormalUnipotentToReduced D m hm M :=
  ConnectedOpenSubgroup.factor_triangle _ _

theorem identityNormalUnipotentFactor_isMonHom :
    IsMonHom (L.identityNormalUnipotentFactor D m hm M) :=
  ConnectedOpenSubgroup.factor_isMonHom _ _

/-- The factor retains the entire same Gtilde⁰ subgroup triangle. -/
theorem identityNormalUnipotentFactor_triangle :
    L.identityNormalUnipotentFactor D m hm M ≫
      L.reducedKernelIdentityToIdentity D m hm = M.inclusion := by
  apply (cancel_mono (L.identityKernelInclusion D m)).mp
  rw [Category.assoc,L.reducedKernelIdentityToIdentity_triangle D m hm,
    ← Category.assoc,L.identityNormalUnipotentFactor_reduced_triangle D m hm M,
    L.identityNormalUnipotentToReduced_triangle D m hm M]

/-- The factor is itself a closed subgroup inclusion, reflected from
the whole closed inclusion into Gtilde⁰. -/
theorem identityNormalUnipotentFactor_closed :
    IsClosedImmersion (L.identityNormalUnipotentFactor D m hm M).left := by
  have he : (L.identityNormalUnipotentFactor D m hm M).left ≫
      (L.reducedKernelIdentityToIdentity D m hm).left = M.inclusion.left :=
    congrArg (fun f => f.left) (L.identityNormalUnipotentFactor_triangle D m hm M)
  haveI : IsClosedImmersion ((L.identityNormalUnipotentFactor D m hm M).left ≫
      (L.reducedKernelIdentityToIdentity D m hm).left) := by
    rw [he]
    infer_instance
  exact IsClosedImmersion.of_comp_isClosedImmersion
    (L.identityNormalUnipotentFactor D m hm M).left
    (L.reducedKernelIdentityToIdentity D m hm).left

/-- Every residue field scheme test retains a unique whole U⁰ lift of each
subgroup point. This is containment, not surjectivity of phi⁰. -/
theorem identityNormalUnipotent_allScheme_factor
    (X : Over (NaiveOrthogonal.Base (A := κ))) (p : X ⟶ M.object) :
    ∃! q : X ⟶ L.reducedKernelIdentityObject D m hm,
      q ≫ L.reducedKernelIdentityToIdentity D m hm = p ≫ M.inclusion := by
  refine ⟨p ≫ L.identityNormalUnipotentFactor D m hm M,?_,?_⟩
  · change (p ≫ L.identityNormalUnipotentFactor D m hm M) ≫
      L.reducedKernelIdentityToIdentity D m hm = p ≫ M.inclusion
    rw [Category.assoc,L.identityNormalUnipotentFactor_triangle D m hm M]
  · intro q hq
    apply (cancel_mono (L.reducedKernelIdentityToIdentity D m hm)).mp
    rw [hq,Category.assoc,L.identityNormalUnipotentFactor_triangle D m hm M]

/-- U⁰ has the radical maximum unique group factorization
property among residue field smooth connected closed normal unipotent
subgroups of same Gtilde⁰. No radical-existence certificate is received. -/
theorem reducedKernelIdentity_isUnipotentRadical :
    SchemeLinear.IsUnipotentRadical
      (L.reducedKernelIdentityNormalUnipotentSubgroup D m hm) := by
  intro M
  refine ⟨L.identityNormalUnipotentFactor D m hm M,
    ⟨L.identityNormalUnipotentFactor_isMonHom D m hm M,
      L.identityNormalUnipotentFactor_triangle D m hm M⟩,?_⟩
  intro f hf
  apply (cancel_mono (L.reducedKernelIdentityToIdentity D m hm)).mp
  exact hf.2.trans (L.identityNormalUnipotentFactor_triangle D m hm M).symm

end LocalDensityMass.BasedLattice
