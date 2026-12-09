import LocalDensityMass.Foundations.Unipotence.GeometricUnipotenceFromOrders
import LocalDensityMass.Geometry.Kernel.SchemeKernel.ResidualKernelFiniteness
import LocalDensityMass.Geometry.Kernel.Unipotence.KernelIdentityUnipotence
import LocalDensityMass.Geometry.Residual.GeometricReductivity
import LocalDensityMass.Geometry.Residual.ResidualIdentityFlatness

/-! Receiving-field normal unipotent subgroups factor through the
 scalar fibre of same U⁰. No subgroup model over kappa is assumed.
Whole arbitrary-test scalar maps retain both subgroup triangles. -/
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
local instance geometricRadicalGGroup : GrpObj (L.identityKernelObject D m) :=
  L.identityKernelGroup D m
local instance geometricRadicalGAffineGroup : GrpObj
    (AffineEtaleReduction.affine (A := κ) (L.identityKernelRing D m)) :=
  L.identityKernelGroup D m
local instance geometricRadicalHGroup : GrpObj (L.residualIdentityObject D) :=
  L.residualIdentityGroup D
local instance geometricRadicalNGroup : GrpObj (L.reducedKernelIdentityObject D m hm) :=
  L.reducedKernelIdentityGroup D m hm
local instance geometricRadicalUGroup : GrpObj (L.residualReducedKernelObject D m hm) :=
  L.residualReducedKernelGroup D m hm
local instance geometricRadicalGAffine : IsAffine (L.identityKernelObject D m).left :=
  inferInstanceAs (IsAffine (Spec (CommRingCat.of (L.identityKernelRing D m))))
include hm in
def geometricRadicalGFT : LocallyOfFiniteType (L.identityKernelObject D m).hom := by
  letI := L.identityKernelProjection_smooth D m hm
  infer_instance
local instance geometricRadicalHAffine : IsAffine (L.residualIdentityObject D).left :=
  (L.residualIdentity_geometry D).1
local instance geometricRadicalHFT : LocallyOfFiniteType (L.residualIdentityObject D).hom :=
  (L.residualIdentity_geometry D).2
local instance geometricRadicalPhiHom : IsMonHom (L.identityResidualMapToIdentity D m hm) :=
  L.identityResidualMapToIdentity_isMonHom D m hm
local instance geometricRadicalNInclusionHom : IsMonHom (L.reducedKernelIdentityToIdentity D m hm) :=
  L.reducedKernelIdentityToIdentity_isMonHom D m hm
local instance geometricRadicalNInclusionClosed : IsClosedImmersion
    (L.reducedKernelIdentityToIdentity D m hm).left :=
  L.reducedKernelIdentityToIdentity_closed D m hm
local instance geometricRadicalNInclusionMono : Mono (L.reducedKernelIdentityToIdentity D m hm) :=
  Over.mono_of_mono_left _

local instance geometricRadicalPGroup : GrpObj (L.residualIdentityKernelObject D m hm) :=
  L.residualIdentityKernelGroup D m hm
local instance geometricRadicalAmbientRing : CommRing (L.componentResidueRing D m) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  exact Algebra.TensorProduct.instCommRing
local instance geometricRadicalAmbientAlgebra : Algebra κ (L.componentResidueRing D m) :=
  L.componentResidueRingAlgebra D m
local instance geometricRadicalAmbientGroup : GrpObj (L.componentResidueObject D m) :=
  L.componentResidueGroupObject D m
local instance geometricRadicalAmbientAffineGroup : GrpObj
    (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) :=
  L.componentResidueGroupObject D m
local instance geometricRadicalGInclusionHom : IsMonHom (L.identityKernelInclusion D m) :=
  L.identityKernelInclusion_isMonHom D m
local instance geometricRadicalGInclusionMono : Mono (L.identityKernelInclusion D m) := by
  letI := L.identityKernelInclusion_open D m
  exact Over.mono_of_mono_left _
local instance geometricRadicalUInclusionHom : IsMonHom (L.residualReducedKernelSourceInclusion D m hm) :=
  L.residualReducedKernelSourceInclusion_isMonHom D m hm
local instance geometricRadicalUInclusionMono : Mono (L.residualReducedKernelSourceInclusion D m hm) := by
  letI := L.residualReducedKernelSourceInclusion_closed D m hm
  exact Over.mono_of_mono_left _
local instance geometricRadicalNToUHom : IsMonHom (L.reducedKernelIdentityInclusion D m hm) :=
  L.reducedKernelIdentityInclusion_isMonHom D m hm
local instance geometricRadicalNToUOpen : IsOpenImmersion (L.reducedKernelIdentityInclusion D m hm).left :=
  L.reducedKernelIdentityInclusion_open D m hm
local instance geometricRadicalNToUClosed : IsClosedImmersion (L.reducedKernelIdentityInclusion D m hm).left :=
  L.reducedKernelIdentityInclusion_closed D m hm

variable (K : Type u) [Field K] [Algebra κ K] [Algebra.IsAlgebraic κ K] [IsAlgClosed K]
local instance geometricRadicalFieldGGroup : GrpObj (((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K))).obj (L.identityKernelObject D m)) := Functor.grpObjObj
local instance geometricRadicalFieldHGroup : GrpObj (((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K))).obj (L.residualIdentityObject D)) := Functor.grpObjObj
local instance geometricRadicalFieldNGroup : GrpObj (((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K))).obj (L.reducedKernelIdentityObject D m hm)) := Functor.grpObjObj
local instance geometricRadicalFieldPhiHom : IsMonHom (((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K))).map (L.identityResidualMapToIdentity D m hm)) := inferInstance
local instance geometricRadicalFieldNHom : IsMonHom (((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K))).map (L.reducedKernelIdentityToIdentity D m hm)) := inferInstance
local instance geometricRadicalFieldNClosed : IsClosedImmersion (((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K))).map (L.reducedKernelIdentityToIdentity D m hm)).left :=
  MorphismProperty.overPullbackMap (P := @IsClosedImmersion) _ _ inferInstance
local instance geometricRadicalFieldNMono : Mono (((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K))).map (L.reducedKernelIdentityToIdentity D m hm)) := Over.mono_of_mono_left _

omit [Algebra.IsAlgebraic κ K] in
/-- Receiving-field phi⁰ point lifts use true scheme-surjectivity and
finite-type geometry, and are only asserted over the closed receiving field. -/
theorem identityResidualField_points_surjective :
    Function.Surjective (GroupSchemeKernel.pointHom (((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K))).map (L.identityResidualMapToIdentity D m hm))
      (AffineEtaleReduction.affine (A := K) K)) := by
  letI := L.geometricRadicalGFT D m hm
  letI := (GeometricComponentModel.field_geometry (K := K) (L.identityKernelObject D m)).1
  letI := (GeometricComponentModel.field_geometry (K := K) (L.identityKernelObject D m)).2
  letI := (GeometricComponentModel.field_geometry (K := K) (L.residualIdentityObject D)).1
  letI := (L.residualIdentityMaps_field_flat_surjective D m hm K).1.2
  exact AffineGeometricFinite.closed_field_points_surjective _

variable (M : SchemeLinear.NormalUnipotentSubgroup (((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K))).obj (L.identityKernelObject D m)))

omit [Algebra.IsAlgebraic κ K] in
/-- Normal images transport through the receiving-field source and
target point groups, with closed-field point lifts. -/
theorem identityGeometricNormalUnipotent_residual_normal :
    (GroupSchemeKernel.pointHom (M.inclusion ≫ ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K))).map (L.identityResidualMapToIdentity D m hm))
      (AffineEtaleReduction.affine (A := K) K)).range.Normal := by
  let X := AffineEtaleReduction.affine (A := K) K
  have he : GroupSchemeKernel.pointHom (M.inclusion ≫ ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K))).map (L.identityResidualMapToIdentity D m hm)) X =
      (GroupSchemeKernel.pointHom (((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K))).map (L.identityResidualMapToIdentity D m hm)) X).comp (GroupSchemeKernel.pointHom M.inclusion X) := by
    ext p
    exact (Category.assoc _ _ _).symm
  rw [he,MonoidHom.range_comp]
  exact Subgroup.Normal.map (M.normal X) _
    (L.identityResidualField_points_surjective D m hm K)

/-- The whole geometric residual composite is trivial even when M is defined
only over K. Its unipotence and normality are the ordinary subgroup data. -/
theorem identityGeometricNormalUnipotent_residual_eq_one :
    M.inclusion ≫ ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K))).map (L.identityResidualMapToIdentity D m hm) = 1 :=
  L.residualIdentity_geometric_smooth_unipotent_normal_eq_one D (K := K) M.object M.unipotent _
    (L.identityGeometricNormalUnipotent_residual_normal D m hm K M)

/-- The receiving-field subgroup is used as a base-TEST,
without asserting an residue field group structure or subgroup descent. -/
abbrev identityGeometricNormalUnipotentTest : Over (NaiveOrthogonal.Base (A := κ)) :=
  Over.mk (M.object.hom ≫ (GroupFiberNeighborhood.scalarBaseMap (A := κ) K))

local instance geometricRadicalTestReduced : IsReduced
    (L.identityGeometricNormalUnipotentTest D m K M).left :=
  AffineReducedField.smooth_reduced M.object
local instance geometricRadicalTestConnected : ConnectedSpace
    (L.identityGeometricNormalUnipotentTest D m K M).left := M.connected

/-- Whole first projection of the TRUE scalar subgroup inclusion. -/
def identityGeometricNormalUnipotentPoint :
    L.identityGeometricNormalUnipotentTest D m K M ⟶ (L.identityKernelObject D m) :=
  ScalarFiber.testPointToBase (GroupFiberNeighborhood.scalarBaseMap (A := κ) K) (L.identityKernelObject D m) M.object M.inclusion

theorem identityGeometricNormalUnipotentPoint_residual :
    L.identityGeometricNormalUnipotentPoint D m K M ≫ (L.identityResidualMapToIdentity D m hm) = 1 := by
  rw [identityGeometricNormalUnipotentPoint,
    ← ScalarFiber.testPointToBase_postcomp,
    L.identityGeometricNormalUnipotent_residual_eq_one D m hm K M]
  exact (ScalarFiber.testPointsMulEquiv (GroupFiberNeighborhood.scalarBaseMap (A := κ) K) (L.residualIdentityObject D) M.object).map_one

/-- The unit pullback lifts the entire underlying test to the full kernel. No point-surjectivity or group descent premise is used. -/
def identityGeometricNormalUnipotentToKernel :
    L.identityGeometricNormalUnipotentTest D m K M ⟶
      L.residualIdentityKernelObject D m hm :=
  GroupSchemeKernel.lift _ (L.identityGeometricNormalUnipotentPoint D m K M)
    (L.identityGeometricNormalUnipotentPoint_residual D m hm K M)

theorem identityGeometricNormalUnipotentToKernel_triangle :
    L.identityGeometricNormalUnipotentToKernel D m hm K M ≫
      L.residualIdentityKernelInclusion D m hm =
        L.identityGeometricNormalUnipotentPoint D m K M :=
  GroupSchemeKernel.lift_inclusion _ _ _

/-- Smooth M has reduced global sections. The nilradical
quotient therefore lifts its whole map to same U. -/
def identityGeometricNormalUnipotentToReduced :
    L.identityGeometricNormalUnipotentTest D m K M ⟶
      L.residualReducedKernelObject D m hm :=
  L.residualKernelReducedPointHom D m hm _
    (L.identityGeometricNormalUnipotentToKernel D m hm K M)

theorem identityGeometricNormalUnipotentToReduced_triangle :
    L.identityGeometricNormalUnipotentToReduced D m hm K M ≫
      L.residualReducedKernelSourceInclusion D m hm =
        L.identityGeometricNormalUnipotentPoint D m K M ≫ L.identityKernelInclusion D m := by
  rw [identityGeometricNormalUnipotentToReduced,
    L.residualKernelReducedPointHom_comp_inclusion,
    L.identityGeometricNormalUnipotentToKernel_triangle]

/-- The receiving-field group unit anchors the connected underlying
base-test. This does not put a kappa-group structure on that test. -/
def identityGeometricNormalUnipotentAnchor :
    Over.mk (GroupFiberNeighborhood.scalarBaseMap (A := κ) K) ⟶
      L.identityGeometricNormalUnipotentTest D m K M :=
  Over.homMk η[M.object].left (by
    change η[M.object].left ≫ (M.object.hom ≫ _) = _
    have h : η[M.object].left ≫ M.object.hom = 𝟙 _ := η[M.object].w
    rw [← Category.assoc,h,Category.id_comp]
    rfl)

theorem identityGeometricNormalUnipotentAnchor_reduced :
    L.identityGeometricNormalUnipotentAnchor D m K M ≫
      L.identityGeometricNormalUnipotentToReduced D m hm K M = 1 := by
  apply (cancel_mono (L.residualReducedKernelSourceInclusion D m hm)).mp
  rw [Category.assoc,L.identityGeometricNormalUnipotentToReduced_triangle,
    ← Category.assoc]
  have he : L.identityGeometricNormalUnipotentAnchor D m K M ≫
      L.identityGeometricNormalUnipotentPoint D m K M = 1 := by
    calc
      _ = ScalarFiber.testPointToBase (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)
          (L.identityKernelObject D m) (𝟙_ (Over (NaiveOrthogonal.Base (A := K))))
            (η[M.object] ≫ M.inclusion) := by
        apply Over.OverMorphism.ext
        exact (Category.assoc _ _ _).symm
      _ = 1 := by
        rw [IsMonHom.one_hom]
        exact (ScalarFiber.testPointsMulEquiv _ _ _).map_one
  rw [he,MonObj.one_comp,MonObj.one_comp]

/-- Connectedness and a receiving-field unit anchor lift the entire
underlying test through the true clopen U0 inclusion. -/
def identityGeometricNormalUnipotentBaseFactor :
    L.identityGeometricNormalUnipotentTest D m K M ⟶
      L.reducedKernelIdentityObject D m hm :=
  ConnectedClopenFamily.factor (L.reducedKernelIdentityInclusion D m hm)
    (L.identityGeometricNormalUnipotentToReduced D m hm K M)
    (L.identityGeometricNormalUnipotentAnchor D m K M)
    (IsLocalRing.closedPoint K) (L.identityGeometricNormalUnipotentAnchor_reduced D m hm K M)

theorem identityGeometricNormalUnipotentBaseFactor_reduced_triangle :
    L.identityGeometricNormalUnipotentBaseFactor D m hm K M ≫
      L.reducedKernelIdentityInclusion D m hm =
        L.identityGeometricNormalUnipotentToReduced D m hm K M :=
  ConnectedClopenFamily.factor_triangle _ _ _ _ _

theorem identityGeometricNormalUnipotentBaseFactor_triangle :
    L.identityGeometricNormalUnipotentBaseFactor D m hm K M ≫
      L.reducedKernelIdentityToIdentity D m hm =
        L.identityGeometricNormalUnipotentPoint D m K M := by
  apply (cancel_mono (L.identityKernelInclusion D m)).mp
  rw [Category.assoc,L.reducedKernelIdentityToIdentity_triangle,
    ← Category.assoc,L.identityGeometricNormalUnipotentBaseFactor_reduced_triangle,
    L.identityGeometricNormalUnipotentToReduced_triangle]

/-- The true arbitrary-test scalar equivalence returns a whole K-scheme map
into the scalar U0. No residue field model for M is used. -/
def identityGeometricNormalUnipotentFactor : M.object ⟶
    (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.reducedKernelIdentityObject D m hm) :=
  (ScalarFiber.testPointsEquiv (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)
    (L.reducedKernelIdentityObject D m hm) M.object).symm
      (L.identityGeometricNormalUnipotentBaseFactor D m hm K M)

/-- Entire scalar subgroup triangle, on the K-base. -/
theorem identityGeometricNormalUnipotentFactor_triangle :
    L.identityGeometricNormalUnipotentFactor D m hm K M ≫
      (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).map
        (L.reducedKernelIdentityToIdentity D m hm) = M.inclusion := by
  apply (ScalarFiber.testPointsEquiv (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)
    (L.identityKernelObject D m) M.object).injective
  change ScalarFiber.testPointToBase _ _ _ (_ ≫ _) = _
  rw [ScalarFiber.testPointToBase_postcomp]
  change (ScalarFiber.testPointsEquiv _ _ _)
    ((ScalarFiber.testPointsEquiv _ _ _).symm _) ≫ _ = _
  rw [Equiv.apply_symm_apply]
  exact L.identityGeometricNormalUnipotentBaseFactor_triangle D m hm K M

/-- The scalar subgroup mono reflects both entire group diagrams. -/
theorem identityGeometricNormalUnipotentFactor_isMonHom :
    IsMonHom (L.identityGeometricNormalUnipotentFactor D m hm K M) :=
  GroupSchemeKernel.factor_isMonHom
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).map
      (L.reducedKernelIdentityToIdentity D m hm)) M.inclusion _
    (L.identityGeometricNormalUnipotentFactor_triangle D m hm K M)

/-- The receiving-field factor is a CLOSED group inclusion. -/
theorem identityGeometricNormalUnipotentFactor_closed :
    IsClosedImmersion (L.identityGeometricNormalUnipotentFactor D m hm K M).left := by
  have he := congrArg (fun f => f.left)
    (L.identityGeometricNormalUnipotentFactor_triangle D m hm K M)
  change (L.identityGeometricNormalUnipotentFactor D m hm K M).left ≫ _ = _ at he
  haveI : IsClosedImmersion
      ((L.identityGeometricNormalUnipotentFactor D m hm K M).left ≫
        ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).map
          (L.reducedKernelIdentityToIdentity D m hm)).left) := by
    rw [he]
    infer_instance
  exact IsClosedImmersion.of_comp_isClosedImmersion
    (L.identityGeometricNormalUnipotentFactor D m hm K M).left
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).map
      (L.reducedKernelIdentityToIdentity D m hm)).left

/-- Every receiving-field normal unipotent subgroup has a unique
group factor through same scalar U0, even if defined only over K. -/
theorem reducedKernelIdentity_geometric_radical_maximum :
    ∃! f : M.object ⟶ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
        (L.reducedKernelIdentityObject D m hm),
      IsMonHom f ∧ f ≫ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).map
        (L.reducedKernelIdentityToIdentity D m hm) = M.inclusion := by
  refine ⟨L.identityGeometricNormalUnipotentFactor D m hm K M,
    ⟨L.identityGeometricNormalUnipotentFactor_isMonHom D m hm K M,
      L.identityGeometricNormalUnipotentFactor_triangle D m hm K M⟩,?_⟩
  intro f hf
  apply (cancel_mono ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).map
    (L.reducedKernelIdentityToIdentity D m hm))).mp
  exact hf.2.trans (L.identityGeometricNormalUnipotentFactor_triangle D m hm K M).symm

/-- Containment on every receiving-field scheme test, with a unique
whole scalar-U0 lift and no affine/reduced/finite-type premise on that test. -/
theorem identityGeometricNormalUnipotent_allScheme_factor
    (X : Over (NaiveOrthogonal.Base (A := K))) (p : X ⟶ M.object) :
    ∃! q : X ⟶ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
        (L.reducedKernelIdentityObject D m hm),
      q ≫ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).map
        (L.reducedKernelIdentityToIdentity D m hm) = p ≫ M.inclusion := by
  refine ⟨p ≫ L.identityGeometricNormalUnipotentFactor D m hm K M,?_,?_⟩
  · change (p ≫ _) ≫ _ = _
    rw [Category.assoc,L.identityGeometricNormalUnipotentFactor_triangle]
  · intro q hq
    apply (cancel_mono ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).map
      (L.reducedKernelIdentityToIdentity D m hm))).mp
    rw [hq,Category.assoc,L.identityGeometricNormalUnipotentFactor_triangle]

omit [Algebra.IsAlgebraic κ K] [IsAlgClosed K] in
/-- U0 geometry passes to the receiving-field fibre. -/
theorem reducedKernelIdentityField_geometry :
    IsAffine ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.reducedKernelIdentityObject D m hm)).left ∧
    Smooth ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.reducedKernelIdentityObject D m hm)).hom := by
  letI : IsAffine (L.reducedKernelIdentityObject D m hm).left :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of (L.reducedKernelIdentityRing D m hm))))
  letI := L.reducedKernelIdentity_smooth D m hm
  exact ⟨(GeometricComponentModel.field_geometry (K := K)
    (L.reducedKernelIdentityObject D m hm)).1,
    by
      change Smooth (pullback.snd _ _)
      infer_instance⟩

omit [Algebra.IsAlgebraic κ K] [IsAlgClosed K] in
/-- The whole scalar point group is identified with the arbitrary-test group; its two-group property is derived from embedding. -/
theorem reducedKernelIdentityField_points_isTwoGroup
    (X : Over (NaiveOrthogonal.Base (A := K))) :
    IsPGroup 2 (X ⟶ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.reducedKernelIdentityObject D m hm)) :=
  (L.reducedKernelIdentityPoints_isTwoGroup D m hm
    (Over.mk (X.hom ≫ GroupFiberNeighborhood.scalarBaseMap (A := κ) K))).of_injective
      (ScalarFiber.testPointsMulEquiv (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)
        (L.reducedKernelIdentityObject D m hm) X).toMonoidHom
      (ScalarFiber.testPointsMulEquiv _ _ _).injective

local instance geometricRadicalFieldNAffine : IsAffine
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.reducedKernelIdentityObject D m hm)).left :=
  (L.reducedKernelIdentityField_geometry D m hm K).1
local instance geometricRadicalFieldNSmooth : Smooth
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.reducedKernelIdentityObject D m hm)).hom :=
  (L.reducedKernelIdentityField_geometry D m hm K).2

/-- Scalar U0 is universally rational-unipotent over K, with no
base-change equivalence axiom or supplied scalar representation certificate. -/
theorem reducedKernelIdentityField_unipotent :
    SchemeLinear.IsUnipotent
      ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
        (L.reducedKernelIdentityObject D m hm)) := by
  let E := (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
    (L.reducedKernelIdentityObject D m hm)
  letI : IsAffine E.left := (L.reducedKernelIdentityField_geometry D m hm K).1
  letI : Smooth E.hom := (L.reducedKernelIdentityField_geometry D m hm K).2
  letI : IsReduced E.left := AffineReducedField.smooth_reduced E
  exact SchemeLinear.unipotent_of_closed_field_two_group (k := κ) E
    (L.reducedKernelIdentityField_points_isTwoGroup D m hm K _)

omit [Algebra.IsAlgebraic κ K] [IsAlgClosed K] in
/-- Every-test normality transports to every receiving-field test
through the scalar point MulEquivs. -/
theorem reducedKernelIdentityField_normal
    (X : Over (NaiveOrthogonal.Base (A := K))) :
    (GroupSchemeKernel.pointHom
      ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).map
        (L.reducedKernelIdentityToIdentity D m hm)) X).range.Normal := by
  let Y := Over.mk (X.hom ≫ GroupFiberNeighborhood.scalarBaseMap (A := κ) K)
  let α := ScalarFiber.testPointsMulEquiv (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)
    (L.reducedKernelIdentityObject D m hm) X
  let β := ScalarFiber.testPointsMulEquiv (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)
    (L.identityKernelObject D m) X
  let f := GroupSchemeKernel.pointHom (L.reducedKernelIdentityToIdentity D m hm) Y
  let fK := GroupSchemeKernel.pointHom
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).map
      (L.reducedKernelIdentityToIdentity D m hm)) X
  have hn : f.range.Normal := L.reducedKernelIdentityToIdentity_normal D m hm Y
  have hc (p) : β (fK p) = f (α p) :=
    ScalarFiber.testPointToBase_postcomp _ _ _ p
  have he : fK.range = f.range.comap β.toMonoidHom := by
    ext g
    constructor
    · rintro ⟨p,rfl⟩
      exact ⟨α p,(hc p).symm⟩
    · rintro ⟨p,hp⟩
      refine ⟨α.symm p,β.injective ?_⟩
      rw [hc,α.apply_symm_apply]
      exact hp
  change fK.range.Normal
  rw [he]
  exact Subgroup.Normal.comap hn β.toMonoidHom

/-- The canonical closure fibre of U0 is connected, from
its retained left-tensor identity-ring isomorphism. -/
theorem reducedKernelIdentity_geometric_fibre_connected : ConnectedSpace
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj
      (L.reducedKernelIdentityObject D m hm)).left := by
  let i := LeftTensorGroup.iso (k := κ) (L.reducedKernelIdentityRing D m hm) (AlgebraicClosure κ)
  letI : ConnectedSpace (AffineEtaleReduction.affine (A := AlgebraicClosure κ)
      (AlgebraicClosure κ ⊗[κ] L.reducedKernelIdentityRing D m hm)).left :=
    L.reducedKernelIdentity_geometricallyConnected D m hm
  exact i.inv.left.homeomorph.surjective.connectedSpace i.inv.left.continuous

/-- Same U0's canonical closure fibre is a normal
unipotent subgroup with geometry, universal unipotence and all-test normality. -/
def reducedKernelIdentityGeometricNormalUnipotentSubgroup :
    SchemeLinear.NormalUnipotentSubgroup
      ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj
        (L.identityKernelObject D m)) where
  object := (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj
    (L.reducedKernelIdentityObject D m hm)
  group := L.geometricRadicalFieldNGroup D m hm (AlgebraicClosure κ)
  inclusion := (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).map
    (L.reducedKernelIdentityToIdentity D m hm)
  group_hom := L.geometricRadicalFieldNHom D m hm (AlgebraicClosure κ)
  closed := L.geometricRadicalFieldNClosed D m hm (AlgebraicClosure κ)
  affine := (L.reducedKernelIdentityField_geometry D m hm (AlgebraicClosure κ)).1
  smooth := (L.reducedKernelIdentityField_geometry D m hm (AlgebraicClosure κ)).2
  connected := L.reducedKernelIdentity_geometric_fibre_connected D m hm
  unipotent := L.reducedKernelIdentityField_unipotent D m hm (AlgebraicClosure κ)
  normal := L.reducedKernelIdentityField_normal D m hm (AlgebraicClosure κ)

/-- Unipotent radical identification after geometric base change:
same U0's scalar subgroup has the maximum unique group
factorization property for every closure-only normal unipotent subgroup. -/
theorem reducedKernelIdentity_geometric_isUnipotentRadical :
    SchemeLinear.IsUnipotentRadical
      (L.reducedKernelIdentityGeometricNormalUnipotentSubgroup D m hm) := by
  intro M
  exact L.reducedKernelIdentity_geometric_radical_maximum D m hm (AlgebraicClosure κ) M

end LocalDensityMass.BasedLattice
