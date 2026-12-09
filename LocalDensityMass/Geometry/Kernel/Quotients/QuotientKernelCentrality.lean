import LocalDensityMass.Geometry.Kernel.SchemeKernel.FiniteKernelCentrality
import LocalDensityMass.Geometry.Residual.QuotientReductivity

/-! Same q-kernel's reduction and its canonical closure
fibre are finite smooth group schemes. Its geometric inclusion is central on
every scheme test, with the full nonreduced q-kernel retained separately. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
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
local instance centralQGroup : GrpObj (L.identityRightInvariantObject D m hm) := L.identityRightInvariantGroup D m hm
local instance centralHGroup : GrpObj (L.residualIdentityObject D) := L.residualIdentityGroup D
local instance centralqHom : IsMonHom (L.identityRightInvariantResidualIdentityFactor D m hm) := L.identityRightInvariantResidualIdentityFactor_isMonHom D m hm
local instance centralKGroup : GrpObj (L.quotientResidualIdentityKernelObject D m hm) := L.quotientResidualIdentityKernelGroup D m hm
local instance centralKAffine : IsAffine (L.quotientResidualIdentityKernelObject D m hm).left := (L.quotientResidualIdentityKernel_geometry D m hm).1
local instance centralKFT : LocallyOfFiniteType (L.quotientResidualIdentityKernelObject D m hm).hom := (L.quotientResidualIdentityKernel_geometry D m hm).2
local instance centralKFinite : IsFinite (L.quotientResidualIdentityKernelObject D m hm).hom := L.quotientResidualIdentityKernel_finite D m hm

/-- Reduced q-kernel: the whole Gamma nilradical quotient. -/
def quotientReducedKernelObject := AffineGroupReduction.object (L.quotientResidualIdentityKernelObject D m hm)
def quotientReducedKernelGroup : GrpObj (L.quotientReducedKernelObject D m hm) := AffineGroupReduction.groupObject _
local instance centralNGroup : GrpObj (L.quotientReducedKernelObject D m hm) := L.quotientReducedKernelGroup D m hm

/-- The reduction map into the whole q-kernel. -/
def quotientReducedKernelToWhole : L.quotientReducedKernelObject D m hm ⟶ L.quotientResidualIdentityKernelObject D m hm := AffineGroupReduction.inclusion _

theorem quotientReducedKernelToWhole_isMonHom : IsMonHom (L.quotientReducedKernelToWhole D m hm) := AffineGroupReduction.inclusion_isMonHom _
theorem quotientReducedKernelToWhole_closed : IsClosedImmersion (L.quotientReducedKernelToWhole D m hm).left := AffineGroupReduction.inclusion_closed _
local instance centralNToWholeHom : IsMonHom (L.quotientReducedKernelToWhole D m hm) := L.quotientReducedKernelToWhole_isMonHom D m hm
local instance centralNToWholeClosed : IsClosedImmersion (L.quotientReducedKernelToWhole D m hm).left := L.quotientReducedKernelToWhole_closed D m hm

/-- Entire finite/reduced/Smooth geometry is derived from group,
finite whole kernel and nilradical quotient. No geometry certificate. -/
theorem quotientReducedKernel_geometry : IsAffine (L.quotientReducedKernelObject D m hm).left ∧
    IsFinite (L.quotientReducedKernelObject D m hm).hom ∧
    Smooth (L.quotientReducedKernelObject D m hm).hom ∧
    IsReduced (L.quotientReducedKernelObject D m hm).left := by
  letI : IsAffine (L.quotientReducedKernelObject D m hm).left := (AffineGroupReduction.geometry (L.quotientResidualIdentityKernelObject D m hm)).1
  letI : LocallyOfFiniteType (L.quotientReducedKernelObject D m hm).hom := (AffineGroupReduction.geometry (L.quotientResidualIdentityKernelObject D m hm)).2.1
  letI : IsReduced (L.quotientReducedKernelObject D m hm).left := AffineGroupReduction.reduced (L.quotientResidualIdentityKernelObject D m hm)
  haveI : IsFinite (L.quotientReducedKernelObject D m hm).hom := by
    have he : (L.quotientReducedKernelToWhole D m hm).left ≫ (L.quotientResidualIdentityKernelObject D m hm).hom = (L.quotientReducedKernelObject D m hm).hom := (L.quotientReducedKernelToWhole D m hm).w
    rw [← he]
    infer_instance
  exact ⟨inferInstance,inferInstance,FiniteFieldReducedGroupSmooth.smooth _,inferInstance⟩
local instance centralNAffine : IsAffine (L.quotientReducedKernelObject D m hm).left := (L.quotientReducedKernel_geometry D m hm).1
local instance centralNFinite : IsFinite (L.quotientReducedKernelObject D m hm).hom := (L.quotientReducedKernel_geometry D m hm).2.1
local instance centralNSmooth : Smooth (L.quotientReducedKernelObject D m hm).hom := (L.quotientReducedKernel_geometry D m hm).2.2.1
local instance centralNReduced : IsReduced (L.quotientReducedKernelObject D m hm).left := (L.quotientReducedKernel_geometry D m hm).2.2.2

/-- Its same global coordinates are a finite-etale algebra. -/
theorem quotientReducedKernel_coordinates_finiteEtale :
    Module.Finite κ (NaiveOrthogonal.globalRing (L.quotientReducedKernelObject D m hm)) ∧
    Algebra.Etale κ (NaiveOrthogonal.globalRing (L.quotientReducedKernelObject D m hm)) := by
  letI := ComponentAffine.finiteScheme_globalFinite (L.quotientReducedKernelObject D m hm)
  exact ⟨inferInstance,finiteReduced_etale⟩

/-- Reduced group inclusion into same Q. -/
def quotientReducedKernelInclusion : L.quotientReducedKernelObject D m hm ⟶ L.identityRightInvariantObject D m hm :=
  L.quotientReducedKernelToWhole D m hm ≫ L.quotientResidualIdentityKernelInclusion D m hm
local instance centralKInclusionHom : IsMonHom (L.quotientResidualIdentityKernelInclusion D m hm) := GroupSchemeKernel.inclusion_isMonHom _

theorem quotientReducedKernelInclusion_isMonHom : IsMonHom (L.quotientReducedKernelInclusion D m hm) := CategoryTheory.instIsMonHomComp _ _
theorem quotientReducedKernelInclusion_closed : IsClosedImmersion (L.quotientReducedKernelInclusion D m hm).left := by
  letI : IsClosedImmersion (L.quotientResidualIdentityKernelInclusion D m hm).left := GroupSchemeKernel.inclusion_closed _
  change IsClosedImmersion (_ ≫ _)
  infer_instance

theorem quotientReducedKernelInclusion_identity :
    L.quotientReducedKernelInclusion D m hm ≫ L.identityRightInvariantResidualIdentityFactor D m hm = 1 := by
  exact (Category.assoc (L.quotientReducedKernelToWhole D m hm)
    (L.quotientResidualIdentityKernelInclusion D m hm)
    (L.identityRightInvariantResidualIdentityFactor D m hm)).trans
      ((congrArg (fun z => L.quotientReducedKernelToWhole D m hm ≫ z)
        (GroupSchemeKernel.inclusion_identity (L.identityRightInvariantResidualIdentityFactor D m hm))).trans
          (MonObj.comp_one _))


local instance centralQAffine : IsAffine (L.identityRightInvariantObject D m hm).left := (L.identityRightInvariantObject_geometry D m hm).1
local instance centralQFT : LocallyOfFiniteType (L.identityRightInvariantObject D m hm).hom := (L.identityRightInvariantObject_geometry D m hm).2
local instance centralQSmooth : Smooth (L.identityRightInvariantObject D m hm).hom := L.identityRightInvariantObject_smooth D m hm
local instance centralNHom : IsMonHom (L.quotientReducedKernelInclusion D m hm) := L.quotientReducedKernelInclusion_isMonHom D m hm

variable (K : Type u) [Field K] [Algebra κ K]
local instance centralFieldNGroup : GrpObj ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.quotientReducedKernelObject D m hm)) := Functor.grpObjObj
local instance centralFieldKGroup : GrpObj ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.quotientResidualIdentityKernelObject D m hm)) := Functor.grpObjObj

local instance centralFieldQGroup : GrpObj ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) := Functor.grpObjObj
local instance centralFieldHGroup : GrpObj ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.residualIdentityObject D)) := Functor.grpObjObj
local instance centralFieldQAffine : IsAffine ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)).left := (GeometricComponentModel.field_geometry (K := K) _).1
local instance centralFieldQFT : LocallyOfFiniteType ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)).hom := (GeometricComponentModel.field_geometry (K := K) _).2
local instance centralFieldQSmooth : Smooth ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)).hom := by
  change Smooth (pullback.snd _ _)
  infer_instance
local instance centralFieldQReduced : IsReduced ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)).left := AffineReducedField.smooth_reduced _
local instance centralFieldqHom : IsMonHom ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).map (L.identityRightInvariantResidualIdentityFactor D m hm)) := inferInstance
local instance centralFieldqFinite : IsFinite ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).map (L.identityRightInvariantResidualIdentityFactor D m hm)).left := (L.residualQuotient_field_finite_coordinates D m hm K).1
local instance centralFieldNAffine : IsAffine ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.quotientReducedKernelObject D m hm)).left := (GeometricComponentModel.field_geometry (K := K) _).1
local instance centralFieldNFT : LocallyOfFiniteType ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.quotientReducedKernelObject D m hm)).hom := (GeometricComponentModel.field_geometry (K := K) _).2
local instance centralFieldNSmooth : Smooth ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.quotientReducedKernelObject D m hm)).hom := by
  change Smooth (pullback.snd _ _)
  infer_instance
local instance centralFieldNHom : IsMonHom ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).map (L.quotientReducedKernelInclusion D m hm)) := inferInstance

/-- Every receiving-field reduced-global-section test has a unique lift into
 scalar reduction. No subgroup descent or test affineness is used. -/
theorem quotientReducedKernelField_unique_lift
    (X : Over (NaiveOrthogonal.Base (A := K))) [_root_.IsReduced (NaiveOrthogonal.globalRing X)]
    (p : X ⟶ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.quotientResidualIdentityKernelObject D m hm)) :
    ∃! a : X ⟶ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.quotientReducedKernelObject D m hm),
      a ≫ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).map (L.quotientReducedKernelToWhole D m hm) = p := by
  let b := GroupFiberNeighborhood.scalarBaseMap (A := κ) K
  let Y : Over (NaiveOrthogonal.Base (A := κ)) := Over.mk (X.hom ≫ b)
  letI : _root_.IsReduced (NaiveOrthogonal.globalRing Y) := inferInstanceAs (_root_.IsReduced (NaiveOrthogonal.globalRing X))
  let e := ScalarFiber.testPointsEquiv b (L.quotientResidualIdentityKernelObject D m hm) X
  obtain ⟨a,ha⟩ := (AffineGroupReduction.pointHom_bijective (L.quotientResidualIdentityKernelObject D m hm) Y).2 (e p)
  change a ≫ L.quotientReducedKernelToWhole D m hm = e p at ha
  let f := (ScalarFiber.testPointsEquiv b (L.quotientReducedKernelObject D m hm) X).symm a
  have hf : f ≫ (Over.pullback b).map (L.quotientReducedKernelToWhole D m hm) = p := by
    apply e.injective
    change ScalarFiber.testPointToBase _ _ _ (_ ≫ _) = _
    rw [ScalarFiber.testPointToBase_postcomp]
    change (ScalarFiber.testPointsEquiv _ _ _) ((ScalarFiber.testPointsEquiv _ _ _).symm a) ≫ _ = _
    rw [Equiv.apply_symm_apply]
    exact ha
  letI : IsClosedImmersion ((Over.pullback b).map (L.quotientReducedKernelToWhole D m hm)).left :=
    MorphismProperty.overPullbackMap (P := @IsClosedImmersion) _ _ inferInstance
  letI : Mono ((Over.pullback b).map (L.quotientReducedKernelToWhole D m hm)) := Over.mono_of_mono_left _
  exact ⟨f,hf,fun g hg => (cancel_mono _).mp (hg.trans hf.symm)⟩

/-- Every reduced-global-section receiving test in the q_K kernel has
its unique scalar reduced-kernel lift, with the entire Q_K triangle.
Thus the constructed scalar subgroup is the true geometric reduction, not
just a finite subgroup with the same chosen rational points. -/
theorem quotientReducedKernelField_kernel_unique_lift
    (X : Over (NaiveOrthogonal.Base (A := K))) [_root_.IsReduced (NaiveOrthogonal.globalRing X)]
    (p : X ⟶ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm))
    (hp : p ≫ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).map (L.identityRightInvariantResidualIdentityFactor D m hm) = 1) :
    ∃! a : X ⟶ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.quotientReducedKernelObject D m hm),
      a ≫ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).map (L.quotientReducedKernelInclusion D m hm) = p := by
  let b := GroupFiberNeighborhood.scalarBaseMap (A := κ) K
  let Y : Over (NaiveOrthogonal.Base (A := κ)) := Over.mk (X.hom ≫ b)
  letI : _root_.IsReduced (NaiveOrthogonal.globalRing Y) := inferInstanceAs (_root_.IsReduced (NaiveOrthogonal.globalRing X))
  let p0 := ScalarFiber.testPointToBase b (L.identityRightInvariantObject D m hm) X p
  have hp0 : p0 ≫ L.identityRightInvariantResidualIdentityFactor D m hm = 1 := by
    rw [show p0 ≫ L.identityRightInvariantResidualIdentityFactor D m hm =
      ScalarFiber.testPointToBase b (L.residualIdentityObject D) X
        (p ≫ (Over.pullback b).map (L.identityRightInvariantResidualIdentityFactor D m hm)) from
          (ScalarFiber.testPointToBase_postcomp _ _ _ _).symm,hp]
    exact (ScalarFiber.testPointsMulEquiv b (L.residualIdentityObject D) X).map_one
  let a0 := GroupSchemeKernel.lift (L.identityRightInvariantResidualIdentityFactor D m hm) p0 hp0
  obtain ⟨a,ha⟩ := (AffineGroupReduction.pointHom_bijective (L.quotientResidualIdentityKernelObject D m hm) Y).2 a0
  change a ≫ L.quotientReducedKernelToWhole D m hm = a0 at ha
  let f := (ScalarFiber.testPointsEquiv b (L.quotientReducedKernelObject D m hm) X).symm a
  have hf : f ≫ (Over.pullback b).map (L.quotientReducedKernelInclusion D m hm) = p := by
    apply (ScalarFiber.testPointsEquiv b (L.identityRightInvariantObject D m hm) X).injective
    change ScalarFiber.testPointToBase _ _ _ (_ ≫ _) = _
    rw [ScalarFiber.testPointToBase_postcomp]
    change (ScalarFiber.testPointsEquiv _ _ _) ((ScalarFiber.testPointsEquiv _ _ _).symm a) ≫ _ = _
    rw [Equiv.apply_symm_apply]
    exact (Category.assoc a (L.quotientReducedKernelToWhole D m hm)
      (L.quotientResidualIdentityKernelInclusion D m hm)).symm.trans
        ((congrArg (fun z => z ≫ L.quotientResidualIdentityKernelInclusion D m hm) ha).trans
          (GroupSchemeKernel.lift_inclusion (L.identityRightInvariantResidualIdentityFactor D m hm) p0 hp0))
  letI : IsClosedImmersion (L.quotientReducedKernelInclusion D m hm).left := L.quotientReducedKernelInclusion_closed D m hm
  letI : IsClosedImmersion ((Over.pullback b).map (L.quotientReducedKernelInclusion D m hm)).left :=
    MorphismProperty.overPullbackMap (P := @IsClosedImmersion) _ _ inferInstance
  letI : Mono ((Over.pullback b).map (L.quotientReducedKernelInclusion D m hm)) := Over.mono_of_mono_left _
  exact ⟨f,hf,fun g hg => (cancel_mono _).mp (hg.trans hf.symm)⟩

omit K [Field K] [Algebra κ K] in
/--  Canonical closure fibre of same Q has central whole-kernel rational
points, from its connected reduced geometry and finite q. -/
theorem quotientGeometricKernel_points_central
    (y g : AffineEtaleReduction.affine (A := AlgebraicClosure κ) (AlgebraicClosure κ) ⟶
      (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj
        (L.identityRightInvariantObject D m hm))
    (hy : y ≫ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).map
      (L.identityRightInvariantResidualIdentityFactor D m hm) = 1) : Commute g y := by
  letI := L.identityRightInvariant_geometric_fibre_connected D m hm
  exact FiniteKernelCentrality.points_commute _ y g hy

/--  scalar reduction retains finite Smooth reduced geometry over
every receiving field. The full kernel is not declared reduced or Smooth. -/
theorem quotientReducedKernelField_geometry :
    IsFinite ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.quotientReducedKernelObject D m hm)).hom ∧
    Smooth ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.quotientReducedKernelObject D m hm)).hom ∧
    IsReduced ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.quotientReducedKernelObject D m hm)).left := by
  exact ⟨by
    change IsFinite (pullback.snd _ _)
    infer_instance,
    inferInstance,AffineReducedField.smooth_reduced _⟩

omit K [Field K] [Algebra κ K] in
/-- Entire conjugation by geometric Q on its same reduced q-kernel is
exactly the second projection; both scalar maps are retained. -/
theorem quotientGeometricReducedKernel_conjugation :
    let T := Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))
    let G := T.obj (L.identityRightInvariantObject D m hm)
    let E := T.obj (L.quotientReducedKernelObject D m hm)
    fst G E * (snd G E ≫ T.map (L.quotientReducedKernelInclusion D m hm)) * (fst G E)⁻¹ =
      snd G E ≫ T.map (L.quotientReducedKernelInclusion D m hm) := by
  let T := Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))
  let G := T.obj (L.identityRightInvariantObject D m hm)
  let E := T.obj (L.quotientReducedKernelObject D m hm)
  letI : ConnectedSpace G.left := L.identityRightInvariant_geometric_fibre_connected D m hm
  letI : IsAffine ((𝟭 Scheme).obj G.left) := inferInstanceAs (IsAffine G.left)
  letI : IsAffine ((𝟭 Scheme).obj E.left) := inferInstanceAs (IsAffine E.left)
  letI : IsAffine ((Functor.fromPUnit (NaiveOrthogonal.Base (A := AlgebraicClosure κ))).obj G.right) :=
    inferInstanceAs (IsAffine (NaiveOrthogonal.Base (A := AlgebraicClosure κ)))
  letI : IsAffineHom G.hom := isAffineHom_of_isAffine G.hom
  letI : IsAffine (G ⊗ E).left := by
    change IsAffine (pullback G.hom E.hom : Scheme)
    infer_instance
  letI : Smooth (G ⊗ E).hom := by
    change Smooth (pullback.fst G.hom E.hom ≫ G.hom)
    infer_instance
  letI : IsReduced (G ⊗ E).left := AffineReducedField.smooth_reduced _
  apply FiniteKernelCentrality.conjugation_eq_second
    (T.map (L.identityRightInvariantResidualIdentityFactor D m hm))
    (T.map (L.quotientReducedKernelInclusion D m hm))
  rw [← Functor.map_comp,L.quotientReducedKernelInclusion_identity,Functor.map_one]

omit K [Field K] [Algebra κ K] in
/-- Same geometric reduced subgroup is central on every scheme test,
including nonreduced and nonaffine tests. No test geometry or point-surjectivity. -/
theorem quotientGeometricReducedKernel_allScheme_central
    (X : Over (NaiveOrthogonal.Base (A := AlgebraicClosure κ)))
    (g : X ⟶ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj
      (L.identityRightInvariantObject D m hm))
    (y : X ⟶ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj
      (L.quotientReducedKernelObject D m hm)) :
    Commute g (y ≫ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).map
      (L.quotientReducedKernelInclusion D m hm)) := by
  have h := congrArg (fun f => lift g y ≫ f) (L.quotientGeometricReducedKernel_conjugation D m hm)
  rw [MonObj.comp_mul,MonObj.comp_mul,GrpObj.comp_inv,lift_fst,← Category.assoc,lift_snd] at h
  exact mul_inv_eq_iff_eq_mul.mp h
end LocalDensityMass.BasedLattice
