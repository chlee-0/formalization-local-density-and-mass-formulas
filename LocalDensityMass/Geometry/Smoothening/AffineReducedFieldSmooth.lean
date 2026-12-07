import LocalDensityMass.Foundations.AffineGeometry.Morphisms.AffineGlobalIsoBasic
import LocalDensityMass.Foundations.FiniteGroups.AffineGlobalFiniteType
import Mathlib.AlgebraicGeometry.Group.Smooth

/-! Field geometry of the same affine groups and coordinate maps.
For smoothness, this follows the argument of
`AlgebraicGeometry.smooth_of_grpObj_of_isAlgClosed` (private upstream, Mathlib, Apache-2.0). -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.AffineReducedField
variable {k : Type u} [Field k]

theorem finitePresentation (E : Over (NaiveOrthogonal.Base (A := k)))
    [IsAffine E.left] [LocallyOfFiniteType E.hom] : LocallyOfFinitePresentation E.hom := by
  let R := NaiveOrthogonal.globalRing E
  letI : Algebra.FiniteType k R := ComponentAffine.globalFiniteType E
  letI : Algebra.FinitePresentation k R := (Algebra.FinitePresentation.of_finiteType (R := k) (A := R)).mp
    (RingHom.finiteType_algebraMap.mpr inferInstance)
  haveI : LocallyOfFinitePresentation (Spec.map (CommRingCat.ofHom (algebraMap k R))) := by
    apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).mpr
    exact RingHom.finitePresentation_algebraMap.mpr inferInstance
  rw [← ComponentAffine.globalIso_structure E]
  exact inferInstanceAs (LocallyOfFinitePresentation
    ((ComponentAffine.globalIso E).hom.left ≫ Spec.map (CommRingCat.ofHom (algebraMap k R))))

/-- Reduced finite-type group over a closed field is smooth over that field. -/
theorem smooth [IsAlgClosed k] (E : Over (NaiveOrthogonal.Base (A := k)))
    [IsAffine E.left] [LocallyOfFiniteType E.hom] [IsReduced E.left] [GrpObj E] : Smooth E.hom := by
  letI := finitePresentation E
  let e : E ≅ Over.mk E.hom := Over.isoMk (Iso.refl _) (by simp)
  letI : GrpObj (Over.mk E.hom) := GrpObj.ofIso e
  letI : IsReduced ((𝟭 Scheme).obj E.left) := inferInstanceAs (IsReduced E.left)
  -- Translate the smooth locus by rational points.
  let f : E.left ⟶ Spec (CommRingCat.of k) := E.hom
  change Smooth f
  have := LocallyOfFiniteType.jacobsonSpace f
  have : Nonempty (E.left) :=
    ⟨η[Over.mk f].1 (IsLocalRing.closedPoint _)⟩
  rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← TopologicalSpace.Opens.coe_eq_univ,
    ← not_ne_iff, ← Set.nonempty_compl]
  intro H
  obtain ⟨x, hx, hxc⟩ :=
    nonempty_inter_closedPoints H f.smoothLocus.2.isClosed_compl.isLocallyClosed
  obtain ⟨y, hy : y ∈ f.smoothLocus, hyc⟩ := nonempty_inter_closedPoints
    f.dense_smoothLocus_of_perfectField.nonempty f.smoothLocus.2.isLocallyClosed
  let x' : 𝟙_ _ ⟶ Over.mk f := Over.homMk _ ((pointEquivClosedPoint f).symm ⟨x, hxc⟩).2
  let y' : 𝟙_ _ ⟶ Over.mk f := Over.homMk _ ((pointEquivClosedPoint f).symm ⟨y, hyc⟩).2
  let α := (GrpObj.mulRight (A := Over.mk f) x').symm ≪≫
    (GrpObj.mulRight (A := Over.mk f) y')
  have hα : x' ≫ α.hom = y' := by
    dsimp only [Iso.trans_hom, Iso.symm_hom, α]
    rw [← Category.assoc, ← Iso.eq_comp_inv]
    simp [comp_lift_assoc]
  have hα' : α.hom.left x = y := by
    have hp := congrArg (fun g : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ Over.mk f =>
      g.left (IsLocalRing.closedPoint k)) hα
    change α.hom.left (pointOfClosedPoint f x hxc (IsLocalRing.closedPoint k)) =
      pointOfClosedPoint f y hyc (IsLocalRing.closedPoint k) at hp
    exact (congrArg α.hom.left (pointOfClosedPoint_apply f x hxc (IsLocalRing.closedPoint k))).symm.trans
      (hp.trans (pointOfClosedPoint_apply f y hyc (IsLocalRing.closedPoint k)))
  rw! [← hα', ← α.hom.left.mem_preimage, Scheme.Hom.preimage_smoothLocus_eq,
    show α.hom.left ≫ f = f from α.hom.w] at hy
  exact hx hy

/-- Whole Gamma algebra inherits smoothness through the base-square. -/
theorem global_smooth (E : Over (NaiveOrthogonal.Base (A := k))) [IsAffine E.left]
    [Smooth E.hom] : Algebra.Smooth k (NaiveOrthogonal.globalRing E) := by
  have h : (ComponentAffine.globalIso E).inv.left ≫ E.hom =
      (AffineEtaleReduction.affine (A := k) (NaiveOrthogonal.globalRing E)).hom :=
    (ComponentAffine.globalIso E).inv.w
  haveI : Smooth (AffineEtaleReduction.affine (A := k) (NaiveOrthogonal.globalRing E)).hom := by
    rw [← h]
    infer_instance
  have hs : Smooth (Spec.map (CommRingCat.ofHom (algebraMap k (NaiveOrthogonal.globalRing E)))) :=
    inferInstanceAs (Smooth (AffineEtaleReduction.affine (A := k) (NaiveOrthogonal.globalRing E)).hom)
  exact RingHom.smooth_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Smooth)).mp hs)

end LocalDensityMass.AffineReducedField

