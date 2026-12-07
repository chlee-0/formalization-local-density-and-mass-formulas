import LocalDensityMass.Geometry.Kernel.SchemeKernel.ProjectiveChartKernelPairOverlap
import LocalDensityMass.Foundations.GroupSchemes.ProjectiveTargetGlue

/-! The whole map into the glued orbit slices. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module
  MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
universe u
namespace LocalDensityMass.RepresentationProjectiveCharts
open AffineEtaleReduction PrimitiveProjectiveChart
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] {n : ℕ} {V : Type u}
  [AddCommGroup V] [Module k V] (b : Basis (Fin n) k V)
  (E : Over (NaiveOrthogonal.Base (A := k))) [GrpObj E] [IsAffine E.left]
  (r : SchemeLinear.Representation E b) (v : Fin n → k)

/-- The same old Wij square is cartesian in Scheme, with both old restrictions. -/
theorem orbitPairSource_scheme_square (i j : Fin n) :
    IsPullback
      (orbitPairRestriction b E r v i j i (orbitOverlap_left_unit E b r v i j)).left
      (orbitPairRestriction b E r v i j j (orbitOverlap_right_unit E b r v i j)).left
      (orbitCoordinateInclusion b E r v i).left
      (orbitCoordinateInclusion b E r v j).left := by
  change IsPullback
    (E.left.homOfLE (orbitSourcePair_le E b r v i j i (orbitOverlap_left_unit E b r v i j)))
    (E.left.homOfLE (orbitSourcePair_le E b r v i j j (orbitOverlap_right_unit E b r v i j)))
    (orbitSourceOpen E b r v i).ι (orbitSourceOpen E b r v j).ι
  let e := E.left.isoOfEq (orbitSourcePair_intersection E b r v i j).symm
  refine (isPullback_opens_inf (orbitSourceOpen E b r v i) (orbitSourceOpen E b r v j)).of_iso
    e (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ (by simp) (by simp)
  · apply (cancel_mono (orbitSourceOpen E b r v i).ι).mp
    simp only [Iso.refl_hom,Category.comp_id,Category.assoc,Scheme.homOfLE_ι]
    exact (Scheme.isoOfEq_hom_ι E.left (orbitSourcePair_intersection E b r v i j).symm).symm
  · apply (cancel_mono (orbitSourceOpen E b r v j).ι).mp
    simp only [Iso.refl_hom,Category.comp_id,Category.assoc,Scheme.homOfLE_ι]
    exact (Scheme.isoOfEq_hom_ι E.left (orbitSourcePair_intersection E b r v i j).symm).symm

def orbitPairSourceSchemeIso (i j : Fin n) :
    (orbitPairSource b E r v i j).left ≅
      pullback (orbitCoordinateInclusion b E r v i).left
        (orbitCoordinateInclusion b E r v j).left :=
  (orbitPairSource_scheme_square b E r v i j).isoPullback

/-- All FOUR projections retain the same old two source restrictions. -/
theorem orbitPairSourceSchemeIso_projections (i j : Fin n) :
    (orbitPairSourceSchemeIso b E r v i j).hom ≫ pullback.fst _ _ =
      (orbitPairRestriction b E r v i j i (orbitOverlap_left_unit E b r v i j)).left ∧
    (orbitPairSourceSchemeIso b E r v i j).hom ≫ pullback.snd _ _ =
      (orbitPairRestriction b E r v i j j (orbitOverlap_right_unit E b r v i j)).left ∧
    (orbitPairSourceSchemeIso b E r v i j).inv ≫
      (orbitPairRestriction b E r v i j i (orbitOverlap_left_unit E b r v i j)).left = pullback.fst _ _ ∧
    (orbitPairSourceSchemeIso b E r v i j).inv ≫
      (orbitPairRestriction b E r v i j j (orbitOverlap_right_unit E b r v i j)).left = pullback.snd _ _ :=
  ⟨IsPullback.isoPullback_hom_fst _,IsPullback.isoPullback_hom_snd _,
    IsPullback.isoPullback_inv_fst _,IsPullback.isoPullback_inv_snd _⟩

/-- The primitive vector derives the cover on the same E. -/
def orbitSourceCover (hv : PrimitiveProjective.Primitive v) : E.left.OpenCover :=
  E.left.openCoverOfIsOpenCover (orbitSourceOpen E b r v) (orbitSourceOpen_cover E b r v hv)

/-- Bind the finite source cover before specializing a dependent target. -/
theorem orbitSourceCover_hom_ext (hv : PrimitiveProjective.Primitive v) {Z : Scheme.{u}}
    (f g : E.left ⟶ Z)
    (h : ∀ i : Fin n, (orbitCoordinateInclusion b E r v i).left ≫ f =
      (orbitCoordinateInclusion b E r v i).left ≫ g) : f = g :=
  (orbitSourceCover b E r v hv).hom_ext f g h

/-- Morphism gluing with arbitrary Scheme target, before orbit specialization. -/
def orbitSourceGlue (hv : PrimitiveProjective.Primitive v) {Z : Scheme.{u}}
    (f : ∀ i : Fin n, (orbitCoordinateSource b E r v i).left ⟶ Z)
    (hf : ∀ i j, pullback.fst (orbitCoordinateInclusion b E r v i).left
      (orbitCoordinateInclusion b E r v j).left ≫ f i = pullback.snd _ _ ≫ f j) : E.left ⟶ Z :=
  (orbitSourceCover b E r v hv).glueMorphisms f hf

theorem orbitSourceGlue_restriction (hv : PrimitiveProjective.Primitive v) {Z : Scheme.{u}}
    (f : ∀ i : Fin n, (orbitCoordinateSource b E r v i).left ⟶ Z)
    (hf : ∀ i j, pullback.fst (orbitCoordinateInclusion b E r v i).left
      (orbitCoordinateInclusion b E r v j).left ≫ f i = pullback.snd _ _ ≫ f j) (i : Fin n) :
    (orbitCoordinateInclusion b E r v i).left ≫ orbitSourceGlue b E r v hv f hf = f i :=
  (orbitSourceCover b E r v hv).ι_glueMorphisms f hf i


end LocalDensityMass.RepresentationProjectiveCharts
