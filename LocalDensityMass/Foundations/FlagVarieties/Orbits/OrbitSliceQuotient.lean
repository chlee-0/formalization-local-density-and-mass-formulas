import LocalDensityMass.Foundations.FlagVarieties.Orbits.OrbitSliceDomain
import LocalDensityMass.Foundations.FlatDescent.AffineCoverMorphismDescent

/-! Categorical quotient by the same chart Borel right action.
Arbitrary target schemes over K, without a supplied descent certificate. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory Topology
open scoped CategoryTheory.MonObj TensorProduct
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
local instance sliceQuotientCentralQGroup : GrpObj (L.identityRightInvariantObject D m hm) :=
  L.identityRightInvariantGroup D m hm
local instance sliceQuotientCentralQAffine : IsAffine (L.identityRightInvariantObject D m hm).left :=
  (L.identityRightInvariantObject_geometry D m hm).1
local instance sliceQuotientCentralQFT : LocallyOfFiniteType (L.identityRightInvariantObject D m hm).hom :=
  (L.identityRightInvariantObject_geometry D m hm).2

variable (K : Type u) [Field K] [Algebra κ K]
local instance sliceQuotientFieldQGroup : GrpObj
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)) := Functor.grpObjObj
local instance sliceQuotientFieldQAffine : IsAffine
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)).left :=
  (GeometricComponentModel.field_geometry (K := K) _).1
local instance sliceQuotientFieldQFT : LocallyOfFiniteType
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)).hom :=
  (GeometricComponentModel.field_geometry (K := K) _).2

open RepresentationProjectiveCharts TopologicalSpace

variable [IsAlgClosed K]
local instance sliceQuotientGLGroup : GrpObj (Unitriangular.glObject K 1) := NaiveOrthogonal.groupObject 0

variable (i : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K)))

local instance sliceQuotientMapAffine : IsAffineHom (L.quotientFieldBorelOrbitSourceToSlice D m hm K i).left :=
  (L.quotientFieldBorelOrbitSourceToSlice_fppf D m hm K i).1
local instance sliceQuotientMapFlat : Flat (L.quotientFieldBorelOrbitSourceToSlice D m hm K i).left :=
  (L.quotientFieldBorelOrbitSourceToSlice_fppf D m hm K i).2.1
local instance sliceQuotientMapSurjective : Surjective (L.quotientFieldBorelOrbitSourceToSlice D m hm K i).left :=
  (L.quotientFieldBorelOrbitSourceToSlice_fppf D m hm K i).2.2.1

/-- Same corrected chart is a regular epimorphism. -/
theorem quotientFieldBorelOrbitSliceMap_isRegularEpi : IsRegularEpi (L.quotientFieldBorelOrbitSourceToSlice D m hm K i) :=
  AffineCoverMorphismDescent.isRegularEpi (L.quotientFieldBorelOrbitSourceToSlice D m hm K i)

theorem quotientFieldBorelOrbitSliceMap_effectiveEpi : EffectiveEpi (L.quotientFieldBorelOrbitSourceToSlice D m hm K i) :=
  AffineCoverMorphismDescent.effectiveEpi (L.quotientFieldBorelOrbitSourceToSlice D m hm K i)

theorem quotientFieldBorelOrbitSliceMap_hom_ext {T : Over (NaiveOrthogonal.Base (A := K))}
    (a b : (L.quotientFieldBorelOrbitSlice D m hm K i) ⟶ T) (hab : (L.quotientFieldBorelOrbitSourceToSlice D m hm K i) ≫ a = (L.quotientFieldBorelOrbitSourceToSlice D m hm K i) ≫ b) : a = b :=
  AffineCoverMorphismDescent.hom_ext (L.quotientFieldBorelOrbitSourceToSlice D m hm K i) a b hab

variable {Z : Over (NaiveOrthogonal.Base (A := K))} (f : (L.quotientFieldBorelCoordinateSource D m hm K i) ⟶ Z)
  (hf : (L.quotientFieldBorelSourceRightAction D m hm K i) ≫ f = fst (L.quotientFieldBorelCoordinateSource D m hm K i) (L.quotientFieldBorel D m hm K).object ≫ f)

include hf in
/-- Whole invariance gives equality on both kernel projections. -/
theorem quotientFieldBorelOrbitSliceInvariant_pair :
    pullback.fst (L.quotientFieldBorelOrbitSourceToSlice D m hm K i) (L.quotientFieldBorelOrbitSourceToSlice D m hm K i) ≫ f = pullback.snd (L.quotientFieldBorelOrbitSourceToSlice D m hm K i) (L.quotientFieldBorelOrbitSourceToSlice D m hm K i) ≫ f := by
  apply (cancel_epi (L.quotientFieldBorelOrbitSliceKernelPairIso D m hm K i).hom).mp
  simpa only [← Category.assoc,
    (L.quotientFieldBorelOrbitSliceKernelPairIso_projections D m hm K i).1,
    (L.quotientFieldBorelOrbitSliceKernelPairIso_projections D m hm K i).2] using hf.symm

include hf in
/-- Every scheme test, including nonaffine and nonreduced tests. -/
theorem quotientFieldBorelOrbitSliceInvariant_fibres (X : Over (NaiveOrthogonal.Base (A := K)))
    (x y : X ⟶ (L.quotientFieldBorelCoordinateSource D m hm K i)) (he : x ≫ (L.quotientFieldBorelOrbitSourceToSlice D m hm K i) = y ≫ (L.quotientFieldBorelOrbitSourceToSlice D m hm K i)) : x ≫ f = y ≫ f := by
  have ht := congrArg (fun t => pullback.lift x y he ≫ t)
    (L.quotientFieldBorelOrbitSliceInvariant_pair D m hm K i f hf)
  simpa only [← Category.assoc,pullback.lift_fst,pullback.lift_snd] using ht

include hf in
/-- Every target scheme over K has ONE whole factor, with no target geometry. -/
theorem quotientFieldBorelOrbitSliceQuotient_exists_unique :
    ∃! b : (L.quotientFieldBorelOrbitSlice D m hm K i) ⟶ Z, (L.quotientFieldBorelOrbitSourceToSlice D m hm K i) ≫ b = f :=
  AffineCoverMorphismDescent.exists_unique_factor (L.quotientFieldBorelOrbitSourceToSlice D m hm K i) f
    (L.quotientFieldBorelOrbitSliceInvariant_fibres D m hm K i f hf)

def quotientFieldBorelOrbitSliceQuotientFactor : (L.quotientFieldBorelOrbitSlice D m hm K i) ⟶ Z :=
  (L.quotientFieldBorelOrbitSliceQuotient_exists_unique D m hm K i f hf).choose

include hf in
theorem quotientFieldBorelOrbitSliceQuotientFactor_triangle :
    (L.quotientFieldBorelOrbitSourceToSlice D m hm K i) ≫ (L.quotientFieldBorelOrbitSliceQuotientFactor D m hm K i f hf) = f :=
  (L.quotientFieldBorelOrbitSliceQuotient_exists_unique D m hm K i f hf).choose_spec.1

include hf in
theorem quotientFieldBorelOrbitSliceQuotientFactor_unique (b : (L.quotientFieldBorelOrbitSlice D m hm K i) ⟶ Z)
    (hb : (L.quotientFieldBorelOrbitSourceToSlice D m hm K i) ≫ b = f) : b = L.quotientFieldBorelOrbitSliceQuotientFactor D m hm K i f hf :=
  (L.quotientFieldBorelOrbitSliceQuotient_exists_unique D m hm K i f hf).choose_spec.2 b hb

theorem quotientFieldBorelOrbitSliceInvariant_iff_factor :
    ((L.quotientFieldBorelSourceRightAction D m hm K i) ≫ f = fst (L.quotientFieldBorelCoordinateSource D m hm K i) (L.quotientFieldBorel D m hm K).object ≫ f) ↔
      ∃! b : (L.quotientFieldBorelOrbitSlice D m hm K i) ⟶ Z, (L.quotientFieldBorelOrbitSourceToSlice D m hm K i) ≫ b = f := by
  constructor
  · exact L.quotientFieldBorelOrbitSliceQuotient_exists_unique D m hm K i f
  · rintro ⟨b,hb,_⟩
    rw [← hb,← Category.assoc,L.quotientFieldBorelOrbitSliceRight_invariant,Category.assoc]

def quotientFieldBorelOrbitSliceQuotientCofork : Cofork (fst (L.quotientFieldBorelCoordinateSource D m hm K i) (L.quotientFieldBorel D m hm K).object) (L.quotientFieldBorelSourceRightAction D m hm K i) :=
  Cofork.ofπ (L.quotientFieldBorelOrbitSourceToSlice D m hm K i) (L.quotientFieldBorelOrbitSliceRight_invariant D m hm K i).symm

def quotientFieldBorelOrbitSliceQuotientCoforkIsColimit :
    IsColimit (L.quotientFieldBorelOrbitSliceQuotientCofork D m hm K i) := by
  refine Cofork.IsColimit.mk' _ (fun s => ?_)
  let h := L.quotientFieldBorelOrbitSliceQuotient_exists_unique D m hm K i s.π s.condition.symm
  refine ⟨h.choose,h.choose_spec.1,?_⟩
  intro b hb
  exact h.choose_spec.2 b hb

include hf in
/-- Postcomposition preserves whole invariance, without geometry on the receiver. -/
theorem quotientFieldBorelOrbitSliceInvariant_postcomp {T : Over (NaiveOrthogonal.Base (A := K))}
    (g : Z ⟶ T) : (L.quotientFieldBorelSourceRightAction D m hm K i) ≫ (f ≫ g) = fst (L.quotientFieldBorelCoordinateSource D m hm K i) (L.quotientFieldBorel D m hm K).object ≫ (f ≫ g) := by
  simpa only [← Category.assoc] using congrArg (fun t => t ≫ g) hf

include hf in
theorem quotientFieldBorelOrbitSliceQuotientFactor_postcomp {T : Over (NaiveOrthogonal.Base (A := K))}
    (g : Z ⟶ T) :
    L.quotientFieldBorelOrbitSliceQuotientFactor D m hm K i
      (f ≫ g) (L.quotientFieldBorelOrbitSliceInvariant_postcomp D m hm K i f hf g) =
      (L.quotientFieldBorelOrbitSliceQuotientFactor D m hm K i f hf) ≫ g := by
  apply L.quotientFieldBorelOrbitSliceMap_hom_ext D m hm K i
  rw [L.quotientFieldBorelOrbitSliceQuotientFactor_triangle,← Category.assoc,
    L.quotientFieldBorelOrbitSliceQuotientFactor_triangle]

/-- The same old normalized chart recovers precisely the existing slice inclusion. -/
theorem quotientFieldBorelOrbitSliceChart_unique
    (b : (L.quotientFieldBorelOrbitSlice D m hm K i) ⟶ AffineEtaleReduction.affine (A := K) (chartRing (k := K) i))
    (hb : (L.quotientFieldBorelOrbitSourceToSlice D m hm K i) ≫ b = L.quotientFieldBorelChart D m hm K i) :
    b = L.quotientFieldBorelOrbitSliceToChart D m hm K i := by
  apply L.quotientFieldBorelOrbitSliceMap_hom_ext D m hm K i
  exact hb.trans (L.quotientFieldBorelOrbitSourceToSlice_chart D m hm K i).symm

/- Base changes needed for target restrictions and overlap descent. -/
section BaseChange
variable {T : Over (NaiveOrthogonal.Base (A := K))} (t : T ⟶ (L.quotientFieldBorelOrbitSlice D m hm K i))

/-- Entire Over pullback; geometry is derived through the forget functor. -/
theorem quotientFieldBorelOrbitSliceBaseChange_fppf :
    IsAffineHom (pullback.snd (L.quotientFieldBorelOrbitSourceToSlice D m hm K i) t).left ∧ Flat (pullback.snd (L.quotientFieldBorelOrbitSourceToSlice D m hm K i) t).left ∧
    Surjective (pullback.snd (L.quotientFieldBorelOrbitSourceToSlice D m hm K i) t).left ∧
    LocallyOfFinitePresentation (pullback.snd (L.quotientFieldBorelOrbitSourceToSlice D m hm K i) t).left := by
  have hs : IsPullback (pullback.fst (L.quotientFieldBorelOrbitSourceToSlice D m hm K i) t).left (pullback.snd (L.quotientFieldBorelOrbitSourceToSlice D m hm K i) t).left (L.quotientFieldBorelOrbitSourceToSlice D m hm K i).left t.left :=
    (IsPullback.of_hasPullback (L.quotientFieldBorelOrbitSourceToSlice D m hm K i) t).map (Over.forget _)
  letI := (L.quotientFieldBorelOrbitSourceToSlice_fppf D m hm K i).2.2.2
  exact ⟨MorphismProperty.of_isPullback (P := @IsAffineHom) hs inferInstance,
    MorphismProperty.of_isPullback (P := @Flat) hs inferInstance,
    MorphismProperty.of_isPullback (P := @Surjective) hs inferInstance,
    MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation) hs inferInstance⟩

theorem quotientFieldBorelOrbitSliceBaseChangeMap_isRegularEpi :
    IsRegularEpi (pullback.snd (L.quotientFieldBorelOrbitSourceToSlice D m hm K i) t) := by
  have hg := L.quotientFieldBorelOrbitSliceBaseChange_fppf D m hm K i t
  letI := hg.1
  letI := hg.2.1
  letI := hg.2.2.1
  exact AffineCoverMorphismDescent.isRegularEpi (pullback.snd (L.quotientFieldBorelOrbitSourceToSlice D m hm K i) t)

theorem quotientFieldBorelOrbitSliceBaseChangeMap_effectiveEpi :
    EffectiveEpi (pullback.snd (L.quotientFieldBorelOrbitSourceToSlice D m hm K i) t) := by
  letI := L.quotientFieldBorelOrbitSliceBaseChangeMap_isRegularEpi D m hm K i t
  infer_instance

/-- The same old Borel action on the entire pulled-back source. -/
def quotientFieldBorelOrbitSliceBaseChangeRight :
    (pullback (L.quotientFieldBorelOrbitSourceToSlice D m hm K i) t) ⊗ (L.quotientFieldBorel D m hm K).object ⟶ pullback (L.quotientFieldBorelOrbitSourceToSlice D m hm K i) t :=
  pullback.lift
    (lift (fst (pullback (L.quotientFieldBorelOrbitSourceToSlice D m hm K i) t) (L.quotientFieldBorel D m hm K).object ≫ pullback.fst (L.quotientFieldBorelOrbitSourceToSlice D m hm K i) t)
      (snd (pullback (L.quotientFieldBorelOrbitSourceToSlice D m hm K i) t) (L.quotientFieldBorel D m hm K).object) ≫ (L.quotientFieldBorelSourceRightAction D m hm K i))
    (fst (pullback (L.quotientFieldBorelOrbitSourceToSlice D m hm K i) t) (L.quotientFieldBorel D m hm K).object ≫ pullback.snd (L.quotientFieldBorelOrbitSourceToSlice D m hm K i) t) (by
      rw [Category.assoc,L.quotientFieldBorelOrbitSliceRight_invariant,← Category.assoc,lift_fst,
        Category.assoc,pullback.condition,← Category.assoc])

theorem quotientFieldBorelOrbitSliceBaseChangeRight_projections :
    (L.quotientFieldBorelOrbitSliceBaseChangeRight D m hm K i t) ≫ pullback.fst (L.quotientFieldBorelOrbitSourceToSlice D m hm K i) t =
      lift (fst (pullback (L.quotientFieldBorelOrbitSourceToSlice D m hm K i) t) (L.quotientFieldBorel D m hm K).object ≫ pullback.fst (L.quotientFieldBorelOrbitSourceToSlice D m hm K i) t)
        (snd (pullback (L.quotientFieldBorelOrbitSourceToSlice D m hm K i) t) (L.quotientFieldBorel D m hm K).object) ≫ (L.quotientFieldBorelSourceRightAction D m hm K i) ∧
    (L.quotientFieldBorelOrbitSliceBaseChangeRight D m hm K i t) ≫ pullback.snd (L.quotientFieldBorelOrbitSourceToSlice D m hm K i) t =
      fst (pullback (L.quotientFieldBorelOrbitSourceToSlice D m hm K i) t) (L.quotientFieldBorel D m hm K).object ≫ pullback.snd (L.quotientFieldBorelOrbitSourceToSlice D m hm K i) t :=
  ⟨pullback.lift_fst _ _ _,pullback.lift_snd _ _ _⟩

variable {Z' : Over (NaiveOrthogonal.Base (A := K))}
  (f' : pullback (L.quotientFieldBorelOrbitSourceToSlice D m hm K i) t ⟶ Z')
  (hf' : (L.quotientFieldBorelOrbitSliceBaseChangeRight D m hm K i t) ≫ f' =
    fst (pullback (L.quotientFieldBorelOrbitSourceToSlice D m hm K i) t) (L.quotientFieldBorel D m hm K).object ≫ f')

include hf' in
/-- Derived through both kernel projections, for every whole test. -/
theorem quotientFieldBorelOrbitSliceBaseChangeInvariant_fibres
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (x y : X ⟶ pullback (L.quotientFieldBorelOrbitSourceToSlice D m hm K i) t)
    (he : x ≫ pullback.snd (L.quotientFieldBorelOrbitSourceToSlice D m hm K i) t = y ≫ pullback.snd (L.quotientFieldBorelOrbitSourceToSlice D m hm K i) t) :
    x ≫ f' = y ≫ f' := by
  have heW : (x ≫ pullback.fst (L.quotientFieldBorelOrbitSourceToSlice D m hm K i) t) ≫ (L.quotientFieldBorelOrbitSourceToSlice D m hm K i) =
      (y ≫ pullback.fst (L.quotientFieldBorelOrbitSourceToSlice D m hm K i) t) ≫ (L.quotientFieldBorelOrbitSourceToSlice D m hm K i) := by
    simpa only [Category.assoc,pullback.condition] using congrArg (fun u => u ≫ t) he
  let r := pullback.lift (x ≫ pullback.fst (L.quotientFieldBorelOrbitSourceToSlice D m hm K i) t) (y ≫ pullback.fst (L.quotientFieldBorelOrbitSourceToSlice D m hm K i) t) heW ≫ (L.quotientFieldBorelOrbitSliceKernelPairIso D m hm K i).inv
  let h : X ⟶ (L.quotientFieldBorel D m hm K).object := r ≫ snd _ _
  have hr : r ≫ fst _ _ = x ≫ pullback.fst (L.quotientFieldBorelOrbitSourceToSlice D m hm K i) t ∧ r ≫ (L.quotientFieldBorelSourceRightAction D m hm K i) = y ≫ pullback.fst (L.quotientFieldBorelOrbitSourceToSlice D m hm K i) t := by
    constructor
    · rw [← (L.quotientFieldBorelOrbitSliceKernelPairIso_projections D m hm K i).1]
      simp only [r,Category.assoc,Iso.inv_hom_id_assoc,pullback.lift_fst]
    · rw [← (L.quotientFieldBorelOrbitSliceKernelPairIso_projections D m hm K i).2]
      simp only [r,Category.assoc,Iso.inv_hom_id_assoc,pullback.lift_snd]
  have hrLift : lift (x ≫ pullback.fst (L.quotientFieldBorelOrbitSourceToSlice D m hm K i) t) h = r := by
    apply CartesianMonoidalCategory.hom_ext
    · simpa only [lift_fst] using hr.1.symm
    · simp only [lift_snd,h]
  have hxy : lift x h ≫ (L.quotientFieldBorelOrbitSliceBaseChangeRight D m hm K i t) = y := by
    apply pullback.hom_ext
    · rw [Category.assoc,(L.quotientFieldBorelOrbitSliceBaseChangeRight_projections D m hm K i t).1]
      rw [← Category.assoc,comp_lift]
      simp only [← Category.assoc,lift_fst,lift_snd]
      rw [hrLift]
      exact hr.2
    · rw [Category.assoc,(L.quotientFieldBorelOrbitSliceBaseChangeRight_projections D m hm K i t).2,
        ← Category.assoc,lift_fst]
      exact he
  have ht := congrArg (fun u => lift x h ≫ u) hf'
  simpa only [← Category.assoc,hxy,lift_fst] using ht.symm

include hf' in
/-- Universal categorical quotient after every base change. -/
theorem quotientFieldBorelOrbitSliceBaseChangeQuotient_exists_unique :
    ∃! b : T ⟶ Z', pullback.snd (L.quotientFieldBorelOrbitSourceToSlice D m hm K i) t ≫ b = f' := by
  have hg := L.quotientFieldBorelOrbitSliceBaseChange_fppf D m hm K i t
  letI := hg.1
  letI := hg.2.1
  letI := hg.2.2.1
  exact AffineCoverMorphismDescent.exists_unique_factor (pullback.snd (L.quotientFieldBorelOrbitSourceToSlice D m hm K i) t) f'
    (L.quotientFieldBorelOrbitSliceBaseChangeInvariant_fibres D m hm K i t f' hf')

theorem quotientFieldBorelOrbitSliceBaseChangeInvariant_iff_factor :
    ((L.quotientFieldBorelOrbitSliceBaseChangeRight D m hm K i t) ≫ f' =
      fst (pullback (L.quotientFieldBorelOrbitSourceToSlice D m hm K i) t) (L.quotientFieldBorel D m hm K).object ≫ f') ↔
    ∃! b : T ⟶ Z', pullback.snd (L.quotientFieldBorelOrbitSourceToSlice D m hm K i) t ≫ b = f' := by
  constructor
  · exact L.quotientFieldBorelOrbitSliceBaseChangeQuotient_exists_unique D m hm K i t f'
  · rintro ⟨b,hb,_⟩
    rw [← hb,← Category.assoc,
      (L.quotientFieldBorelOrbitSliceBaseChangeRight_projections D m hm K i t).2,Category.assoc]

def quotientFieldBorelOrbitSliceBaseChangeQuotientCofork :
    Cofork (fst (pullback (L.quotientFieldBorelOrbitSourceToSlice D m hm K i) t) (L.quotientFieldBorel D m hm K).object) (L.quotientFieldBorelOrbitSliceBaseChangeRight D m hm K i t) :=
  Cofork.ofπ (pullback.snd (L.quotientFieldBorelOrbitSourceToSlice D m hm K i) t)
    (L.quotientFieldBorelOrbitSliceBaseChangeRight_projections D m hm K i t).2.symm

def quotientFieldBorelOrbitSliceBaseChangeQuotientCoforkIsColimit :
    IsColimit (L.quotientFieldBorelOrbitSliceBaseChangeQuotientCofork D m hm K i t) := by
  refine Cofork.IsColimit.mk' _ (fun s => ?_)
  let h := L.quotientFieldBorelOrbitSliceBaseChangeQuotient_exists_unique D m hm K i t s.π s.condition.symm
  refine ⟨h.choose,h.choose_spec.1,?_⟩
  intro b hb
  exact h.choose_spec.2 b hb

end BaseChange
end LocalDensityMass.BasedLattice
