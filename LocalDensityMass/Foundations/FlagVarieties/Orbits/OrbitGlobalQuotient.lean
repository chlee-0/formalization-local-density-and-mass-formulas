import LocalDensityMass.Foundations.FlagVarieties.Orbits.OrbitGlobalPair
import LocalDensityMass.Foundations.FlatDescent.AffineCoverMorphismDescent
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
attribute [local instance] overlapCentralQGroup overlapCentralQAffine overlapCentralQFT
variable (K : Type u) [Field K] [Algebra κ K]
attribute [local instance] overlapFieldQGroup overlapFieldQAffine overlapFieldQFT
open RepresentationProjectiveCharts TopologicalSpace
variable [IsAlgClosed K]
attribute [local instance] overlapGLGroup overlapOrbitMono overlapChartMono
  overlapSourceAffine overlapSourceFlat overlapSourceSurjective
  overlapOppositeAffine overlapOppositeFlat overlapOppositeSurjective


attribute [local instance] borelChartPairInclusionMono

local instance globalQuotientMapAffine : IsAffineHom (L.quotientFieldBorelOrbitGlobalMapOver D m hm K).left :=
  (L.quotientFieldBorelOrbitGlobalMap_fppf D m hm K).1
local instance globalQuotientMapFlat : Flat (L.quotientFieldBorelOrbitGlobalMapOver D m hm K).left :=
  (L.quotientFieldBorelOrbitGlobalMap_fppf D m hm K).2.1
local instance globalQuotientMapSurjective : Surjective (L.quotientFieldBorelOrbitGlobalMapOver D m hm K).left :=
  (L.quotientFieldBorelOrbitGlobalMap_fppf D m hm K).2.2.1
theorem quotientFieldBorelOrbitGlobalMap_isRegularEpi : IsRegularEpi (L.quotientFieldBorelOrbitGlobalMapOver D m hm K) :=
  AffineCoverMorphismDescent.isRegularEpi (L.quotientFieldBorelOrbitGlobalMapOver D m hm K)

theorem quotientFieldBorelOrbitGlobalMap_effectiveEpi : EffectiveEpi (L.quotientFieldBorelOrbitGlobalMapOver D m hm K) :=
  AffineCoverMorphismDescent.effectiveEpi (L.quotientFieldBorelOrbitGlobalMapOver D m hm K)

variable {Z : Over (NaiveOrthogonal.Base (A := K))} (f : ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) ⟶ Z)
  (hf : (RightInvariantAffine.action (L.quotientFieldBorel D m hm K).inclusion) ≫ f = fst ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorel D m hm K).object ≫ f)

include hf in
/-- Whole invariance retains both global kernel projections. -/
theorem quotientFieldBorelOrbitGlobalInvariant_pair :
    pullback.fst (L.quotientFieldBorelOrbitGlobalMapOver D m hm K) (L.quotientFieldBorelOrbitGlobalMapOver D m hm K) ≫ f = pullback.snd (L.quotientFieldBorelOrbitGlobalMapOver D m hm K) (L.quotientFieldBorelOrbitGlobalMapOver D m hm K) ≫ f := by
  apply (cancel_epi (L.quotientFieldBorelOrbitGlobalKernelPairIso D m hm K).hom).mp
  simpa only [← Category.assoc,
    (L.quotientFieldBorelOrbitGlobalKernelPairIso_hom_projections D m hm K).1,
    (L.quotientFieldBorelOrbitGlobalKernelPairIso_hom_projections D m hm K).2] using hf.symm

include hf in
/-- Every whole scheme test, with no target or test geometry restriction. -/
theorem quotientFieldBorelOrbitGlobalInvariant_fibres
    (T : Over (NaiveOrthogonal.Base (A := K))) (x y : T ⟶ ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)))
    (he : x ≫ (L.quotientFieldBorelOrbitGlobalMapOver D m hm K) = y ≫ (L.quotientFieldBorelOrbitGlobalMapOver D m hm K)) : x ≫ f = y ≫ f := by
  have ht := congrArg (fun u => pullback.lift x y he ≫ u)
    (L.quotientFieldBorelOrbitGlobalInvariant_pair D m hm K f hf)
  simpa only [← Category.assoc,pullback.lift_fst,pullback.lift_snd] using ht

include hf in
/-- Every target scheme over K owns ONE whole factor. No target geometry premise. -/
theorem quotientFieldBorelOrbitGlobalQuotient_exists_unique : ∃! a : (L.quotientFieldBorelOrbitGluedOver D m hm K) ⟶ Z, (L.quotientFieldBorelOrbitGlobalMapOver D m hm K) ≫ a = f :=
  AffineCoverMorphismDescent.exists_unique_factor (L.quotientFieldBorelOrbitGlobalMapOver D m hm K) f
    (L.quotientFieldBorelOrbitGlobalInvariant_fibres D m hm K f hf)

def quotientFieldBorelOrbitGlobalQuotientFactor : (L.quotientFieldBorelOrbitGluedOver D m hm K) ⟶ Z :=
  (L.quotientFieldBorelOrbitGlobalQuotient_exists_unique D m hm K f hf).choose

include hf in
theorem quotientFieldBorelOrbitGlobalQuotientFactor_triangle : (L.quotientFieldBorelOrbitGlobalMapOver D m hm K) ≫ (L.quotientFieldBorelOrbitGlobalQuotientFactor D m hm K f hf) = f :=
  (L.quotientFieldBorelOrbitGlobalQuotient_exists_unique D m hm K f hf).choose_spec.1

include hf in
theorem quotientFieldBorelOrbitGlobalQuotientFactor_unique (a : (L.quotientFieldBorelOrbitGluedOver D m hm K) ⟶ Z) (ha : (L.quotientFieldBorelOrbitGlobalMapOver D m hm K) ≫ a = f) : a = (L.quotientFieldBorelOrbitGlobalQuotientFactor D m hm K f hf) :=
  (L.quotientFieldBorelOrbitGlobalQuotient_exists_unique D m hm K f hf).choose_spec.2 a ha

theorem quotientFieldBorelOrbitGlobalInvariant_iff_factor :
    ((RightInvariantAffine.action (L.quotientFieldBorel D m hm K).inclusion) ≫ f = fst ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorel D m hm K).object ≫ f) ↔
      ∃! a : (L.quotientFieldBorelOrbitGluedOver D m hm K) ⟶ Z, (L.quotientFieldBorelOrbitGlobalMapOver D m hm K) ≫ a = f := by
  constructor
  · exact L.quotientFieldBorelOrbitGlobalQuotient_exists_unique D m hm K f
  · rintro ⟨a,ha,_⟩
    rw [← ha,← Category.assoc,L.quotientFieldBorelOrbitGlobalMap_right_invariant,Category.assoc]

def quotientFieldBorelOrbitGlobalQuotientCofork : Cofork (fst ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorel D m hm K).object) (RightInvariantAffine.action (L.quotientFieldBorel D m hm K).inclusion) :=
  Cofork.ofπ (L.quotientFieldBorelOrbitGlobalMapOver D m hm K) (L.quotientFieldBorelOrbitGlobalMap_right_invariant D m hm K).symm

def quotientFieldBorelOrbitGlobalQuotientCoforkIsColimit : IsColimit (L.quotientFieldBorelOrbitGlobalQuotientCofork D m hm K) := by
  refine Cofork.IsColimit.mk' _ (fun s => ?_)
  let h := L.quotientFieldBorelOrbitGlobalQuotient_exists_unique D m hm K s.π s.condition.symm
  refine ⟨h.choose,h.choose_spec.1,?_⟩
  intro b hb
  exact h.choose_spec.2 b hb

section BaseChange
variable {T : Over (NaiveOrthogonal.Base (A := K))} (t : T ⟶ (L.quotientFieldBorelOrbitGluedOver D m hm K))

/-- Entire Over pullback; geometry is derived through the forget functor. -/
theorem quotientFieldBorelOrbitGlobalBaseChange_fppf :
    IsAffineHom (pullback.snd (L.quotientFieldBorelOrbitGlobalMapOver D m hm K) t).left ∧ Flat (pullback.snd (L.quotientFieldBorelOrbitGlobalMapOver D m hm K) t).left ∧
    Surjective (pullback.snd (L.quotientFieldBorelOrbitGlobalMapOver D m hm K) t).left ∧
    LocallyOfFinitePresentation (pullback.snd (L.quotientFieldBorelOrbitGlobalMapOver D m hm K) t).left := by
  have hs : IsPullback (pullback.fst (L.quotientFieldBorelOrbitGlobalMapOver D m hm K) t).left (pullback.snd (L.quotientFieldBorelOrbitGlobalMapOver D m hm K) t).left (L.quotientFieldBorelOrbitGlobalMapOver D m hm K).left t.left :=
    (IsPullback.of_hasPullback (L.quotientFieldBorelOrbitGlobalMapOver D m hm K) t).map (Over.forget _)
  letI : MorphismProperty.IsStableUnderBaseChange (@IsAffineHom.{u}) := isAffineHom_isStableUnderBaseChange
  letI : MorphismProperty.IsStableUnderBaseChange (@Flat.{u}) := Flat.isStableUnderBaseChange
  letI : MorphismProperty.IsStableUnderBaseChange (@Surjective.{u}) := Surjective.instIsStableUnderBaseChangeScheme
  letI : MorphismProperty.IsStableUnderBaseChange (@LocallyOfFinitePresentation.{u}) := locallyOfFinitePresentation_isStableUnderBaseChange
  have hg := L.quotientFieldBorelOrbitGlobalMap_fppf D m hm K
  exact ⟨MorphismProperty.of_isPullback (P := @IsAffineHom.{u}) hs hg.1,
    MorphismProperty.of_isPullback (P := @Flat.{u}) hs hg.2.1,
    MorphismProperty.of_isPullback (P := @Surjective.{u}) hs hg.2.2.1,
    MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation.{u}) hs hg.2.2.2⟩

theorem quotientFieldBorelOrbitGlobalBaseChangeMap_isRegularEpi :
    IsRegularEpi (pullback.snd (L.quotientFieldBorelOrbitGlobalMapOver D m hm K) t) := by
  have hg := L.quotientFieldBorelOrbitGlobalBaseChange_fppf D m hm K t
  letI := hg.1
  letI := hg.2.1
  letI := hg.2.2.1
  exact AffineCoverMorphismDescent.isRegularEpi (pullback.snd (L.quotientFieldBorelOrbitGlobalMapOver D m hm K) t)

theorem quotientFieldBorelOrbitGlobalBaseChangeMap_effectiveEpi :
    EffectiveEpi (pullback.snd (L.quotientFieldBorelOrbitGlobalMapOver D m hm K) t) := by
  letI := L.quotientFieldBorelOrbitGlobalBaseChangeMap_isRegularEpi D m hm K t
  infer_instance

/-- The same old Borel action on the entire pulled-back source. -/
def quotientFieldBorelOrbitGlobalBaseChangeRight :
    (pullback (L.quotientFieldBorelOrbitGlobalMapOver D m hm K) t) ⊗ (L.quotientFieldBorel D m hm K).object ⟶ pullback (L.quotientFieldBorelOrbitGlobalMapOver D m hm K) t :=
  pullback.lift
    (lift (fst (pullback (L.quotientFieldBorelOrbitGlobalMapOver D m hm K) t) (L.quotientFieldBorel D m hm K).object ≫ pullback.fst (L.quotientFieldBorelOrbitGlobalMapOver D m hm K) t)
      (snd (pullback (L.quotientFieldBorelOrbitGlobalMapOver D m hm K) t) (L.quotientFieldBorel D m hm K).object) ≫ (RightInvariantAffine.action (L.quotientFieldBorel D m hm K).inclusion))
    (fst (pullback (L.quotientFieldBorelOrbitGlobalMapOver D m hm K) t) (L.quotientFieldBorel D m hm K).object ≫ pullback.snd (L.quotientFieldBorelOrbitGlobalMapOver D m hm K) t) (by
      rw [Category.assoc,L.quotientFieldBorelOrbitGlobalMap_right_invariant,← Category.assoc,lift_fst,
        Category.assoc,pullback.condition,← Category.assoc])

theorem quotientFieldBorelOrbitGlobalBaseChangeRight_projections :
    (L.quotientFieldBorelOrbitGlobalBaseChangeRight D m hm K t) ≫ pullback.fst (L.quotientFieldBorelOrbitGlobalMapOver D m hm K) t =
      lift (fst (pullback (L.quotientFieldBorelOrbitGlobalMapOver D m hm K) t) (L.quotientFieldBorel D m hm K).object ≫ pullback.fst (L.quotientFieldBorelOrbitGlobalMapOver D m hm K) t)
        (snd (pullback (L.quotientFieldBorelOrbitGlobalMapOver D m hm K) t) (L.quotientFieldBorel D m hm K).object) ≫ (RightInvariantAffine.action (L.quotientFieldBorel D m hm K).inclusion) ∧
    (L.quotientFieldBorelOrbitGlobalBaseChangeRight D m hm K t) ≫ pullback.snd (L.quotientFieldBorelOrbitGlobalMapOver D m hm K) t =
      fst (pullback (L.quotientFieldBorelOrbitGlobalMapOver D m hm K) t) (L.quotientFieldBorel D m hm K).object ≫ pullback.snd (L.quotientFieldBorelOrbitGlobalMapOver D m hm K) t :=
  ⟨pullback.lift_fst _ _ _,pullback.lift_snd _ _ _⟩

variable {Z' : Over (NaiveOrthogonal.Base (A := K))}
  (f' : pullback (L.quotientFieldBorelOrbitGlobalMapOver D m hm K) t ⟶ Z')
  (hf' : (L.quotientFieldBorelOrbitGlobalBaseChangeRight D m hm K t) ≫ f' =
    fst (pullback (L.quotientFieldBorelOrbitGlobalMapOver D m hm K) t) (L.quotientFieldBorel D m hm K).object ≫ f')

include hf' in
/-- Derived through both kernel projections, for every whole test. -/
theorem quotientFieldBorelOrbitGlobalBaseChangeInvariant_fibres
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (x y : X ⟶ pullback (L.quotientFieldBorelOrbitGlobalMapOver D m hm K) t)
    (he : x ≫ pullback.snd (L.quotientFieldBorelOrbitGlobalMapOver D m hm K) t = y ≫ pullback.snd (L.quotientFieldBorelOrbitGlobalMapOver D m hm K) t) :
    x ≫ f' = y ≫ f' := by
  have heW : (x ≫ pullback.fst (L.quotientFieldBorelOrbitGlobalMapOver D m hm K) t) ≫ (L.quotientFieldBorelOrbitGlobalMapOver D m hm K) =
      (y ≫ pullback.fst (L.quotientFieldBorelOrbitGlobalMapOver D m hm K) t) ≫ (L.quotientFieldBorelOrbitGlobalMapOver D m hm K) := by
    simpa only [Category.assoc,pullback.condition] using congrArg (fun u => u ≫ t) he
  let r := pullback.lift (x ≫ pullback.fst (L.quotientFieldBorelOrbitGlobalMapOver D m hm K) t) (y ≫ pullback.fst (L.quotientFieldBorelOrbitGlobalMapOver D m hm K) t) heW ≫ (L.quotientFieldBorelOrbitGlobalKernelPairIso D m hm K).inv
  let h : X ⟶ (L.quotientFieldBorel D m hm K).object := r ≫ snd _ _
  have hr : r ≫ fst _ _ = x ≫ pullback.fst (L.quotientFieldBorelOrbitGlobalMapOver D m hm K) t ∧ r ≫ (RightInvariantAffine.action (L.quotientFieldBorel D m hm K).inclusion) = y ≫ pullback.fst (L.quotientFieldBorelOrbitGlobalMapOver D m hm K) t := by
    constructor
    · rw [← (L.quotientFieldBorelOrbitGlobalKernelPairIso_hom_projections D m hm K).1]
      simp only [r,Category.assoc,Iso.inv_hom_id_assoc,pullback.lift_fst]
    · rw [← (L.quotientFieldBorelOrbitGlobalKernelPairIso_hom_projections D m hm K).2]
      simp only [r,Category.assoc,Iso.inv_hom_id_assoc,pullback.lift_snd]
  have hrLift : lift (x ≫ pullback.fst (L.quotientFieldBorelOrbitGlobalMapOver D m hm K) t) h = r := by
    apply CartesianMonoidalCategory.hom_ext
    · simpa only [lift_fst] using hr.1.symm
    · simp only [lift_snd,h]
  have hxy : lift x h ≫ (L.quotientFieldBorelOrbitGlobalBaseChangeRight D m hm K t) = y := by
    apply pullback.hom_ext
    · rw [Category.assoc,(L.quotientFieldBorelOrbitGlobalBaseChangeRight_projections D m hm K t).1]
      rw [← Category.assoc,comp_lift]
      simp only [← Category.assoc,lift_fst,lift_snd]
      rw [hrLift]
      exact hr.2
    · rw [Category.assoc,(L.quotientFieldBorelOrbitGlobalBaseChangeRight_projections D m hm K t).2,
        ← Category.assoc,lift_fst]
      exact he
  have ht := congrArg (fun u => lift x h ≫ u) hf'
  simpa only [← Category.assoc,hxy,lift_fst] using ht.symm

include hf' in
/-- Universal categorical quotient after every base change. -/
theorem quotientFieldBorelOrbitGlobalBaseChangeQuotient_exists_unique :
    ∃! b : T ⟶ Z', pullback.snd (L.quotientFieldBorelOrbitGlobalMapOver D m hm K) t ≫ b = f' := by
  have hg := L.quotientFieldBorelOrbitGlobalBaseChange_fppf D m hm K t
  letI := hg.1
  letI := hg.2.1
  letI := hg.2.2.1
  exact AffineCoverMorphismDescent.exists_unique_factor (pullback.snd (L.quotientFieldBorelOrbitGlobalMapOver D m hm K) t) f'
    (L.quotientFieldBorelOrbitGlobalBaseChangeInvariant_fibres D m hm K t f' hf')

theorem quotientFieldBorelOrbitGlobalBaseChangeInvariant_iff_factor :
    ((L.quotientFieldBorelOrbitGlobalBaseChangeRight D m hm K t) ≫ f' =
      fst (pullback (L.quotientFieldBorelOrbitGlobalMapOver D m hm K) t) (L.quotientFieldBorel D m hm K).object ≫ f') ↔
    ∃! b : T ⟶ Z', pullback.snd (L.quotientFieldBorelOrbitGlobalMapOver D m hm K) t ≫ b = f' := by
  constructor
  · exact L.quotientFieldBorelOrbitGlobalBaseChangeQuotient_exists_unique D m hm K t f'
  · rintro ⟨b,hb,_⟩
    rw [← hb,← Category.assoc,
      (L.quotientFieldBorelOrbitGlobalBaseChangeRight_projections D m hm K t).2,Category.assoc]

def quotientFieldBorelOrbitGlobalBaseChangeQuotientCofork :
    Cofork (fst (pullback (L.quotientFieldBorelOrbitGlobalMapOver D m hm K) t) (L.quotientFieldBorel D m hm K).object) (L.quotientFieldBorelOrbitGlobalBaseChangeRight D m hm K t) :=
  Cofork.ofπ (pullback.snd (L.quotientFieldBorelOrbitGlobalMapOver D m hm K) t)
    (L.quotientFieldBorelOrbitGlobalBaseChangeRight_projections D m hm K t).2.symm

def quotientFieldBorelOrbitGlobalBaseChangeQuotientCoforkIsColimit :
    IsColimit (L.quotientFieldBorelOrbitGlobalBaseChangeQuotientCofork D m hm K t) := by
  refine Cofork.IsColimit.mk' _ (fun s => ?_)
  let h := L.quotientFieldBorelOrbitGlobalBaseChangeQuotient_exists_unique D m hm K t s.π s.condition.symm
  refine ⟨h.choose,h.choose_spec.1,?_⟩
  intro b hb
  exact h.choose_spec.2 b hb

end BaseChange
end LocalDensityMass.BasedLattice
