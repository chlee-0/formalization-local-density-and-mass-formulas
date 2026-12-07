import LocalDensityMass.Foundations.FlagVarieties.Orbits.OrbitCartesian
import LocalDensityMass.Foundations.GroupSchemes.OrbitAtlasRelation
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

/-- The prior regular chart action retains its whole multiplication triangle. -/
theorem quotientFieldBorelOrbitLocalRight_triangle (i : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :
    (L.quotientFieldBorelSourceRightAction D m hm K i) ≫ (orbitCoordinateInclusion (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i) =
      (fst (L.quotientFieldBorelCoordinateSource D m hm K i) (L.quotientFieldBorel D m hm K).object ≫ (orbitCoordinateInclusion (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i)) * (snd _ _ ≫ (L.quotientFieldBorel D m hm K).inclusion) :=
  orbitSourceRightAction_triangle (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorel D m hm K).object (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorel D m hm K).inclusion (L.quotientFieldBorelProjectiveVector D m hm K)
    (L.quotientFieldBorelProjectiveVector_primitive D m hm K) (L.quotientFieldBorelLine_preserved D m hm K) i

/-- Equal whole slice values give the same old unique Borel difference. -/
theorem quotientFieldBorelOrbitSliceMap_fibres (i : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K)))
    (T : Over (NaiveOrthogonal.Base (A := K))) (x y : T ⟶ (L.quotientFieldBorelCoordinateSource D m hm K i))
    (he : x ≫ (L.quotientFieldBorelOrbitSourceToSlice D m hm K i) = y ≫ (L.quotientFieldBorelOrbitSourceToSlice D m hm K i)) :
    ∃! h : T ⟶ (L.quotientFieldBorel D m hm K).object, h ≫ (L.quotientFieldBorel D m hm K).inclusion = (x ≫ (orbitCoordinateInclusion (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i))⁻¹ * (y ≫ (orbitCoordinateInclusion (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i)) :=
  OrbitAtlasRelation.local_fibres_of_iso (L.quotientFieldBorel D m hm K).inclusion (orbitCoordinateInclusion (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i) (L.quotientFieldBorelOrbitSourceToSlice D m hm K i)
    (L.quotientFieldBorelOrbitSliceKernelPairIso D m hm K i) (L.quotientFieldBorelOrbitSliceKernelPairIso_difference D m hm K i) T x y he

/-- Whole Borel invariance of the global map, for every scheme test. -/
theorem quotientFieldBorelOrbitGlobalMap_invariant_tests
    (T : Over (NaiveOrthogonal.Base (A := K))) (x : T ⟶ ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm))) (h : T ⟶ (L.quotientFieldBorel D m hm K).object) :
    (x * (h ≫ (L.quotientFieldBorel D m hm K).inclusion)) ≫ (L.quotientFieldBorelOrbitGlobalMapOver D m hm K) = x ≫ (L.quotientFieldBorelOrbitGlobalMapOver D m hm K) :=
  OrbitAtlasRelation.invariant_tests (L.quotientFieldBorelOrbitSourceCover D m hm K) (L.quotientFieldBorel D m hm K).inclusion
    (fun i => (L.quotientFieldBorelOrbitSlice D m hm K i)) (fun i => (L.quotientFieldBorelOrbitGluedChartOver D m hm K i))
    (fun i => (L.quotientFieldBorelOrbitSourceToSlice D m hm K i)) (L.quotientFieldBorelOrbitGlobalMapOver D m hm K)
    (fun i => (L.quotientFieldBorelOrbitGlobalMapOver_restriction D m hm K i))
    (fun i => (L.quotientFieldBorelSourceRightAction D m hm K i))
    (fun i => (L.quotientFieldBorelOrbitLocalRight_triangle D m hm K i))
    (fun i => (L.quotientFieldBorelOrbitSliceRight_invariant D m hm K i)) T x h

/-- The whole regular OLD right action has the global quotient invariance equation. -/
theorem quotientFieldBorelOrbitGlobalMap_right_invariant :
    RightInvariantAffine.action (L.quotientFieldBorel D m hm K).inclusion ≫ (L.quotientFieldBorelOrbitGlobalMapOver D m hm K) = fst ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorel D m hm K).object ≫ (L.quotientFieldBorelOrbitGlobalMapOver D m hm K) :=
  L.quotientFieldBorelOrbitGlobalMap_invariant_tests D m hm K _ (fst _ _) (snd _ _)

/-- Source gluing gives the whole inverse Borel difference globally. -/
theorem quotientFieldBorelOrbitGlobalMap_fibres
    (T : Over (NaiveOrthogonal.Base (A := K))) (x y : T ⟶ ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm))) (he : x ≫ (L.quotientFieldBorelOrbitGlobalMapOver D m hm K) = y ≫ (L.quotientFieldBorelOrbitGlobalMapOver D m hm K)) :
    ∃! h : T ⟶ (L.quotientFieldBorel D m hm K).object, h ≫ (L.quotientFieldBorel D m hm K).inclusion = x⁻¹ * y :=
  OrbitAtlasRelation.fibres (L.quotientFieldBorelOrbitSourceCover D m hm K) (L.quotientFieldBorel D m hm K).inclusion
    (fun i => (L.quotientFieldBorelOrbitSlice D m hm K i)) (fun i => (L.quotientFieldBorelOrbitGluedChartOver D m hm K i))
    (fun i => (L.quotientFieldBorelOrbitSourceToSlice D m hm K i)) (L.quotientFieldBorelOrbitGlobalMapOver D m hm K)
    (fun i => (L.quotientFieldBorelOrbitGlobalMapOver_restriction D m hm K i))
    (fun i => (L.quotientFieldBorelOrbitGlobalMap_chart_square D m hm K i))
    (fun i T p r he => (L.quotientFieldBorelOrbitSliceMap_fibres D m hm K i) T p r he) T x y he

/-- Both directions of the all-scheme Borel fibre criterion. -/
theorem quotientFieldBorelOrbitGlobalMap_fibres_iff
    (T : Over (NaiveOrthogonal.Base (A := K))) (x y : T ⟶ ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm))) :
    x ≫ (L.quotientFieldBorelOrbitGlobalMapOver D m hm K) = y ≫ (L.quotientFieldBorelOrbitGlobalMapOver D m hm K) ↔ ∃! h : T ⟶ (L.quotientFieldBorel D m hm K).object, h ≫ (L.quotientFieldBorel D m hm K).inclusion = x⁻¹ * y := by
  constructor
  · exact L.quotientFieldBorelOrbitGlobalMap_fibres D m hm K T x y
  · rintro ⟨h,hh,_⟩
    have hy : x * (h ≫ (L.quotientFieldBorel D m hm K).inclusion) = y := by rw [hh,mul_inv_cancel_left]
    have hi := L.quotientFieldBorelOrbitGlobalMap_invariant_tests D m hm K T x h
    rw [hy] at hi
    exact hi.symm

/-- The same E×H is the global kernel pair, with both inverses. -/
def quotientFieldBorelOrbitGlobalKernelPairIso :
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) ⊗ (L.quotientFieldBorel D m hm K).object ≅ pullback (L.quotientFieldBorelOrbitGlobalMapOver D m hm K) (L.quotientFieldBorelOrbitGlobalMapOver D m hm K) :=
  OrbitChartKernelPair.iso (L.quotientFieldBorel D m hm K).inclusion (𝟙 ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm))) (L.quotientFieldBorelOrbitGlobalMapOver D m hm K) (RightInvariantAffine.action (L.quotientFieldBorel D m hm K).inclusion)
    (by simp only [Category.comp_id,RightInvariantAffine.action])
    (L.quotientFieldBorelOrbitGlobalMap_right_invariant D m hm K) (fun T x y he => by
      simpa only [Category.comp_id] using (L.quotientFieldBorelOrbitGlobalMap_fibres D m hm K) T x y he)

/-- Both hom projections are the first projection and OLD regular right action. -/
theorem quotientFieldBorelOrbitGlobalKernelPairIso_hom_projections :
    (L.quotientFieldBorelOrbitGlobalKernelPairIso D m hm K).hom ≫ pullback.fst _ _ = fst ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorel D m hm K).object ∧
    (L.quotientFieldBorelOrbitGlobalKernelPairIso D m hm K).hom ≫ pullback.snd _ _ = (RightInvariantAffine.action (L.quotientFieldBorel D m hm K).inclusion) :=
  ⟨OrbitChartKernelPair.toPair_fst (L.quotientFieldBorelOrbitGlobalMapOver D m hm K) (RightInvariantAffine.action (L.quotientFieldBorel D m hm K).inclusion) (L.quotientFieldBorelOrbitGlobalMap_right_invariant D m hm K),OrbitChartKernelPair.toPair_snd (L.quotientFieldBorelOrbitGlobalMapOver D m hm K) (RightInvariantAffine.action (L.quotientFieldBorel D m hm K).inclusion) (L.quotientFieldBorelOrbitGlobalMap_right_invariant D m hm K)⟩

/-- All FOUR hom/inv projection equations retain both old maps. -/
theorem quotientFieldBorelOrbitGlobalKernelPairIso_projections :
    (L.quotientFieldBorelOrbitGlobalKernelPairIso D m hm K).hom ≫ pullback.fst _ _ = fst ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorel D m hm K).object ∧
    (L.quotientFieldBorelOrbitGlobalKernelPairIso D m hm K).hom ≫ pullback.snd _ _ = (RightInvariantAffine.action (L.quotientFieldBorel D m hm K).inclusion) ∧
    (L.quotientFieldBorelOrbitGlobalKernelPairIso D m hm K).inv ≫ fst ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorel D m hm K).object = pullback.fst _ _ ∧
    (L.quotientFieldBorelOrbitGlobalKernelPairIso D m hm K).inv ≫ (RightInvariantAffine.action (L.quotientFieldBorel D m hm K).inclusion) = pullback.snd _ _ := by
  have hp := (L.quotientFieldBorelOrbitGlobalKernelPairIso_hom_projections D m hm K)
  refine ⟨hp.1,hp.2,?_,?_⟩
  · rw [← hp.1,Iso.inv_hom_id_assoc]
  · rw [← hp.2,Iso.inv_hom_id_assoc]

theorem quotientFieldBorelOrbitGlobalKernelPairIso_inverses :
    (L.quotientFieldBorelOrbitGlobalKernelPairIso D m hm K).hom ≫ (L.quotientFieldBorelOrbitGlobalKernelPairIso D m hm K).inv = 𝟙 _ ∧ (L.quotientFieldBorelOrbitGlobalKernelPairIso D m hm K).inv ≫ (L.quotientFieldBorelOrbitGlobalKernelPairIso D m hm K).hom = 𝟙 _ :=
  ⟨Iso.hom_inv_id _,Iso.inv_hom_id _⟩

/-- The inverse is the whole Borel inverse difference. -/
theorem quotientFieldBorelOrbitGlobalKernelPairIso_difference :
    (L.quotientFieldBorelOrbitGlobalKernelPairIso D m hm K).inv ≫ (snd ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorel D m hm K).object ≫ (L.quotientFieldBorel D m hm K).inclusion) =
      (pullback.fst (L.quotientFieldBorelOrbitGlobalMapOver D m hm K) (L.quotientFieldBorelOrbitGlobalMapOver D m hm K))⁻¹ * pullback.snd (L.quotientFieldBorelOrbitGlobalMapOver D m hm K) (L.quotientFieldBorelOrbitGlobalMapOver D m hm K) := by
  change OrbitChartKernelPair.fromPair (L.quotientFieldBorel D m hm K).inclusion (𝟙 ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm))) (L.quotientFieldBorelOrbitGlobalMapOver D m hm K) _ ≫ _ = _
  simpa only [OrbitChartKernelPair.difference,Category.comp_id] using
    (OrbitChartKernelPair.fromPair_difference (L.quotientFieldBorel D m hm K).inclusion (𝟙 ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm))) (L.quotientFieldBorelOrbitGlobalMapOver D m hm K) (fun T x y he => by
      simpa only [Category.comp_id] using (L.quotientFieldBorelOrbitGlobalMap_fibres D m hm K) T x y he))

/-- The whole global kernel square is cartesian in the underlying category Scheme. -/
theorem quotientFieldBorelOrbitGlobalKernelPair_scheme_square :
    IsPullback (fst ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorel D m hm K).object).left (RightInvariantAffine.action (L.quotientFieldBorel D m hm K).inclusion).left
      (L.quotientFieldBorelOrbitGlobalMap D m hm K) (L.quotientFieldBorelOrbitGlobalMap D m hm K) := by
  have hp := (L.quotientFieldBorelOrbitGlobalKernelPairIso_hom_projections D m hm K)
  have hs : IsPullback (fst ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorel D m hm K).object) (RightInvariantAffine.action (L.quotientFieldBorel D m hm K).inclusion) (L.quotientFieldBorelOrbitGlobalMapOver D m hm K) (L.quotientFieldBorelOrbitGlobalMapOver D m hm K) :=
    IsPullback.of_iso_pullback ⟨(L.quotientFieldBorelOrbitGlobalMap_right_invariant D m hm K).symm⟩ (L.quotientFieldBorelOrbitGlobalKernelPairIso D m hm K) hp.1 hp.2
  exact hs.map (Over.forget _)

/-- Literal underlying Scheme pullback, without an unproved product comparison. -/
def quotientFieldBorelOrbitGlobalKernelPairSchemeIso :
    (((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) ⊗ (L.quotientFieldBorel D m hm K).object).left ≅ pullback (L.quotientFieldBorelOrbitGlobalMap D m hm K) (L.quotientFieldBorelOrbitGlobalMap D m hm K) :=
  (L.quotientFieldBorelOrbitGlobalKernelPair_scheme_square D m hm K).isoPullback

/-- Both inverses and all FOUR whole Scheme projection equations. -/
theorem quotientFieldBorelOrbitGlobalKernelPairSchemeIso_projections :
    (L.quotientFieldBorelOrbitGlobalKernelPairSchemeIso D m hm K).hom ≫ pullback.fst _ _ = (fst ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorel D m hm K).object).left ∧
    (L.quotientFieldBorelOrbitGlobalKernelPairSchemeIso D m hm K).hom ≫ pullback.snd _ _ = (RightInvariantAffine.action (L.quotientFieldBorel D m hm K).inclusion).left ∧
    (L.quotientFieldBorelOrbitGlobalKernelPairSchemeIso D m hm K).inv ≫ (fst ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorel D m hm K).object).left = pullback.fst _ _ ∧
    (L.quotientFieldBorelOrbitGlobalKernelPairSchemeIso D m hm K).inv ≫ (RightInvariantAffine.action (L.quotientFieldBorel D m hm K).inclusion).left = pullback.snd _ _ :=
  ⟨IsPullback.isoPullback_hom_fst _,IsPullback.isoPullback_hom_snd _,
    IsPullback.isoPullback_inv_fst _,IsPullback.isoPullback_inv_snd _⟩

end LocalDensityMass.BasedLattice
