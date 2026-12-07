import LocalDensityMass.Foundations.FlagVarieties.Orbits.OrbitGlobalMap
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.OpenAtlasCartesian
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


variable (i j : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K)))

/-- The OLD overlap square, on the same named old maps. -/
theorem quotientFieldBorelOrbitOverlapSource_scheme_square :
    IsPullback (L.quotientFieldBorelPairLeftRestriction D m hm K i j).left (L.quotientFieldBorelOrbitOverlapSource D m hm K i j).left (L.quotientFieldBorelOrbitSourceToSlice D m hm K i).left (L.quotientFieldBorelOrbitOverlapInclusion D m hm K i j).left :=
  orbitSourcePairSlice_scheme_square (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K)
    (L.quotientFieldBorelSaturatedOrbitToPunctured D m hm K) (L.quotientFieldBorelSaturatedOrbitMap D m hm K)
    (L.quotientFieldBorelOrbitSliceSource_triangle D m hm K) i j

/-- Canonical comparison to the global chart pullback. -/
def quotientFieldBorelOrbitChartComparison :
    (L.quotientFieldBorelCoordinateSource D m hm K i).left ⟶
      pullback (L.quotientFieldBorelOrbitGlobalMap D m hm K) (L.quotientFieldBorelOrbitGluedChart D m hm K i) :=
  pullback.lift (orbitCoordinateInclusion (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i).left (L.quotientFieldBorelOrbitSourceToSlice D m hm K i).left
    (L.quotientFieldBorelOrbitGlobalMap_restriction D m hm K i)

/-- Both canonical projections are the OLD inclusion and corrected quotient map. -/
theorem quotientFieldBorelOrbitChartComparison_projections :
    (L.quotientFieldBorelOrbitChartComparison D m hm K i) ≫ pullback.fst _ _ = (orbitCoordinateInclusion (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i).left ∧
    (L.quotientFieldBorelOrbitChartComparison D m hm K i) ≫ pullback.snd _ _ = (L.quotientFieldBorelOrbitSourceToSlice D m hm K i).left :=
  ⟨pullback.lift_fst _ _ _,pullback.lift_snd _ _ _⟩
local instance cartesianSourceOpen (i : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :
    IsOpenImmersion (orbitCoordinateInclusion (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i).left := by
  change IsOpenImmersion (orbitSourceOpen ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineBasis D m hm K) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i).ι
  infer_instance

local instance cartesianChartOpen (i : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) : IsOpenImmersion (L.quotientFieldBorelOrbitGluedChart D m hm K i) :=
  L.quotientFieldBorelOrbitGluedChart_open D m hm K i
local instance cartesianOverlapOpen (i j : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) : IsOpenImmersion (L.quotientFieldBorelOrbitOverlapInclusion D m hm K i j).left :=
  L.quotientFieldBorelOrbitOverlapInclusion_open D m hm K i j

/-- The whole global preimage of chart i is EXACTLY the same OLD source Wi. -/
theorem quotientFieldBorelOrbitGlobalMap_chart_preimage :
    (L.quotientFieldBorelOrbitGlobalMap D m hm K) ⁻¹ᵁ (L.quotientFieldBorelOrbitGluedChart D m hm K i).opensRange = (orbitCoordinateInclusion (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i).left.opensRange := by
  exact OpenAtlasCartesian.chart_preimage
    (fun i => (L.quotientFieldBorelCoordinateSource D m hm K i).left)
    (fun i => (L.quotientFieldBorelOrbitSlice D m hm K i).left)
    (fun i => (orbitCoordinateInclusion (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i).left) (fun i => (L.quotientFieldBorelOrbitGluedChart D m hm K i)) (fun i => (L.quotientFieldBorelOrbitSourceToSlice D m hm K i).left)
    (L.quotientFieldBorelOrbitGlobalMap D m hm K) (fun i => (L.quotientFieldBorelOrbitGlobalMap_restriction D m hm K i))
    (fun x => (L.quotientFieldBorelOrbitSourceCover D m hm K).exists_eq x)
    (fun i j => (L.quotientFieldBorelPairSource D m hm K i j).left)
    (fun i j => (L.quotientFieldBorelOrbitOverlap D m hm K i j).left)
    (fun i j => (L.quotientFieldBorelPairLeftRestriction D m hm K i j).left) (fun i j => (L.quotientFieldBorelPairRightRestriction D m hm K i j).left)
    (fun i j => (L.quotientFieldBorelOrbitOverlapSource D m hm K i j).left) (fun i j => (L.quotientFieldBorelOrbitOverlapInclusion D m hm K i j).left)
    (fun i j => (L.quotientFieldBorelOrbitOverlapTransition D m hm K i j).left ≫ (L.quotientFieldBorelOrbitOverlapInclusion D m hm K j i).left)
    (fun i j => (L.quotientFieldBorelOrbitOverlapSource_scheme_square D m hm K i j))
    (fun i j => (L.quotientFieldBorelOrbitGluedChart_isPullback D m hm K i j))
    (fun i j => (L.quotientFieldBorelOrbitSourcePair_scheme_square D m hm K i j).w) i

/-- The whole Scheme square, not just a chartwise or pointwise certificate. -/
theorem quotientFieldBorelOrbitGlobalMap_chart_square :
    IsPullback (orbitCoordinateInclusion (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i).left (L.quotientFieldBorelOrbitSourceToSlice D m hm K i).left (L.quotientFieldBorelOrbitGlobalMap D m hm K) (L.quotientFieldBorelOrbitGluedChart D m hm K i) :=
  (IsOpenImmersion.isPullback (L.quotientFieldBorelOrbitSourceToSlice D m hm K i).left (orbitCoordinateInclusion (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i).left (L.quotientFieldBorelOrbitGluedChart D m hm K i) (L.quotientFieldBorelOrbitGlobalMap D m hm K)
    (L.quotientFieldBorelOrbitGlobalMap_restriction D m hm K i) (L.quotientFieldBorelOrbitGlobalMap_chart_preimage D m hm K i)).flip

/-- Same OLD Wi is isomorphic to the global chart pullback. -/
def quotientFieldBorelOrbitChartPullbackIso :
    (L.quotientFieldBorelCoordinateSource D m hm K i).left ≅ pullback (L.quotientFieldBorelOrbitGlobalMap D m hm K) (L.quotientFieldBorelOrbitGluedChart D m hm K i) :=
  (L.quotientFieldBorelOrbitGlobalMap_chart_square D m hm K i).isoPullback

/-- Both inverse fields and all FOUR hom/inv projection equations. -/
theorem quotientFieldBorelOrbitChartPullbackIso_projections :
    (L.quotientFieldBorelOrbitChartPullbackIso D m hm K i).hom ≫ pullback.fst _ _ = (orbitCoordinateInclusion (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i).left ∧
    (L.quotientFieldBorelOrbitChartPullbackIso D m hm K i).hom ≫ pullback.snd _ _ = (L.quotientFieldBorelOrbitSourceToSlice D m hm K i).left ∧
    (L.quotientFieldBorelOrbitChartPullbackIso D m hm K i).inv ≫ (orbitCoordinateInclusion (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i).left = pullback.fst _ _ ∧
    (L.quotientFieldBorelOrbitChartPullbackIso D m hm K i).inv ≫ (L.quotientFieldBorelOrbitSourceToSlice D m hm K i).left = pullback.snd _ _ :=
  ⟨IsPullback.isoPullback_hom_fst _,IsPullback.isoPullback_hom_snd _,
    IsPullback.isoPullback_inv_fst _,IsPullback.isoPullback_inv_snd _⟩

theorem quotientFieldBorelOrbitChartPullbackIso_hom :
    (L.quotientFieldBorelOrbitChartPullbackIso D m hm K i).hom = (L.quotientFieldBorelOrbitChartComparison D m hm K i) := by
  apply pullback.hom_ext
  · exact (L.quotientFieldBorelOrbitChartPullbackIso_projections D m hm K i).1.trans
      (L.quotientFieldBorelOrbitChartComparison_projections D m hm K i).1.symm
  · exact (L.quotientFieldBorelOrbitChartPullbackIso_projections D m hm K i).2.1.trans
      (L.quotientFieldBorelOrbitChartComparison_projections D m hm K i).2.symm

theorem quotientFieldBorelOrbitChartComparison_isIso :
    IsIso (L.quotientFieldBorelOrbitChartComparison D m hm K i) := by
  rw [← (L.quotientFieldBorelOrbitChartPullbackIso_hom D m hm K i)]
  infer_instance

/-- Global geometry follows from the cartesian chart squares and OLD fppf maps. -/
theorem quotientFieldBorelOrbitGlobalMap_fppf :
    IsAffineHom (L.quotientFieldBorelOrbitGlobalMap D m hm K) ∧ Flat (L.quotientFieldBorelOrbitGlobalMap D m hm K) ∧ Surjective (L.quotientFieldBorelOrbitGlobalMap D m hm K) ∧ LocallyOfFinitePresentation (L.quotientFieldBorelOrbitGlobalMap D m hm K) := by
  letI : IsZariskiLocalAtTarget (@IsAffineHom.{u}) :=
    @HasAffineProperty.instIsZariskiLocalAtTarget _ _ instHasAffinePropertyIsAffineHomIsAffine
  letI : IsZariskiLocalAtTarget (@Flat.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtTarget (P := @Flat.{u}) (Q := RingHom.Flat)
  letI : IsZariskiLocalAtTarget (@LocallyOfFinitePresentation.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtTarget
      (P := @LocallyOfFinitePresentation.{u}) (Q := RingHom.FinitePresentation)
  have derive (P : MorphismProperty Scheme.{u}) [IsZariskiLocalAtTarget P]
      (hq : ∀ i : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K)), P (L.quotientFieldBorelOrbitSourceToSlice D m hm K i).left) : P (L.quotientFieldBorelOrbitGlobalMap D m hm K) :=
    OpenAtlasCartesian.property_of_squares
      (fun i => (L.quotientFieldBorelCoordinateSource D m hm K i).left)
      (fun i => (L.quotientFieldBorelOrbitSlice D m hm K i).left)
      (fun i => (orbitCoordinateInclusion (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i).left)
      (fun i => (L.quotientFieldBorelOrbitGluedChart D m hm K i))
      (fun i => (L.quotientFieldBorelOrbitSourceToSlice D m hm K i).left) (L.quotientFieldBorelOrbitGlobalMap D m hm K) P
      (fun x => (L.quotientFieldBorelOrbitGluedChart_jointly_surjective D m hm K) x)
      (fun i => (L.quotientFieldBorelOrbitGlobalMap_chart_square D m hm K i)) hq
  exact ⟨derive (@IsAffineHom.{u}) (fun i => (L.quotientFieldBorelOrbitSourceToSlice_fppf D m hm K i).1),
    derive (@Flat.{u}) (fun i => (L.quotientFieldBorelOrbitSourceToSlice_fppf D m hm K i).2.1),
    (L.quotientFieldBorelOrbitGlobalMap_surjective D m hm K),
    derive (@LocallyOfFinitePresentation.{u}) (fun i => (L.quotientFieldBorelOrbitSourceToSlice_fppf D m hm K i).2.2.2)⟩

/-- Every receiving Scheme has the affine-fppf pullback cover. -/
theorem quotientFieldBorelOrbitGlobalMap_baseChange_fppf
    (T : Scheme.{u}) (f : T ⟶ (L.quotientFieldBorelOrbitGlued D m hm K)) :
    IsAffineHom (pullback.snd (L.quotientFieldBorelOrbitGlobalMap D m hm K) f) ∧ Flat (pullback.snd (L.quotientFieldBorelOrbitGlobalMap D m hm K) f) ∧
    Surjective (pullback.snd (L.quotientFieldBorelOrbitGlobalMap D m hm K) f) ∧ LocallyOfFinitePresentation (pullback.snd (L.quotientFieldBorelOrbitGlobalMap D m hm K) f) := by
  letI : MorphismProperty.IsStableUnderBaseChange (@IsAffineHom.{u}) :=
    isAffineHom_isStableUnderBaseChange
  letI : MorphismProperty.IsStableUnderBaseChange (@Flat.{u}) := Flat.isStableUnderBaseChange
  letI : MorphismProperty.IsStableUnderBaseChange (@Surjective.{u}) :=
    Surjective.instIsStableUnderBaseChangeScheme
  letI : MorphismProperty.IsStableUnderBaseChange (@LocallyOfFinitePresentation.{u}) :=
    locallyOfFinitePresentation_isStableUnderBaseChange
  have hg := (L.quotientFieldBorelOrbitGlobalMap_fppf D m hm K)
  exact ⟨MorphismProperty.of_isPullback (P := @IsAffineHom.{u}) (IsPullback.of_hasPullback _ _) hg.1,
    MorphismProperty.of_isPullback (P := @Flat.{u}) (IsPullback.of_hasPullback _ _) hg.2.1,
    MorphismProperty.of_isPullback (P := @Surjective.{u}) (IsPullback.of_hasPullback _ _) hg.2.2.1,
    MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation.{u}) (IsPullback.of_hasPullback _ _) hg.2.2.2⟩

end LocalDensityMass.BasedLattice
