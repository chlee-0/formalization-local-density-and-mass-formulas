import LocalDensityMass.Foundations.FlagVarieties.Orbits.OrbitOverlapTransition
import LocalDensityMass.Foundations.GroupSchemes.ProjectiveOrbitGlobalMap
import LocalDensityMass.Foundations.FlagVarieties.Orbits.OrbitSliceGlue
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.ProjectiveOrbitSliceOverlap
import LocalDensityMass.Geometry.Kernel.Quotients.QuotientBorelChartKernelPairLocalized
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

/-- Cover of the same true Q_K, from its primitive vector. -/
def quotientFieldBorelOrbitSourceCover : ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)).left.OpenCover :=
  orbitSourceCover (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) (L.quotientFieldBorelProjectiveVector_primitive D m hm K)

variable (i j : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K)))

theorem quotientFieldBorelOrbitSourcePair_scheme_square :
    IsPullback (L.quotientFieldBorelPairLeftRestriction D m hm K i j).left
      (L.quotientFieldBorelPairRightRestriction D m hm K i j).left
      (orbitCoordinateInclusion (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i).left (orbitCoordinateInclusion (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) j).left :=
  orbitPairSource_scheme_square (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j

def quotientFieldBorelOrbitSourcePairSchemeIso := orbitPairSourceSchemeIso (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j

theorem quotientFieldBorelOrbitSourcePairSchemeIso_projections :
    (L.quotientFieldBorelOrbitSourcePairSchemeIso D m hm K i j).hom ≫ pullback.fst _ _ =
      (L.quotientFieldBorelPairLeftRestriction D m hm K i j).left ∧
    (L.quotientFieldBorelOrbitSourcePairSchemeIso D m hm K i j).hom ≫ pullback.snd _ _ =
      (L.quotientFieldBorelPairRightRestriction D m hm K i j).left ∧
    (L.quotientFieldBorelOrbitSourcePairSchemeIso D m hm K i j).inv ≫
      (L.quotientFieldBorelPairLeftRestriction D m hm K i j).left = pullback.fst _ _ ∧
    (L.quotientFieldBorelOrbitSourcePairSchemeIso D m hm K i j).inv ≫
      (L.quotientFieldBorelPairRightRestriction D m hm K i j).left = pullback.snd _ _ :=
  orbitPairSourceSchemeIso_projections (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j

def quotientFieldBorelOrbitGluedLocal :
    (L.quotientFieldBorelCoordinateSource D m hm K i).left ⟶
      L.quotientFieldBorelOrbitGlued D m hm K :=
  (L.quotientFieldBorelOrbitSourceToSlice D m hm K i).left ≫
    L.quotientFieldBorelOrbitGluedChart D m hm K i

theorem quotientFieldBorelOrbitGluedLocal_pair :
    (L.quotientFieldBorelPairLeftRestriction D m hm K i j).left ≫
      L.quotientFieldBorelOrbitGluedLocal D m hm K i =
    (L.quotientFieldBorelPairRightRestriction D m hm K i j).left ≫
      L.quotientFieldBorelOrbitGluedLocal D m hm K j :=
  by
  have hl := congrArg (fun f => f.left) (L.quotientFieldBorelOrbitOverlapSource_projections D m hm K i j).1
  have hr := congrArg (fun f => f.left) (L.quotientFieldBorelOrbitOverlapOppositeSource_projections D m hm K i j).1
  have hs := congrArg (fun f => f.left) (L.quotientFieldBorelOrbitOverlapTransition_source D m hm K i j)
  have hg := L.quotientFieldBorelOrbitGluedChart_overlap D m hm K i j
  simp only [Over.comp_left] at hl hr hs
  have h0 := congrArg (fun f => f ≫ L.quotientFieldBorelOrbitGluedChart D m hm K i) hl.symm
  have h1 := congrArg (fun f => (L.quotientFieldBorelOrbitOverlapSource D m hm K i j).left ≫ f) hg.symm
  have h2 := congrArg (fun f => f ≫ (L.quotientFieldBorelOrbitOverlapInclusion D m hm K j i).left ≫
    L.quotientFieldBorelOrbitGluedChart D m hm K j) hs
  have h3 := congrArg (fun f => f ≫ L.quotientFieldBorelOrbitGluedChart D m hm K j) hr
  unfold quotientFieldBorelOrbitGluedLocal
  simp only [Category.assoc] at h0 h1 h2 h3 ⊢
  exact h0.trans (h1.trans (h2.trans h3))

/-- Whole compatibility on the pullback, retaining both old projections. -/
theorem quotientFieldBorelOrbitGluedLocal_pullback :
    pullback.fst (orbitCoordinateInclusion (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i).left
      (orbitCoordinateInclusion (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) j).left ≫ L.quotientFieldBorelOrbitGluedLocal D m hm K i =
    pullback.snd (orbitCoordinateInclusion (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i).left
      (orbitCoordinateInclusion (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) j).left ≫ L.quotientFieldBorelOrbitGluedLocal D m hm K j := by
  have h := congrArg (fun f => (L.quotientFieldBorelOrbitSourcePairSchemeIso D m hm K i j).inv ≫ f)
    (L.quotientFieldBorelOrbitGluedLocal_pair D m hm K i j)
  simpa only [← Category.assoc,
    (L.quotientFieldBorelOrbitSourcePairSchemeIso_projections D m hm K i j).2.2.1,
    (L.quotientFieldBorelOrbitSourcePairSchemeIso_projections D m hm K i j).2.2.2] using h

/-- Regular global map, with no gluing certificate premise. -/
def quotientFieldBorelOrbitGlobalMap : ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)).left ⟶
    L.quotientFieldBorelOrbitGlued D m hm K :=
  orbitSourceGlue (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) (L.quotientFieldBorelProjectiveVector_primitive D m hm K)
    (fun i => L.quotientFieldBorelOrbitGluedLocal D m hm K i)
    (fun i j => L.quotientFieldBorelOrbitGluedLocal_pullback D m hm K i j)

theorem quotientFieldBorelOrbitGlobalMap_restriction :
    (orbitCoordinateInclusion (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i).left ≫ L.quotientFieldBorelOrbitGlobalMap D m hm K =
      (L.quotientFieldBorelOrbitSourceToSlice D m hm K i).left ≫
        L.quotientFieldBorelOrbitGluedChart D m hm K i :=
  orbitSourceGlue_restriction (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) (L.quotientFieldBorelProjectiveVector_primitive D m hm K)
    (fun i => L.quotientFieldBorelOrbitGluedLocal D m hm K i)
    (fun i j => L.quotientFieldBorelOrbitGluedLocal_pullback D m hm K i j) i

theorem quotientFieldBorelOrbitGlobalMap_unique
    (f : ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)).left ⟶ L.quotientFieldBorelOrbitGlued D m hm K)
    (hf : ∀ i, (orbitCoordinateInclusion (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i).left ≫ f =
      (L.quotientFieldBorelOrbitSourceToSlice D m hm K i).left ≫
        L.quotientFieldBorelOrbitGluedChart D m hm K i) :
    f = L.quotientFieldBorelOrbitGlobalMap D m hm K := by
  apply orbitSourceCover_hom_ext (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) (L.quotientFieldBorelProjectiveVector_primitive D m hm K)
  intro i
  exact (hf i).trans (L.quotientFieldBorelOrbitGlobalMap_restriction D m hm K i).symm

theorem quotientFieldBorelOrbitGlobalMap_base :
    L.quotientFieldBorelOrbitGlobalMap D m hm K ≫ L.quotientFieldBorelOrbitGluedBase D m hm K =
      ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)).hom := by
  apply orbitSourceCover_hom_ext (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) (L.quotientFieldBorelProjectiveVector_primitive D m hm K)
  intro i
  have h1 := congrArg (fun f => f ≫ L.quotientFieldBorelOrbitGluedBase D m hm K)
    (L.quotientFieldBorelOrbitGlobalMap_restriction D m hm K i)
  have h2 := congrArg (fun f => (L.quotientFieldBorelOrbitSourceToSlice D m hm K i).left ≫ f)
    (L.quotientFieldBorelOrbitGluedChart_base D m hm K i)
  have h3 := (L.quotientFieldBorelOrbitSourceToSlice D m hm K i).w.trans
    (orbitCoordinateInclusion (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i).w.symm
  exact (Category.assoc _ _ _).symm.trans (h1.trans ((Category.assoc _ _ _).trans (h2.trans h3)))

def quotientFieldBorelOrbitGlobalMapOver : ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) ⟶
    L.quotientFieldBorelOrbitGluedOver D m hm K :=
  Over.homMk (L.quotientFieldBorelOrbitGlobalMap D m hm K)
    (L.quotientFieldBorelOrbitGlobalMap_base D m hm K)

theorem quotientFieldBorelOrbitGlobalMap_surjective :
    Surjective (L.quotientFieldBorelOrbitGlobalMap D m hm K) := by
  constructor
  intro x
  obtain ⟨i,z,hz⟩ := L.quotientFieldBorelOrbitGluedChart_jointly_surjective D m hm K x
  obtain ⟨w,hw⟩ := (L.quotientFieldBorelOrbitSourceToSlice_fppf D m hm K i).2.2.1.surj z
  refine ⟨(orbitCoordinateInclusion (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i).left w,?_⟩
  rw [← Scheme.Hom.comp_apply,L.quotientFieldBorelOrbitGlobalMap_restriction,
    Scheme.Hom.comp_apply,hw]
  exact hz

def quotientFieldBorelOrbitGluedChartOver :
    L.quotientFieldBorelOrbitSlice D m hm K i ⟶ L.quotientFieldBorelOrbitGluedOver D m hm K :=
  Over.homMk (L.quotientFieldBorelOrbitGluedChart D m hm K i)
    (L.quotientFieldBorelOrbitGluedChart_base D m hm K i)

theorem quotientFieldBorelOrbitGlobalMapOver_restriction :
    orbitCoordinateInclusion (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i ≫ L.quotientFieldBorelOrbitGlobalMapOver D m hm K =
      L.quotientFieldBorelOrbitSourceToSlice D m hm K i ≫
        L.quotientFieldBorelOrbitGluedChartOver D m hm K i := by
  apply Over.OverMorphism.ext
  exact L.quotientFieldBorelOrbitGlobalMap_restriction D m hm K i

end LocalDensityMass.BasedLattice
