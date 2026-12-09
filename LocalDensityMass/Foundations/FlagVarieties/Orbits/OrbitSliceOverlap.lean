import LocalDensityMass.Foundations.AffineGeometry.Morphisms.ProjectiveOrbitSliceOverlap
import LocalDensityMass.Geometry.Kernel.Quotients.QuotientBorelChartKernelPairLocalized
import LocalDensityMass.Foundations.FlatDescent.AffineCoverMorphismDescent
import LocalDensityMass.Foundations.FlagVarieties.Orbits.OrbitSliceDomain
import LocalDensityMass.Geometry.Kernel.Quotients.QuotientBorelChartKernelPairOverlap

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
local instance overlapCentralQGroup : GrpObj (L.identityRightInvariantObject D m hm) :=
  L.identityRightInvariantGroup D m hm
local instance overlapCentralQAffine : IsAffine (L.identityRightInvariantObject D m hm).left :=
  (L.identityRightInvariantObject_geometry D m hm).1
local instance overlapCentralQFT : LocallyOfFiniteType (L.identityRightInvariantObject D m hm).hom :=
  (L.identityRightInvariantObject_geometry D m hm).2

variable (K : Type u) [Field K] [Algebra κ K]
local instance overlapFieldQGroup : GrpObj
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)) := Functor.grpObjObj
local instance overlapFieldQAffine : IsAffine
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)).left :=
  (GeometricComponentModel.field_geometry (K := K) _).1
local instance overlapFieldQFT : LocallyOfFiniteType
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)).hom :=
  (GeometricComponentModel.field_geometry (K := K) _).2

open RepresentationProjectiveCharts TopologicalSpace

variable [IsAlgClosed K]
local instance overlapGLGroup : GrpObj (Unitriangular.glObject K 1) := NaiveOrthogonal.groupObject 0

local instance overlapOrbitMono : Mono (L.quotientFieldBorelSaturatedOrbitToPunctured D m hm K) := L.quotientFieldBorelSaturatedOrbitToPunctured_mono D m hm K

/-- Zi pulled back along the OLD target localization. -/
abbrev quotientFieldBorelOrbitOverlap (i j : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) := orbitSliceOverlap (L.quotientFieldBorelLineBasis D m hm K) (L.quotientFieldBorelSaturatedOrbitToPunctured D m hm K) i j

def quotientFieldBorelOrbitOverlapInclusion (i j : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) : (L.quotientFieldBorelOrbitOverlap D m hm K i j) ⟶ (L.quotientFieldBorelOrbitSlice D m hm K i) := orbitSliceOverlapInclusion (L.quotientFieldBorelLineBasis D m hm K) (L.quotientFieldBorelSaturatedOrbitToPunctured D m hm K) i j

def quotientFieldBorelOrbitOverlapToChart (i j : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) : (L.quotientFieldBorelOrbitOverlap D m hm K i j) ⟶ AffineEtaleReduction.affine (A := K) (overlapRing (k := K) i j) := orbitSliceOverlapToChart (L.quotientFieldBorelLineBasis D m hm K) (L.quotientFieldBorelSaturatedOrbitToPunctured D m hm K) i j

theorem quotientFieldBorelOrbitOverlapInclusion_open (i j : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) : IsOpenImmersion (L.quotientFieldBorelOrbitOverlapInclusion D m hm K i j).left := orbitSliceOverlapInclusion_open (L.quotientFieldBorelLineBasis D m hm K) (L.quotientFieldBorelSaturatedOrbitToPunctured D m hm K) i j

theorem quotientFieldBorelOrbitOverlapToChart_mono (i j : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) : Mono (L.quotientFieldBorelOrbitOverlapToChart D m hm K i j) := inferInstanceAs (Mono (orbitSliceOverlapToChart (L.quotientFieldBorelLineBasis D m hm K) (L.quotientFieldBorelSaturatedOrbitToPunctured D m hm K) i j))

def quotientFieldBorelOrbitOverlapSource (i j : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) : (L.quotientFieldBorelPairSource D m hm K i j) ⟶ (L.quotientFieldBorelOrbitOverlap D m hm K i j) := orbitSourcePairToSliceOverlap (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) (L.quotientFieldBorelSaturatedOrbitToPunctured D m hm K) (L.quotientFieldBorelSaturatedOrbitMap D m hm K) (L.quotientFieldBorelOrbitSliceSource_triangle D m hm K) i j

def quotientFieldBorelOrbitOverlapOppositeSource (i j : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) : (L.quotientFieldBorelPairSource D m hm K i j) ⟶ (L.quotientFieldBorelOrbitOverlap D m hm K j i) := orbitSourcePairToOppositeSliceOverlap (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) (L.quotientFieldBorelSaturatedOrbitToPunctured D m hm K) (L.quotientFieldBorelSaturatedOrbitMap D m hm K) (L.quotientFieldBorelOrbitSliceSource_triangle D m hm K) i j

theorem quotientFieldBorelOrbitOverlapSource_projections (i j : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :
    (L.quotientFieldBorelOrbitOverlapSource D m hm K i j) ≫ (L.quotientFieldBorelOrbitOverlapInclusion D m hm K i j) = (L.quotientFieldBorelPairLeftRestriction D m hm K i j) ≫ (L.quotientFieldBorelOrbitSourceToSlice D m hm K i) ∧
    (L.quotientFieldBorelOrbitOverlapSource D m hm K i j) ≫ (L.quotientFieldBorelOrbitOverlapToChart D m hm K i j) = L.quotientFieldBorelPairLocalizedChart D m hm K i j := orbitSourcePairToSliceOverlap_projections (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) (L.quotientFieldBorelSaturatedOrbitToPunctured D m hm K) (L.quotientFieldBorelSaturatedOrbitMap D m hm K) (L.quotientFieldBorelOrbitSliceSource_triangle D m hm K) i j

theorem quotientFieldBorelOrbitOverlapOppositeSource_projections (i j : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :
    (L.quotientFieldBorelOrbitOverlapOppositeSource D m hm K i j) ≫ (L.quotientFieldBorelOrbitOverlapInclusion D m hm K j i) = (L.quotientFieldBorelPairRightRestriction D m hm K i j) ≫ (L.quotientFieldBorelOrbitSourceToSlice D m hm K j) ∧
    (L.quotientFieldBorelOrbitOverlapOppositeSource D m hm K i j) ≫ (L.quotientFieldBorelOrbitOverlapToChart D m hm K j i) = L.quotientFieldBorelPairLocalizedOppositeChart D m hm K i j := orbitSourcePairToOppositeSliceOverlap_projections (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) (L.quotientFieldBorelSaturatedOrbitToPunctured D m hm K) (L.quotientFieldBorelSaturatedOrbitMap D m hm K) (L.quotientFieldBorelOrbitSliceSource_triangle D m hm K) i j

def quotientFieldBorelOrbitOverlapSourcePullbackIso (i j : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) : (L.quotientFieldBorelPairSource D m hm K i j) ≅ pullback (L.quotientFieldBorelOrbitSourceToSlice D m hm K i) (L.quotientFieldBorelOrbitOverlapInclusion D m hm K i j) := orbitSourcePairSlicePullbackIso (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) (L.quotientFieldBorelSaturatedOrbitToPunctured D m hm K) (L.quotientFieldBorelSaturatedOrbitMap D m hm K) (L.quotientFieldBorelOrbitSliceSource_triangle D m hm K) i j

theorem quotientFieldBorelOrbitOverlapSourcePullback_projections (i j : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :
    (L.quotientFieldBorelOrbitOverlapSourcePullbackIso D m hm K i j).hom ≫ pullback.fst _ _ = L.quotientFieldBorelPairLeftRestriction D m hm K i j ∧
    (L.quotientFieldBorelOrbitOverlapSourcePullbackIso D m hm K i j).hom ≫ pullback.snd _ _ = L.quotientFieldBorelOrbitOverlapSource D m hm K i j ∧
    (L.quotientFieldBorelOrbitOverlapSourcePullbackIso D m hm K i j).inv ≫ (L.quotientFieldBorelPairLeftRestriction D m hm K i j) = pullback.fst _ _ ∧
    (L.quotientFieldBorelOrbitOverlapSourcePullbackIso D m hm K i j).inv ≫ (L.quotientFieldBorelOrbitOverlapSource D m hm K i j) = pullback.snd _ _ :=
  ⟨(orbitSourcePairSlicePullbackIso_hom_projections (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) (L.quotientFieldBorelSaturatedOrbitToPunctured D m hm K) (L.quotientFieldBorelSaturatedOrbitMap D m hm K) (L.quotientFieldBorelOrbitSliceSource_triangle D m hm K) i j).1,(orbitSourcePairSlicePullbackIso_hom_projections (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) (L.quotientFieldBorelSaturatedOrbitToPunctured D m hm K) (L.quotientFieldBorelSaturatedOrbitMap D m hm K) (L.quotientFieldBorelOrbitSliceSource_triangle D m hm K) i j).2,
    (orbitSourcePairSlicePullbackIso_inv_projections (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) (L.quotientFieldBorelSaturatedOrbitToPunctured D m hm K) (L.quotientFieldBorelSaturatedOrbitMap D m hm K) (L.quotientFieldBorelOrbitSliceSource_triangle D m hm K) i j).1,(orbitSourcePairSlicePullbackIso_inv_projections (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) (L.quotientFieldBorelSaturatedOrbitToPunctured D m hm K) (L.quotientFieldBorelSaturatedOrbitMap D m hm K) (L.quotientFieldBorelOrbitSliceSource_triangle D m hm K) i j).2⟩

theorem quotientFieldBorelOrbitOverlapSource_fppf (i j : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :
    IsAffineHom (L.quotientFieldBorelOrbitOverlapSource D m hm K i j).left ∧ Flat (L.quotientFieldBorelOrbitOverlapSource D m hm K i j).left ∧ Surjective (L.quotientFieldBorelOrbitOverlapSource D m hm K i j).left ∧ LocallyOfFinitePresentation (L.quotientFieldBorelOrbitOverlapSource D m hm K i j).left := by
  have hg := L.quotientFieldBorelOrbitSourceToSlice_fppf D m hm K i
  letI : IsAffineHom (orbitSourceToSlice (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) (L.quotientFieldBorelSaturatedOrbitToPunctured D m hm K) (L.quotientFieldBorelSaturatedOrbitMap D m hm K) (L.quotientFieldBorelOrbitSliceSource_triangle D m hm K) i).left := hg.1
  letI : Flat (orbitSourceToSlice (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) (L.quotientFieldBorelSaturatedOrbitToPunctured D m hm K) (L.quotientFieldBorelSaturatedOrbitMap D m hm K) (L.quotientFieldBorelOrbitSliceSource_triangle D m hm K) i).left := hg.2.1
  letI : Surjective (orbitSourceToSlice (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) (L.quotientFieldBorelSaturatedOrbitToPunctured D m hm K) (L.quotientFieldBorelSaturatedOrbitMap D m hm K) (L.quotientFieldBorelOrbitSliceSource_triangle D m hm K) i).left := hg.2.2.1
  letI : LocallyOfFinitePresentation (orbitSourceToSlice (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) (L.quotientFieldBorelSaturatedOrbitToPunctured D m hm K) (L.quotientFieldBorelSaturatedOrbitMap D m hm K) (L.quotientFieldBorelOrbitSliceSource_triangle D m hm K) i).left := hg.2.2.2
  exact orbitSourcePairToSliceOverlap_fppf (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) (L.quotientFieldBorelSaturatedOrbitToPunctured D m hm K) (L.quotientFieldBorelSaturatedOrbitMap D m hm K) (L.quotientFieldBorelOrbitSliceSource_triangle D m hm K) i j

theorem quotientFieldBorelOrbitOverlapOppositeSource_fppf (i j : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :
    IsAffineHom (L.quotientFieldBorelOrbitOverlapOppositeSource D m hm K i j).left ∧ Flat (L.quotientFieldBorelOrbitOverlapOppositeSource D m hm K i j).left ∧ Surjective (L.quotientFieldBorelOrbitOverlapOppositeSource D m hm K i j).left ∧ LocallyOfFinitePresentation (L.quotientFieldBorelOrbitOverlapOppositeSource D m hm K i j).left := by
  have hg := L.quotientFieldBorelOrbitSourceToSlice_fppf D m hm K j
  letI : IsAffineHom (orbitSourceToSlice (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) (L.quotientFieldBorelSaturatedOrbitToPunctured D m hm K) (L.quotientFieldBorelSaturatedOrbitMap D m hm K) (L.quotientFieldBorelOrbitSliceSource_triangle D m hm K) j).left := hg.1
  letI : Flat (orbitSourceToSlice (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) (L.quotientFieldBorelSaturatedOrbitToPunctured D m hm K) (L.quotientFieldBorelSaturatedOrbitMap D m hm K) (L.quotientFieldBorelOrbitSliceSource_triangle D m hm K) j).left := hg.2.1
  letI : Surjective (orbitSourceToSlice (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) (L.quotientFieldBorelSaturatedOrbitToPunctured D m hm K) (L.quotientFieldBorelSaturatedOrbitMap D m hm K) (L.quotientFieldBorelOrbitSliceSource_triangle D m hm K) j).left := hg.2.2.1
  letI : LocallyOfFinitePresentation (orbitSourceToSlice (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) (L.quotientFieldBorelSaturatedOrbitToPunctured D m hm K) (L.quotientFieldBorelSaturatedOrbitMap D m hm K) (L.quotientFieldBorelOrbitSliceSource_triangle D m hm K) j).left := hg.2.2.2
  exact orbitSourcePairToOppositeSliceOverlap_fppf (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) (L.quotientFieldBorelSaturatedOrbitToPunctured D m hm K) (L.quotientFieldBorelSaturatedOrbitMap D m hm K) (L.quotientFieldBorelOrbitSliceSource_triangle D m hm K) i j

local instance overlapChartMono (i j : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) : Mono (L.quotientFieldBorelOrbitOverlapToChart D m hm K i j) := L.quotientFieldBorelOrbitOverlapToChart_mono D m hm K i j
local instance overlapSourceAffine (i j : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) : IsAffineHom (L.quotientFieldBorelOrbitOverlapSource D m hm K i j).left := (L.quotientFieldBorelOrbitOverlapSource_fppf D m hm K i j).1
local instance overlapSourceFlat (i j : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) : Flat (L.quotientFieldBorelOrbitOverlapSource D m hm K i j).left := (L.quotientFieldBorelOrbitOverlapSource_fppf D m hm K i j).2.1
local instance overlapSourceSurjective (i j : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) : Surjective (L.quotientFieldBorelOrbitOverlapSource D m hm K i j).left := (L.quotientFieldBorelOrbitOverlapSource_fppf D m hm K i j).2.2.1
local instance overlapOppositeAffine (i j : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) : IsAffineHom (L.quotientFieldBorelOrbitOverlapOppositeSource D m hm K i j).left := (L.quotientFieldBorelOrbitOverlapOppositeSource_fppf D m hm K i j).1
local instance overlapOppositeFlat (i j : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) : Flat (L.quotientFieldBorelOrbitOverlapOppositeSource D m hm K i j).left := (L.quotientFieldBorelOrbitOverlapOppositeSource_fppf D m hm K i j).2.1
local instance overlapOppositeSurjective (i j : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) : Surjective (L.quotientFieldBorelOrbitOverlapOppositeSource D m hm K i j).left := (L.quotientFieldBorelOrbitOverlapOppositeSource_fppf D m hm K i j).2.2.1

def quotientFieldBorelOrbitOverlapKernelComparison (i j : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) : pullback (L.quotientFieldBorelOrbitOverlapSource D m hm K i j) (L.quotientFieldBorelOrbitOverlapSource D m hm K i j) ≅ pullback (orbitPairLocalizedChart (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j) (orbitPairLocalizedChart (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j) :=
  OrbitChartKernelPair.monoTargetIso (L.quotientFieldBorelOrbitOverlapSource D m hm K i j) (orbitPairLocalizedChart (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j) (L.quotientFieldBorelOrbitOverlapToChart D m hm K i j) (L.quotientFieldBorelOrbitOverlapSource_projections D m hm K i j).2

theorem quotientFieldBorelOrbitOverlapKernelComparison_projections (i j : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :
    (L.quotientFieldBorelOrbitOverlapKernelComparison D m hm K i j).hom ≫ pullback.fst _ _ = pullback.fst _ _ ∧
    (L.quotientFieldBorelOrbitOverlapKernelComparison D m hm K i j).hom ≫ pullback.snd _ _ = pullback.snd _ _ ∧
    (L.quotientFieldBorelOrbitOverlapKernelComparison D m hm K i j).inv ≫ pullback.fst _ _ = pullback.fst _ _ ∧
    (L.quotientFieldBorelOrbitOverlapKernelComparison D m hm K i j).inv ≫ pullback.snd _ _ = pullback.snd _ _ :=
  ⟨pullback.lift_fst _ _ _,pullback.lift_snd _ _ _,pullback.lift_fst _ _ _,pullback.lift_snd _ _ _⟩

def quotientFieldBorelOrbitOverlapKernelPairIso (i j : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) : (L.quotientFieldBorelPairSource D m hm K i j) ⊗ (L.quotientFieldBorel D m hm K).object ≅ pullback (L.quotientFieldBorelOrbitOverlapSource D m hm K i j) (L.quotientFieldBorelOrbitOverlapSource D m hm K i j) :=
  (L.quotientFieldBorelPairLocalizedKernelIso D m hm K i j) ≪≫
    (L.quotientFieldBorelOrbitOverlapKernelComparison D m hm K i j).symm

theorem quotientFieldBorelOrbitOverlapKernelPairIso_projections (i j : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :
    (L.quotientFieldBorelOrbitOverlapKernelPairIso D m hm K i j).hom ≫ pullback.fst _ _ = fst _ _ ∧
    (L.quotientFieldBorelOrbitOverlapKernelPairIso D m hm K i j).hom ≫ pullback.snd _ _ = (L.quotientFieldBorelPairRightAction D m hm K i j) := by
  change ((L.quotientFieldBorelPairLocalizedKernelIso D m hm K i j).hom ≫ (L.quotientFieldBorelOrbitOverlapKernelComparison D m hm K i j).inv) ≫ pullback.fst (L.quotientFieldBorelOrbitOverlapSource D m hm K i j) (L.quotientFieldBorelOrbitOverlapSource D m hm K i j) = fst _ _ ∧
    ((L.quotientFieldBorelPairLocalizedKernelIso D m hm K i j).hom ≫ (L.quotientFieldBorelOrbitOverlapKernelComparison D m hm K i j).inv) ≫ pullback.snd (L.quotientFieldBorelOrbitOverlapSource D m hm K i j) (L.quotientFieldBorelOrbitOverlapSource D m hm K i j) = (L.quotientFieldBorelPairRightAction D m hm K i j)
  constructor
  · rw [Category.assoc,(L.quotientFieldBorelOrbitOverlapKernelComparison_projections D m hm K i j).2.2.1]
    exact (L.quotientFieldBorelPairLocalizedKernelIso_projections D m hm K i j).1
  · rw [Category.assoc,(L.quotientFieldBorelOrbitOverlapKernelComparison_projections D m hm K i j).2.2.2]
    exact (L.quotientFieldBorelPairLocalizedKernelIso_projections D m hm K i j).2

theorem quotientFieldBorelOrbitOverlapSource_right_invariant (i j : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :
    (L.quotientFieldBorelPairRightAction D m hm K i j) ≫ (L.quotientFieldBorelOrbitOverlapSource D m hm K i j) = fst _ _ ≫ (L.quotientFieldBorelOrbitOverlapSource D m hm K i j) := by
  have h := congrArg (fun u => (L.quotientFieldBorelOrbitOverlapKernelPairIso D m hm K i j).hom ≫ u)
    (pullback.condition (f := (L.quotientFieldBorelOrbitOverlapSource D m hm K i j)) (g := (L.quotientFieldBorelOrbitOverlapSource D m hm K i j)))
  simpa only [← Category.assoc,
    (L.quotientFieldBorelOrbitOverlapKernelPairIso_projections D m hm K i j).1,
    (L.quotientFieldBorelOrbitOverlapKernelPairIso_projections D m hm K i j).2] using h.symm

theorem quotientFieldBorelOrbitOverlapOppositeSource_right_invariant (i j : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :
    (L.quotientFieldBorelPairRightAction D m hm K i j) ≫ (L.quotientFieldBorelOrbitOverlapOppositeSource D m hm K i j) = fst _ _ ≫ (L.quotientFieldBorelOrbitOverlapOppositeSource D m hm K i j) := by
  apply (cancel_mono (L.quotientFieldBorelOrbitOverlapToChart D m hm K j i)).mp
  rw [Category.assoc,Category.assoc,(L.quotientFieldBorelOrbitOverlapOppositeSource_projections D m hm K i j).2]
  have h := congrArg (fun u => u ≫ (L.quotientFieldBorelOrbitOverlapToChart D m hm K i j)) (L.quotientFieldBorelOrbitOverlapSource_right_invariant D m hm K i j)
  simp only [Category.assoc,(L.quotientFieldBorelOrbitOverlapSource_projections D m hm K i j).2] at h
  dsimp only [quotientFieldBorelPairLocalizedChart] at h
  change (L.quotientFieldBorelPairRightAction D m hm K i j) ≫ ((orbitPairLocalizedChart (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j) ≫ (overlapSchemeIso (k := K) i j).hom) =
    fst _ _ ≫ ((orbitPairLocalizedChart (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j) ≫ (overlapSchemeIso (k := K) i j).hom)
  rw [← Category.assoc,h,Category.assoc]

variable (i j : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) {Z' : Over (NaiveOrthogonal.Base (A := K))}
    (f : (L.quotientFieldBorelPairSource D m hm K i j) ⟶ Z') (hf : (L.quotientFieldBorelPairRightAction D m hm K i j) ≫ f = fst (L.quotientFieldBorelPairSource D m hm K i j) (L.quotientFieldBorel D m hm K).object ≫ f)

include hf in
theorem quotientFieldBorelOrbitOverlapInvariant_fibres (X : Over (NaiveOrthogonal.Base (A := K)))
    (x y : X ⟶ (L.quotientFieldBorelPairSource D m hm K i j)) (he : x ≫ (L.quotientFieldBorelOrbitOverlapSource D m hm K i j) = y ≫ (L.quotientFieldBorelOrbitOverlapSource D m hm K i j)) : x ≫ f = y ≫ f := by
  have hpair : pullback.fst (L.quotientFieldBorelOrbitOverlapSource D m hm K i j) (L.quotientFieldBorelOrbitOverlapSource D m hm K i j) ≫ f = pullback.snd (L.quotientFieldBorelOrbitOverlapSource D m hm K i j) (L.quotientFieldBorelOrbitOverlapSource D m hm K i j) ≫ f := by
    apply (cancel_epi (L.quotientFieldBorelOrbitOverlapKernelPairIso D m hm K i j).hom).mp
    simpa only [← Category.assoc,
      (L.quotientFieldBorelOrbitOverlapKernelPairIso_projections D m hm K i j).1,
      (L.quotientFieldBorelOrbitOverlapKernelPairIso_projections D m hm K i j).2] using hf.symm
  have h := congrArg (fun u => pullback.lift x y he ≫ u) hpair
  simpa only [← Category.assoc,pullback.lift_fst,pullback.lift_snd] using h

include hf in
theorem quotientFieldBorelOrbitOverlapQuotient_exists_unique : ∃! b : (L.quotientFieldBorelOrbitOverlap D m hm K i j) ⟶ Z', (L.quotientFieldBorelOrbitOverlapSource D m hm K i j) ≫ b = f :=
  AffineCoverMorphismDescent.exists_unique_factor (L.quotientFieldBorelOrbitOverlapSource D m hm K i j) f
    (L.quotientFieldBorelOrbitOverlapInvariant_fibres D m hm K i j f hf)

include hf in
theorem quotientFieldBorelOrbitOverlapOppositeInvariant_fibres (X : Over (NaiveOrthogonal.Base (A := K)))
    (x y : X ⟶ (L.quotientFieldBorelPairSource D m hm K i j)) (he : x ≫ (L.quotientFieldBorelOrbitOverlapOppositeSource D m hm K i j) = y ≫ (L.quotientFieldBorelOrbitOverlapOppositeSource D m hm K i j)) : x ≫ f = y ≫ f := by
  have h := congrArg (fun u => u ≫ (L.quotientFieldBorelOrbitOverlapToChart D m hm K j i)) he
  simp only [Category.assoc,(L.quotientFieldBorelOrbitOverlapOppositeSource_projections D m hm K i j).2] at h
  have heLoc : x ≫ (orbitPairLocalizedChart (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j) = y ≫ (orbitPairLocalizedChart (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j) := by
    apply (cancel_mono (overlapSchemeIso (k := K) i j).hom).mp
    simpa only [Category.assoc,quotientFieldBorelPairLocalizedOppositeChart,
      orbitPairLocalizedOppositeChart,quotientFieldBorelPairLocalizedChart] using h
  apply L.quotientFieldBorelOrbitOverlapInvariant_fibres D m hm K i j f hf X x y
  apply (cancel_mono (L.quotientFieldBorelOrbitOverlapToChart D m hm K i j)).mp
  simpa only [Category.assoc,(L.quotientFieldBorelOrbitOverlapSource_projections D m hm K i j).2,
    quotientFieldBorelPairLocalizedChart] using heLoc

include hf in
theorem quotientFieldBorelOrbitOverlapOppositeQuotient_exists_unique : ∃! b : (L.quotientFieldBorelOrbitOverlap D m hm K j i) ⟶ Z', (L.quotientFieldBorelOrbitOverlapOppositeSource D m hm K i j) ≫ b = f :=
  AffineCoverMorphismDescent.exists_unique_factor (L.quotientFieldBorelOrbitOverlapOppositeSource D m hm K i j) f
    (L.quotientFieldBorelOrbitOverlapOppositeInvariant_fibres D m hm K i j f hf)

/-- The old inverse Borel parameter is retained on the whole overlap pair. -/
theorem quotientFieldBorelOrbitOverlapKernelPairIso_difference :
    (L.quotientFieldBorelOrbitOverlapKernelPairIso D m hm K i j).inv ≫ (snd _ _ ≫ (L.quotientFieldBorel D m hm K).inclusion) =
      (pullback.fst (L.quotientFieldBorelOrbitOverlapSource D m hm K i j) (L.quotientFieldBorelOrbitOverlapSource D m hm K i j) ≫ orbitPairInclusion (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j)⁻¹ * (pullback.snd (L.quotientFieldBorelOrbitOverlapSource D m hm K i j) (L.quotientFieldBorelOrbitOverlapSource D m hm K i j) ≫ orbitPairInclusion (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j) := by
  rw [quotientFieldBorelOrbitOverlapKernelPairIso,Iso.trans_inv,Iso.symm_inv,Category.assoc,
    quotientFieldBorelPairLocalizedKernelIso,
    L.quotientFieldBorelPairLocalizedKernelIso_difference,MonObj.comp_mul,GrpObj.comp_inv]
  simp only [← Category.assoc,
    (L.quotientFieldBorelOrbitOverlapKernelComparison_projections D m hm K i j).1,
    (L.quotientFieldBorelOrbitOverlapKernelComparison_projections D m hm K i j).2.1]

/-- Whole factor with receiving target left arbitrary during proof binding. -/
def quotientFieldBorelOrbitOverlapQuotientFactor : (L.quotientFieldBorelOrbitOverlap D m hm K i j) ⟶ Z' :=
  WholeFactorChoice.hom (L.quotientFieldBorelOrbitOverlapSource D m hm K i j) f (L.quotientFieldBorelOrbitOverlapQuotient_exists_unique D m hm K i j f hf)

include hf in
theorem quotientFieldBorelOrbitOverlapQuotientFactor_triangle :
    (L.quotientFieldBorelOrbitOverlapSource D m hm K i j) ≫ (L.quotientFieldBorelOrbitOverlapQuotientFactor D m hm K i j f hf) = f :=
  WholeFactorChoice.triangle (L.quotientFieldBorelOrbitOverlapSource D m hm K i j) f (L.quotientFieldBorelOrbitOverlapQuotient_exists_unique D m hm K i j f hf)

def quotientFieldBorelOrbitOverlapOppositeQuotientFactor : (L.quotientFieldBorelOrbitOverlap D m hm K j i) ⟶ Z' :=
  WholeFactorChoice.hom (L.quotientFieldBorelOrbitOverlapOppositeSource D m hm K i j) f (L.quotientFieldBorelOrbitOverlapOppositeQuotient_exists_unique D m hm K i j f hf)

include hf in
theorem quotientFieldBorelOrbitOverlapOppositeQuotientFactor_triangle :
    (L.quotientFieldBorelOrbitOverlapOppositeSource D m hm K i j) ≫ (L.quotientFieldBorelOrbitOverlapOppositeQuotientFactor D m hm K i j f hf) = f :=
  WholeFactorChoice.triangle (L.quotientFieldBorelOrbitOverlapOppositeSource D m hm K i j) f (L.quotientFieldBorelOrbitOverlapOppositeQuotient_exists_unique D m hm K i j f hf)

end LocalDensityMass.BasedLattice
