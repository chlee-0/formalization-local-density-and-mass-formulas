import LocalDensityMass.Foundations.FlagVarieties.Orbits.OrbitSlice
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.ProjectiveOrbitSliceDomain
import LocalDensityMass.Geometry.Kernel.Quotients.QuotientBorelChartKernelPair
import LocalDensityMass.Foundations.FlagVarieties.Orbits.ConeChartRecovery
import LocalDensityMass.Foundations.FlagVarieties.Orbits.SaturatedPair

/-! Same chart is the whole corrected fppf pullback. -/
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
local instance sliceSourceCentralQGroup : GrpObj (L.identityRightInvariantObject D m hm) :=
  L.identityRightInvariantGroup D m hm
local instance sliceSourceCentralQAffine : IsAffine (L.identityRightInvariantObject D m hm).left :=
  (L.identityRightInvariantObject_geometry D m hm).1
local instance sliceSourceCentralQFT : LocallyOfFiniteType (L.identityRightInvariantObject D m hm).hom :=
  (L.identityRightInvariantObject_geometry D m hm).2

variable (K : Type u) [Field K] [Algebra κ K]
local instance sliceSourceFieldQGroup : GrpObj
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)) := Functor.grpObjObj
local instance sliceSourceFieldQAffine : IsAffine
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)).left :=
  (GeometricComponentModel.field_geometry (K := K) _).1
local instance sliceSourceFieldQFT : LocallyOfFiniteType
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)).hom :=
  (GeometricComponentModel.field_geometry (K := K) _).2

open RepresentationProjectiveCharts TopologicalSpace

variable [IsAlgClosed K]
local instance sliceSourceGLGroup : GrpObj (Unitriangular.glObject K 1) := NaiveOrthogonal.groupObject 0


local instance sliceSourceToPuncturedMono : Mono (L.quotientFieldBorelSaturatedOrbitToPunctured D m hm K) := L.quotientFieldBorelSaturatedOrbitToPunctured_mono D m hm K

theorem quotientFieldBorelOrbitSliceSource_triangle : (L.quotientFieldBorelSaturatedOrbitMap D m hm K) ≫ (L.quotientFieldBorelSaturatedOrbitToPunctured D m hm K) ≫ L.quotientFieldBorelPuncturedConeInclusion D m hm K = L.quotientFieldBorelSaturatedConeOrbit D m hm K := by
  rw [L.quotientFieldBorelSaturatedOrbitToPunctured_inclusion]
  exact L.quotientFieldBorelSaturatedOrbitMap_triangle D m hm K

def quotientFieldBorelOrbitSourceCorrection (i : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :
    (L.quotientFieldBorelCoordinateSource D m hm K i) ⟶ Unitriangular.glObject K 1 ⊗ ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) :=
  orbitSourceCorrection (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i

theorem quotientFieldBorelOrbitSourceCorrection_projections (i : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :
    (L.quotientFieldBorelOrbitSourceCorrection D m hm K i) ≫ fst _ _ = ((L.quotientFieldBorelCoordinateRestriction D m hm K i) ≫ coneNormalize (L.quotientFieldBorelLineBasis D m hm K) i ≫ fst _ _)⁻¹ ∧ (L.quotientFieldBorelOrbitSourceCorrection D m hm K i) ≫ snd _ _ = orbitCoordinateInclusion (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i :=
  orbitSourceCorrection_projections (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i

theorem quotientFieldBorelOrbitSourceCorrection_unit (i : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :
    scalarUnitEquiv _ ((L.quotientFieldBorelOrbitSourceCorrection D m hm K i) ≫ fst _ _) = (coneCoordinateUnit (L.quotientFieldBorelLineBasis D m hm K) i (L.quotientFieldBorelCoordinateRestriction D m hm K i))⁻¹ :=
  orbitSourceCorrection_unit (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i

def quotientFieldBorelOrbitSourceToSlice (i : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :
    (L.quotientFieldBorelCoordinateSource D m hm K i) ⟶ (L.quotientFieldBorelOrbitSlice D m hm K i) :=
  orbitSourceToSlice (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) (L.quotientFieldBorelSaturatedOrbitToPunctured D m hm K) (L.quotientFieldBorelSaturatedOrbitMap D m hm K) (L.quotientFieldBorelOrbitSliceSource_triangle D m hm K) i

theorem quotientFieldBorelOrbitSourceToSlice_triangle (i : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :
    (L.quotientFieldBorelOrbitSourceToSlice D m hm K i) ≫ (L.quotientFieldBorelOrbitSliceToOrbit D m hm K i) = (L.quotientFieldBorelOrbitSourceCorrection D m hm K i) ≫ (L.quotientFieldBorelSaturatedOrbitMap D m hm K) :=
  orbitSourceToSlice_triangle (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) (L.quotientFieldBorelSaturatedOrbitToPunctured D m hm K) (L.quotientFieldBorelSaturatedOrbitMap D m hm K) (L.quotientFieldBorelOrbitSliceSource_triangle D m hm K) i

theorem quotientFieldBorelOrbitSourceToSlice_chart (i : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :
    (L.quotientFieldBorelOrbitSourceToSlice D m hm K i) ≫ (L.quotientFieldBorelOrbitSliceToChart D m hm K i) = (L.quotientFieldBorelCoordinateRestriction D m hm K i) ≫ coordinateProjection (L.quotientFieldBorelLineBasis D m hm K) i :=
  orbitSourceToSlice_chart (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) (L.quotientFieldBorelSaturatedOrbitToPunctured D m hm K) (L.quotientFieldBorelSaturatedOrbitMap D m hm K) (L.quotientFieldBorelOrbitSliceSource_triangle D m hm K) i

theorem quotientFieldBorelOrbitSourceToSlice_eq_old (i : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :
    ((L.quotientFieldBorelOrbitSourceToSlice D m hm K i) ≫ (L.quotientFieldBorelOrbitSliceToChart D m hm K i)).left = L.quotientFieldBorelOpenChartMorphism D m hm K i :=
  by
  rw [L.quotientFieldBorelOrbitSourceToSlice_chart]
  exact L.quotientFieldBorelNormalization_eq_old D m hm K i

theorem quotientFieldBorelOrbitSourceToSlice_localization (i : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :
    (L.quotientFieldBorelSourceIso D m hm K i).inv ≫ ((L.quotientFieldBorelOrbitSourceToSlice D m hm K i) ≫ (L.quotientFieldBorelOrbitSliceToChart D m hm K i)) = L.quotientFieldBorelChartMorphism D m hm K i :=
  by
  rw [L.quotientFieldBorelOrbitSourceToSlice_chart]
  exact L.quotientFieldBorelNormalization_recover D m hm K i

def quotientFieldBorelOrbitSourcePullbackIso (i : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :
    (L.quotientFieldBorelCoordinateSource D m hm K i) ≅ pullback (L.quotientFieldBorelSaturatedOrbitMap D m hm K) (L.quotientFieldBorelOrbitSliceToOrbit D m hm K i) :=
  orbitSliceSourcePullbackIso (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) (L.quotientFieldBorelSaturatedOrbitToPunctured D m hm K) (L.quotientFieldBorelSaturatedOrbitMap D m hm K) (L.quotientFieldBorelOrbitSliceSource_triangle D m hm K) i

theorem quotientFieldBorelOrbitSourcePullback_inverses (i : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :
    (L.quotientFieldBorelOrbitSourcePullbackIso D m hm K i).hom ≫ (L.quotientFieldBorelOrbitSourcePullbackIso D m hm K i).inv = 𝟙 _ ∧ (L.quotientFieldBorelOrbitSourcePullbackIso D m hm K i).inv ≫ (L.quotientFieldBorelOrbitSourcePullbackIso D m hm K i).hom = 𝟙 _ :=
  ⟨Iso.hom_inv_id _,Iso.inv_hom_id _⟩

theorem quotientFieldBorelOrbitSourcePullback_hom_projections (i : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :
    (L.quotientFieldBorelOrbitSourcePullbackIso D m hm K i).hom ≫ pullback.fst (L.quotientFieldBorelSaturatedOrbitMap D m hm K) (L.quotientFieldBorelOrbitSliceToOrbit D m hm K i) = (L.quotientFieldBorelOrbitSourceCorrection D m hm K i) ∧ (L.quotientFieldBorelOrbitSourcePullbackIso D m hm K i).hom ≫ pullback.snd (L.quotientFieldBorelSaturatedOrbitMap D m hm K) (L.quotientFieldBorelOrbitSliceToOrbit D m hm K i) = (L.quotientFieldBorelOrbitSourceToSlice D m hm K i) :=
  orbitSliceSourcePullbackIso_hom_projections (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) (L.quotientFieldBorelSaturatedOrbitToPunctured D m hm K) (L.quotientFieldBorelSaturatedOrbitMap D m hm K) (L.quotientFieldBorelOrbitSliceSource_triangle D m hm K) i

theorem quotientFieldBorelOrbitSourcePullback_inv_projections (i : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :
    (L.quotientFieldBorelOrbitSourcePullbackIso D m hm K i).inv ≫ (L.quotientFieldBorelOrbitSourceCorrection D m hm K i) = pullback.fst (L.quotientFieldBorelSaturatedOrbitMap D m hm K) (L.quotientFieldBorelOrbitSliceToOrbit D m hm K i) ∧ (L.quotientFieldBorelOrbitSourcePullbackIso D m hm K i).inv ≫ (L.quotientFieldBorelOrbitSourceToSlice D m hm K i) = pullback.snd (L.quotientFieldBorelSaturatedOrbitMap D m hm K) (L.quotientFieldBorelOrbitSliceToOrbit D m hm K i) :=
  orbitSliceSourcePullbackIso_inv_projections (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) (L.quotientFieldBorelSaturatedOrbitToPunctured D m hm K) (L.quotientFieldBorelSaturatedOrbitMap D m hm K) (L.quotientFieldBorelOrbitSliceSource_triangle D m hm K) i

theorem quotientFieldBorelOrbitSource_scheme_square (i : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :
    IsPullback (L.quotientFieldBorelOrbitSourceCorrection D m hm K i).left (L.quotientFieldBorelOrbitSourceToSlice D m hm K i).left (L.quotientFieldBorelSaturatedOrbitMap D m hm K).left (L.quotientFieldBorelOrbitSliceToOrbit D m hm K i).left :=
  orbitSliceSource_scheme_square (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) (L.quotientFieldBorelSaturatedOrbitToPunctured D m hm K) (L.quotientFieldBorelSaturatedOrbitMap D m hm K) (L.quotientFieldBorelOrbitSliceSource_triangle D m hm K) i

theorem quotientFieldBorelOrbitSourceToSlice_fppf (i : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :
    IsAffineHom (L.quotientFieldBorelOrbitSourceToSlice D m hm K i).left ∧ Flat (L.quotientFieldBorelOrbitSourceToSlice D m hm K i).left ∧ Surjective (L.quotientFieldBorelOrbitSourceToSlice D m hm K i).left ∧ LocallyOfFinitePresentation (L.quotientFieldBorelOrbitSourceToSlice D m hm K i).left :=
  by
  letI := L.quotientFieldBorelSaturatedOrbitMap_affine D m hm K
  letI := L.quotientFieldBorelSaturatedOrbitMap_flat D m hm K
  letI := L.quotientFieldBorelSaturatedOrbitMap_surjective D m hm K
  letI := L.quotientFieldBorelSaturatedOrbitMap_finitePresentation D m hm K
  exact orbitSourceToSlice_fppf (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) (L.quotientFieldBorelSaturatedOrbitToPunctured D m hm K) (L.quotientFieldBorelSaturatedOrbitMap D m hm K) (L.quotientFieldBorelOrbitSliceSource_triangle D m hm K) i

abbrev quotientFieldBorelOrbitSliceCover (i : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) {T : Scheme.{u}} (t : T ⟶ (L.quotientFieldBorelOrbitSlice D m hm K i).left) := pullback (L.quotientFieldBorelOrbitSourceToSlice D m hm K i).left t

def quotientFieldBorelOrbitSliceCoverMap (i : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) {T : Scheme.{u}} (t : T ⟶ (L.quotientFieldBorelOrbitSlice D m hm K i).left) : L.quotientFieldBorelOrbitSliceCover D m hm K i t ⟶ T := pullback.snd _ _

def quotientFieldBorelOrbitSliceCoverLift (i : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) {T : Scheme.{u}} (t : T ⟶ (L.quotientFieldBorelOrbitSlice D m hm K i).left) : L.quotientFieldBorelOrbitSliceCover D m hm K i t ⟶ (L.quotientFieldBorelCoordinateSource D m hm K i).left := pullback.fst _ _

theorem quotientFieldBorelOrbitSliceCover_triangle (i : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) {T : Scheme.{u}} (t : T ⟶ (L.quotientFieldBorelOrbitSlice D m hm K i).left) : L.quotientFieldBorelOrbitSliceCoverLift D m hm K i t ≫ (L.quotientFieldBorelOrbitSourceToSlice D m hm K i).left = L.quotientFieldBorelOrbitSliceCoverMap D m hm K i t ≫ t := pullback.condition

theorem quotientFieldBorelOrbitSliceCover_fppf (i : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) {T : Scheme.{u}} (t : T ⟶ (L.quotientFieldBorelOrbitSlice D m hm K i).left) : Flat (L.quotientFieldBorelOrbitSliceCoverMap D m hm K i t) ∧ Surjective (L.quotientFieldBorelOrbitSliceCoverMap D m hm K i t) ∧ LocallyOfFinitePresentation (L.quotientFieldBorelOrbitSliceCoverMap D m hm K i t) := by
  have h := L.quotientFieldBorelOrbitSourceToSlice_fppf D m hm K i
  letI := h.2.1
  letI := h.2.2.1
  letI := h.2.2.2
  change Flat (pullback.snd (L.quotientFieldBorelOrbitSourceToSlice D m hm K i).left t) ∧ Surjective (pullback.snd (L.quotientFieldBorelOrbitSourceToSlice D m hm K i).left t) ∧ LocallyOfFinitePresentation (pullback.snd (L.quotientFieldBorelOrbitSourceToSlice D m hm K i).left t)
  exact ⟨inferInstance,inferInstance,inferInstance⟩

def quotientFieldBorelOrbitSliceKernelPairComparison (i : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :
    pullback (L.quotientFieldBorelOrbitSourceToSlice D m hm K i) (L.quotientFieldBorelOrbitSourceToSlice D m hm K i) ≅ pullback (L.quotientFieldBorelChart D m hm K i) (L.quotientFieldBorelChart D m hm K i) :=
  orbitSliceKernelPairComparison (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) (L.quotientFieldBorelSaturatedOrbitToPunctured D m hm K) (L.quotientFieldBorelSaturatedOrbitMap D m hm K) (L.quotientFieldBorelOrbitSliceSource_triangle D m hm K) i

theorem quotientFieldBorelOrbitSliceKernelPairComparison_hom_projections (i : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :
    (L.quotientFieldBorelOrbitSliceKernelPairComparison D m hm K i).hom ≫ pullback.fst (L.quotientFieldBorelChart D m hm K i) (L.quotientFieldBorelChart D m hm K i) = pullback.fst (L.quotientFieldBorelOrbitSourceToSlice D m hm K i) (L.quotientFieldBorelOrbitSourceToSlice D m hm K i) ∧ (L.quotientFieldBorelOrbitSliceKernelPairComparison D m hm K i).hom ≫ pullback.snd (L.quotientFieldBorelChart D m hm K i) (L.quotientFieldBorelChart D m hm K i) = pullback.snd (L.quotientFieldBorelOrbitSourceToSlice D m hm K i) (L.quotientFieldBorelOrbitSourceToSlice D m hm K i) :=
  orbitSliceKernelPairComparison_hom_projections (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) (L.quotientFieldBorelSaturatedOrbitToPunctured D m hm K) (L.quotientFieldBorelSaturatedOrbitMap D m hm K) (L.quotientFieldBorelOrbitSliceSource_triangle D m hm K) i

theorem quotientFieldBorelOrbitSliceKernelPairComparison_inv_projections (i : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :
    (L.quotientFieldBorelOrbitSliceKernelPairComparison D m hm K i).inv ≫ pullback.fst (L.quotientFieldBorelOrbitSourceToSlice D m hm K i) (L.quotientFieldBorelOrbitSourceToSlice D m hm K i) = pullback.fst (L.quotientFieldBorelChart D m hm K i) (L.quotientFieldBorelChart D m hm K i) ∧ (L.quotientFieldBorelOrbitSliceKernelPairComparison D m hm K i).inv ≫ pullback.snd (L.quotientFieldBorelOrbitSourceToSlice D m hm K i) (L.quotientFieldBorelOrbitSourceToSlice D m hm K i) = pullback.snd (L.quotientFieldBorelChart D m hm K i) (L.quotientFieldBorelChart D m hm K i) :=
  orbitSliceKernelPairComparison_inv_projections (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) (L.quotientFieldBorelSaturatedOrbitToPunctured D m hm K) (L.quotientFieldBorelSaturatedOrbitMap D m hm K) (L.quotientFieldBorelOrbitSliceSource_triangle D m hm K) i

def quotientFieldBorelOrbitSliceKernelPairIso (i : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :
    (L.quotientFieldBorelCoordinateSource D m hm K i) ⊗ (L.quotientFieldBorel D m hm K).object ≅ pullback (L.quotientFieldBorelOrbitSourceToSlice D m hm K i) (L.quotientFieldBorelOrbitSourceToSlice D m hm K i) :=
  (L.quotientFieldBorelChartKernelPairIso D m hm K i) ≪≫ (L.quotientFieldBorelOrbitSliceKernelPairComparison D m hm K i).symm

theorem quotientFieldBorelOrbitSliceKernelPairIso_inverses (i : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :
    (L.quotientFieldBorelOrbitSliceKernelPairIso D m hm K i).hom ≫ (L.quotientFieldBorelOrbitSliceKernelPairIso D m hm K i).inv = 𝟙 _ ∧ (L.quotientFieldBorelOrbitSliceKernelPairIso D m hm K i).inv ≫ (L.quotientFieldBorelOrbitSliceKernelPairIso D m hm K i).hom = 𝟙 _ :=
  ⟨Iso.hom_inv_id _,Iso.inv_hom_id _⟩

theorem quotientFieldBorelOrbitSliceKernelPairIso_projections (i : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :
    (L.quotientFieldBorelOrbitSliceKernelPairIso D m hm K i).hom ≫ pullback.fst (L.quotientFieldBorelOrbitSourceToSlice D m hm K i) (L.quotientFieldBorelOrbitSourceToSlice D m hm K i) = fst _ _ ∧ (L.quotientFieldBorelOrbitSliceKernelPairIso D m hm K i).hom ≫ pullback.snd (L.quotientFieldBorelOrbitSourceToSlice D m hm K i) (L.quotientFieldBorelOrbitSourceToSlice D m hm K i) = L.quotientFieldBorelSourceRightAction D m hm K i :=
  by
  change ((L.quotientFieldBorelChartKernelPairIso D m hm K i).hom ≫ (L.quotientFieldBorelOrbitSliceKernelPairComparison D m hm K i).inv) ≫ pullback.fst (L.quotientFieldBorelOrbitSourceToSlice D m hm K i) (L.quotientFieldBorelOrbitSourceToSlice D m hm K i) = _ ∧
    ((L.quotientFieldBorelChartKernelPairIso D m hm K i).hom ≫ (L.quotientFieldBorelOrbitSliceKernelPairComparison D m hm K i).inv) ≫ pullback.snd (L.quotientFieldBorelOrbitSourceToSlice D m hm K i) (L.quotientFieldBorelOrbitSourceToSlice D m hm K i) = _
  constructor
  · rw [Category.assoc,(L.quotientFieldBorelOrbitSliceKernelPairComparison_inv_projections D m hm K i).1]
    exact L.quotientFieldBorelChartKernelPairIso_fst D m hm K i
  · rw [Category.assoc,(L.quotientFieldBorelOrbitSliceKernelPairComparison_inv_projections D m hm K i).2]
    exact L.quotientFieldBorelChartKernelPairIso_snd D m hm K i

theorem quotientFieldBorelOrbitSliceKernelPairIso_difference (i : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :
    (L.quotientFieldBorelOrbitSliceKernelPairIso D m hm K i).inv ≫ (snd _ _ ≫ (L.quotientFieldBorel D m hm K).inclusion) = (pullback.fst (L.quotientFieldBorelOrbitSourceToSlice D m hm K i) (L.quotientFieldBorelOrbitSourceToSlice D m hm K i) ≫ orbitCoordinateInclusion (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i)⁻¹ * (pullback.snd (L.quotientFieldBorelOrbitSourceToSlice D m hm K i) (L.quotientFieldBorelOrbitSourceToSlice D m hm K i) ≫ orbitCoordinateInclusion (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i) :=
  by
  change ((L.quotientFieldBorelOrbitSliceKernelPairComparison D m hm K i).hom ≫ (L.quotientFieldBorelChartKernelPairIso D m hm K i).inv) ≫ _ = _
  rw [Category.assoc,L.quotientFieldBorelChartKernelPairIso_difference,
    MonObj.comp_mul,GrpObj.comp_inv]
  simp only [← Category.assoc,
    (L.quotientFieldBorelOrbitSliceKernelPairComparison_hom_projections D m hm K i).1,
    (L.quotientFieldBorelOrbitSliceKernelPairComparison_hom_projections D m hm K i).2]

theorem quotientFieldBorelOrbitSliceRight_invariant (i : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :
    (L.quotientFieldBorelSourceRightAction D m hm K i) ≫ (L.quotientFieldBorelOrbitSourceToSlice D m hm K i) = fst _ _ ≫ (L.quotientFieldBorelOrbitSourceToSlice D m hm K i) := by
  have h := congrArg (fun t => (L.quotientFieldBorelOrbitSliceKernelPairIso D m hm K i).hom ≫ t) (pullback.condition (f := (L.quotientFieldBorelOrbitSourceToSlice D m hm K i)) (g := (L.quotientFieldBorelOrbitSourceToSlice D m hm K i)))
  simpa only [← Category.assoc,
    (L.quotientFieldBorelOrbitSliceKernelPairIso_projections D m hm K i).1,
    (L.quotientFieldBorelOrbitSliceKernelPairIso_projections D m hm K i).2] using h.symm

/-- The OLD Borel difference is the same inverse-character saturated difference. -/
theorem quotientFieldBorelOrbitSliceKernelPairIso_graph_difference (i : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :
    (L.quotientFieldBorelOrbitSliceKernelPairIso D m hm K i).inv ≫ (snd _ _ ≫ (L.quotientFieldBorelSaturatedStabilizerGraph D m hm K)) =
      (pullback.fst (L.quotientFieldBorelOrbitSourceToSlice D m hm K i) (L.quotientFieldBorelOrbitSourceToSlice D m hm K i) ≫ (L.quotientFieldBorelOrbitSourceCorrection D m hm K i))⁻¹ * (pullback.snd (L.quotientFieldBorelOrbitSourceToSlice D m hm K i) (L.quotientFieldBorelOrbitSourceToSlice D m hm K i) ≫ (L.quotientFieldBorelOrbitSourceCorrection D m hm K i)) := by
  let P := pullback (L.quotientFieldBorelOrbitSourceToSlice D m hm K i) (L.quotientFieldBorelOrbitSourceToSlice D m hm K i)
  let x : P ⟶ _ := pullback.fst (L.quotientFieldBorelOrbitSourceToSlice D m hm K i) (L.quotientFieldBorelOrbitSourceToSlice D m hm K i)
  let y : P ⟶ _ := pullback.snd (L.quotientFieldBorelOrbitSourceToSlice D m hm K i) (L.quotientFieldBorelOrbitSourceToSlice D m hm K i)
  have heG : (x ≫ (L.quotientFieldBorelOrbitSourceCorrection D m hm K i)) ≫ (L.quotientFieldBorelSaturatedOrbitMap D m hm K) = (y ≫ (L.quotientFieldBorelOrbitSourceCorrection D m hm K i)) ≫ (L.quotientFieldBorelSaturatedOrbitMap D m hm K) := by
    have h := congrArg (fun t => t ≫ (L.quotientFieldBorelOrbitSliceToOrbit D m hm K i)) (pullback.condition (f := (L.quotientFieldBorelOrbitSourceToSlice D m hm K i)) (g := (L.quotientFieldBorelOrbitSourceToSlice D m hm K i)))
    simpa only [Category.assoc,L.quotientFieldBorelOrbitSourceToSlice_triangle] using h
  obtain ⟨h,hi,_⟩ := (L.quotientFieldBorelSaturatedOrbitMap_fibres D m hm K P
    (x ≫ (L.quotientFieldBorelOrbitSourceCorrection D m hm K i)) (y ≫ (L.quotientFieldBorelOrbitSourceCorrection D m hm K i))).mp heG
  have hE := congrArg (fun t => t ≫ snd (Unitriangular.glObject K 1) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm))) hi
  simp only [MonObj.mul_comp,GrpObj.inv_comp,Category.assoc,
    (L.quotientFieldBorelSaturatedStabilizerGraph_projections D m hm K).2,
    (L.quotientFieldBorelOrbitSourceCorrection_projections D m hm K i).2] at hE
  have heOld : (L.quotientFieldBorelOrbitSourceToSlice D m hm K i) ≫ (L.quotientFieldBorelOrbitSliceToChart D m hm K i) = (L.quotientFieldBorelChart D m hm K i) :=
    L.quotientFieldBorelOrbitSourceToSlice_chart D m hm K i
  have hOld : x ≫ (L.quotientFieldBorelChart D m hm K i) = y ≫ (L.quotientFieldBorelChart D m hm K i) := by
    have ht := congrArg (fun t => t ≫ (L.quotientFieldBorelOrbitSliceToChart D m hm K i)) (pullback.condition (f := (L.quotientFieldBorelOrbitSourceToSlice D m hm K i)) (g := (L.quotientFieldBorelOrbitSourceToSlice D m hm K i)))
    simpa only [Category.assoc,heOld] using ht
  obtain ⟨h0,h0j,hu⟩ := (L.scheme_quotientFieldBorelChart_fibres D m hm K i P x y).mp hOld
  let delta : P ⟶ (L.quotientFieldBorel D m hm K).object := (L.quotientFieldBorelOrbitSliceKernelPairIso D m hm K i).inv ≫ snd _ _
  have hd : delta ≫ (L.quotientFieldBorel D m hm K).inclusion = (x ≫ orbitCoordinateInclusion (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i)⁻¹ * (y ≫ orbitCoordinateInclusion (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i) := by
    exact L.quotientFieldBorelOrbitSliceKernelPairIso_difference D m hm K i
  have hh : h = delta := (hu h hE).trans (hu delta hd).symm
  change delta ≫ (L.quotientFieldBorelSaturatedStabilizerGraph D m hm K) = _
  rw [← hh]
  exact hi

end LocalDensityMass.BasedLattice
