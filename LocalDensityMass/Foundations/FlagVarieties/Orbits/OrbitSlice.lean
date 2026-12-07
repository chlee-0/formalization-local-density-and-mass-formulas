import LocalDensityMass.Foundations.FlagVarieties.Orbits.SaturatedQuotient
import LocalDensityMass.Foundations.FlagVarieties.Orbits.ConeChartRecovery
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.ProjectiveOrbitSlice

/-! Coordinate-one slices of same saturated orbit. -/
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
local instance orbitSliceCentralQGroup : GrpObj (L.identityRightInvariantObject D m hm) :=
  L.identityRightInvariantGroup D m hm
local instance orbitSliceCentralQAffine : IsAffine (L.identityRightInvariantObject D m hm).left :=
  (L.identityRightInvariantObject_geometry D m hm).1
local instance orbitSliceCentralQFT : LocallyOfFiniteType (L.identityRightInvariantObject D m hm).hom :=
  (L.identityRightInvariantObject_geometry D m hm).2

variable (K : Type u) [Field K] [Algebra κ K]
local instance orbitSliceFieldQGroup : GrpObj
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)) := Functor.grpObjObj
local instance orbitSliceFieldQAffine : IsAffine
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)).left :=
  (GeometricComponentModel.field_geometry (K := K) _).1
local instance orbitSliceFieldQFT : LocallyOfFiniteType
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)).hom :=
  (GeometricComponentModel.field_geometry (K := K) _).2

open RepresentationProjectiveCharts TopologicalSpace

variable [IsAlgClosed K]
local instance orbitSliceGLGroup : GrpObj (Unitriangular.glObject K 1) := NaiveOrthogonal.groupObject 0

theorem quotientFieldBorelSaturatedOrbitToPunctured_mono : Mono (L.quotientFieldBorelSaturatedOrbitToPunctured D m hm K) := by
  letI : Mono (L.quotientFieldBorelSaturatedOrbitInclusion D m hm K) := by
    change Mono (saturatedOrbitInclusion (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) (L.quotientFieldBorelSaturatedOrbitOpen D m hm K))
    exact saturatedOrbitInclusion_mono _ _ _ _ _
  constructor
  intro X f g h
  apply (cancel_mono (L.quotientFieldBorelSaturatedOrbitInclusion D m hm K)).mp
  simpa only [Category.assoc,L.quotientFieldBorelSaturatedOrbitToPunctured_inclusion] using
    congrArg (fun q => q ≫ L.quotientFieldBorelPuncturedConeInclusion D m hm K) h

local instance originalOrbitToPuncturedMono : Mono (L.quotientFieldBorelSaturatedOrbitToPunctured D m hm K) :=
  L.quotientFieldBorelSaturatedOrbitToPunctured_mono D m hm K

theorem quotientFieldBorelOrbitSlice_action_triangle
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (g : X ⟶ Unitriangular.glObject K 1 ⊗ ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm))) (q : X ⟶ (L.quotientFieldBorelSaturatedOrbit D m hm K)) :
    (lift g q ≫ (L.quotientFieldBorelSaturatedAction D m hm K)) ≫ ((L.quotientFieldBorelSaturatedOrbitToPunctured D m hm K) ≫ L.quotientFieldBorelPuncturedConeInclusion D m hm K) =
      lift g (q ≫ (L.quotientFieldBorelSaturatedOrbitToPunctured D m hm K) ≫ L.quotientFieldBorelPuncturedConeInclusion D m hm K) ≫
        L.quotientFieldBorelSaturatedConeAction D m hm K := by
  rw [L.quotientFieldBorelSaturatedOrbitToPunctured_inclusion]
  exact L.quotientFieldBorelSaturatedAction_on_tests D m hm K g q

abbrev quotientFieldBorelOrbitCoordinate (i : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) := orbitCoordinate (L.quotientFieldBorelLineBasis D m hm K) (L.quotientFieldBorelSaturatedOrbitToPunctured D m hm K) i
abbrev quotientFieldBorelOrbitSlice (i : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) := orbitSlice (L.quotientFieldBorelLineBasis D m hm K) (L.quotientFieldBorelSaturatedOrbitToPunctured D m hm K) i

def quotientFieldBorelOrbitSliceToChart (i : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) : (L.quotientFieldBorelOrbitSlice D m hm K i) ⟶
    AffineEtaleReduction.affine (A := K) (chartRing (k := K) i) := orbitSliceToChart (L.quotientFieldBorelLineBasis D m hm K) (L.quotientFieldBorelSaturatedOrbitToPunctured D m hm K) i

theorem quotientFieldBorelOrbitSliceToChart_mono (i : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :
    Mono (L.quotientFieldBorelOrbitSliceToChart D m hm K i) :=
  orbitSliceToChart_mono (L.quotientFieldBorelLineBasis D m hm K) (L.quotientFieldBorelSaturatedOrbitToPunctured D m hm K) i

def quotientFieldBorelOrbitSliceToOrbit (i : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) : (L.quotientFieldBorelOrbitSlice D m hm K i) ⟶ (L.quotientFieldBorelSaturatedOrbit D m hm K) :=
  orbitSliceToOrbit (L.quotientFieldBorelLineBasis D m hm K) (L.quotientFieldBorelSaturatedOrbitToPunctured D m hm K) i

theorem quotientFieldBorelOrbitSlice_triangle (i : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :
    (L.quotientFieldBorelOrbitSliceToOrbit D m hm K i) ≫ (L.quotientFieldBorelSaturatedOrbitToPunctured D m hm K) =
      (L.quotientFieldBorelOrbitSliceToChart D m hm K i) ≫ (coordinateSection (L.quotientFieldBorelLineBasis D m hm K) i) ≫ (coordinateToPunctured (L.quotientFieldBorelLineBasis D m hm K) i) :=
  orbitSlice_triangle (L.quotientFieldBorelLineBasis D m hm K) (L.quotientFieldBorelSaturatedOrbitToPunctured D m hm K) i

def quotientFieldBorelOrbitCoordinateScalar (i : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :
    Unitriangular.glObject K 1 ⊗ (L.quotientFieldBorelOrbitCoordinate D m hm K i) ⟶ (L.quotientFieldBorelOrbitCoordinate D m hm K i) := orbitCoordinateScalar (L.quotientFieldBorelLineBasis D m hm K) (L.quotientFieldBorelSaturatedOrbitToPunctured D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelSaturatedAction D m hm K) (L.quotientFieldBorelOrbitSlice_action_triangle D m hm K) i

theorem quotientFieldBorelOrbitCoordinateScalar_projection (i : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :
    (L.quotientFieldBorelOrbitCoordinateScalar D m hm K i) ≫ pullback.snd (L.quotientFieldBorelSaturatedOrbitToPunctured D m hm K) (coordinateToPunctured (L.quotientFieldBorelLineBasis D m hm K) i) =
      lift (fst _ _) (snd _ _ ≫ pullback.snd (L.quotientFieldBorelSaturatedOrbitToPunctured D m hm K) (coordinateToPunctured (L.quotientFieldBorelLineBasis D m hm K) i)) ≫ coordinateScalarAction (L.quotientFieldBorelLineBasis D m hm K) i :=
  orbitCoordinateScalar_projection (L.quotientFieldBorelLineBasis D m hm K) (L.quotientFieldBorelSaturatedOrbitToPunctured D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelSaturatedAction D m hm K) (L.quotientFieldBorelOrbitSlice_action_triangle D m hm K) i

theorem quotientFieldBorelOrbitCoordinateScalar_one (i : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K)))
    {X : Over (NaiveOrthogonal.Base (A := K))} (q : X ⟶ (L.quotientFieldBorelOrbitCoordinate D m hm K i)) :
    lift (1 : X ⟶ Unitriangular.glObject K 1) q ≫ (L.quotientFieldBorelOrbitCoordinateScalar D m hm K i) = q := orbitCoordinateScalar_one (L.quotientFieldBorelLineBasis D m hm K) (L.quotientFieldBorelSaturatedOrbitToPunctured D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelSaturatedAction D m hm K) (L.quotientFieldBorelOrbitSlice_action_triangle D m hm K) i q

theorem quotientFieldBorelOrbitCoordinateScalar_inverse (i : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K)))
    {X : Over (NaiveOrthogonal.Base (A := K))}
    (s : X ⟶ Unitriangular.glObject K 1) (q : X ⟶ (L.quotientFieldBorelOrbitCoordinate D m hm K i)) :
    lift s (lift s⁻¹ q ≫ (L.quotientFieldBorelOrbitCoordinateScalar D m hm K i)) ≫ (L.quotientFieldBorelOrbitCoordinateScalar D m hm K i) = q ∧
    lift s⁻¹ (lift s q ≫ (L.quotientFieldBorelOrbitCoordinateScalar D m hm K i)) ≫ (L.quotientFieldBorelOrbitCoordinateScalar D m hm K i) = q := orbitCoordinateScalar_inverse (L.quotientFieldBorelLineBasis D m hm K) (L.quotientFieldBorelSaturatedOrbitToPunctured D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelSaturatedAction D m hm K) (L.quotientFieldBorelOrbitSlice_action_triangle D m hm K) i s q

def quotientFieldBorelOrbitCoordinateNormalizationIso (i : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :
    (L.quotientFieldBorelOrbitCoordinate D m hm K i) ≅ Unitriangular.glObject K 1 ⊗ (L.quotientFieldBorelOrbitSlice D m hm K i) := orbitCoordinateNormalizationIso (L.quotientFieldBorelLineBasis D m hm K) (L.quotientFieldBorelSaturatedOrbitToPunctured D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelSaturatedAction D m hm K) (L.quotientFieldBorelOrbitSlice_action_triangle D m hm K) i

theorem quotientFieldBorelOrbitCoordinateNormalization_inverses (i : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :
    (L.quotientFieldBorelOrbitCoordinateNormalizationIso D m hm K i).hom ≫ (L.quotientFieldBorelOrbitCoordinateNormalizationIso D m hm K i).inv = 𝟙 _ ∧ (L.quotientFieldBorelOrbitCoordinateNormalizationIso D m hm K i).inv ≫ (L.quotientFieldBorelOrbitCoordinateNormalizationIso D m hm K i).hom = 𝟙 _ :=
  ⟨Iso.hom_inv_id _,Iso.inv_hom_id _⟩

theorem quotientFieldBorelOrbitCoordinateNormalization_projections (i : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :
    (L.quotientFieldBorelOrbitCoordinateNormalizationIso D m hm K i).hom ≫ fst _ _ = orbitCoordinateUnit (L.quotientFieldBorelLineBasis D m hm K) (L.quotientFieldBorelSaturatedOrbitToPunctured D m hm K) i ∧
    (L.quotientFieldBorelOrbitCoordinateNormalizationIso D m hm K i).hom ≫ snd _ _ ≫ (L.quotientFieldBorelOrbitSliceToChart D m hm K i) =
      orbitCoordinateProjection (L.quotientFieldBorelLineBasis D m hm K) (L.quotientFieldBorelSaturatedOrbitToPunctured D m hm K) i := by
  constructor
  · exact lift_fst _ _
  · rw [← Category.assoc]
    exact (congrArg (fun q => q ≫ orbitSliceToChart (L.quotientFieldBorelLineBasis D m hm K) (L.quotientFieldBorelSaturatedOrbitToPunctured D m hm K) i) (lift_snd _ _)).trans
      (orbitCoordinateNormalize_projection (L.quotientFieldBorelLineBasis D m hm K) (L.quotientFieldBorelSaturatedOrbitToPunctured D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelSaturatedAction D m hm K) (L.quotientFieldBorelOrbitSlice_action_triangle D m hm K) i)

theorem quotientFieldBorelOrbitCoordinateNormalization_inv_triangle (i : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :
    (L.quotientFieldBorelOrbitCoordinateNormalizationIso D m hm K i).inv ≫ pullback.snd (L.quotientFieldBorelSaturatedOrbitToPunctured D m hm K) (coordinateToPunctured (L.quotientFieldBorelLineBasis D m hm K) i) =
      lift (fst _ _) (snd _ _ ≫ (L.quotientFieldBorelOrbitSliceToChart D m hm K i)) ≫
        coneDenormalize (L.quotientFieldBorelLineBasis D m hm K) i := orbitCoordinateDenormalize_projection (L.quotientFieldBorelLineBasis D m hm K) (L.quotientFieldBorelSaturatedOrbitToPunctured D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelSaturatedAction D m hm K) (L.quotientFieldBorelOrbitSlice_action_triangle D m hm K) i

end LocalDensityMass.BasedLattice
