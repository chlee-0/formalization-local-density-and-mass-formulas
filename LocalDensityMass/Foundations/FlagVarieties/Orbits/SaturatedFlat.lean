import LocalDensityMass.Foundations.FlagVarieties.Orbits.SaturatedAction
import LocalDensityMass.Foundations.FlatDescent.AffineMorphismFlatOpen
import LocalDensityMass.Foundations.FlatDescent.HomogeneousOrbitFlatOpen

/-! Saturated map: whole-preimage flat open, flatness and
fppf local lifts. The target has no group law. No quotient certificate is used. -/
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
local instance saturatedFlatCentralQGroup : GrpObj (L.identityRightInvariantObject D m hm) :=
  L.identityRightInvariantGroup D m hm
local instance saturatedFlatCentralQAffine : IsAffine (L.identityRightInvariantObject D m hm).left :=
  (L.identityRightInvariantObject_geometry D m hm).1
local instance saturatedFlatCentralQFT : LocallyOfFiniteType (L.identityRightInvariantObject D m hm).hom :=
  (L.identityRightInvariantObject_geometry D m hm).2

variable (K : Type u) [Field K] [Algebra κ K]
local instance saturatedFlatFieldQGroup : GrpObj
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)) := Functor.grpObjObj
local instance saturatedFlatFieldQAffine : IsAffine
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)).left :=
  (GeometricComponentModel.field_geometry (K := K) _).1
local instance saturatedFlatFieldQFT : LocallyOfFiniteType
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)).hom :=
  (GeometricComponentModel.field_geometry (K := K) _).2

open RepresentationProjectiveCharts TopologicalSpace

variable [IsAlgClosed K]
local instance saturatedFlatGLGroup : GrpObj (Unitriangular.glObject K 1) := NaiveOrthogonal.groupObject 0

local instance saturatedFlatProductAffine : IsAffine (Unitriangular.glObject K 1 ⊗ ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm))).left :=
  (L.quotientFieldBorelSaturatedSource_geometry D m hm K).1
local instance saturatedFlatProductFT : LocallyOfFiniteType (Unitriangular.glObject K 1 ⊗ ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm))).hom :=
  (L.quotientFieldBorelSaturatedSource_geometry D m hm K).2
local instance saturatedFlatOrbitFT : LocallyOfFiniteType (L.quotientFieldBorelSaturatedOrbit D m hm K).hom :=
  L.quotientFieldBorelSaturatedOrbit_finiteType D m hm K
local instance saturatedFlatOrbitReduced : IsReduced (L.quotientFieldBorelSaturatedOrbit D m hm K).left :=
  L.quotientFieldBorelSaturatedOrbit_reduced D m hm K
local instance saturatedFlatOrbitNonempty : Nonempty (L.quotientFieldBorelSaturatedOrbit D m hm K).left :=
  ⟨(L.quotientFieldBorelSaturatedOrbitMap D m hm K).left ((η[(Unitriangular.glObject K 1 ⊗ ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)))]).left (IsLocalRing.closedPoint K))⟩

/-- The same orbit is Noetherian, without assuming that it is affine. -/
theorem quotientFieldBorelSaturatedOrbit_noetherian : IsNoetherian (L.quotientFieldBorelSaturatedOrbit D m hm K).left := by
  letI : IsNoetherian (Unitriangular.glObject K 1 ⊗ ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm))).left := { __ := (@LocallyOfFiniteType.isLocallyNoetherian _
    (Spec (.of K)) (Unitriangular.glObject K 1 ⊗ ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm))).hom inferInstance inferInstance) }
  letI := L.quotientFieldBorelSaturatedOrbitMap_surjective D m hm K
  letI : NoetherianSpace (L.quotientFieldBorelSaturatedOrbit D m hm K).left := noetherianSpace_of_surjective (L.quotientFieldBorelSaturatedOrbitMap D m hm K).left
    (L.quotientFieldBorelSaturatedOrbitMap D m hm K).left.continuous (L.quotientFieldBorelSaturatedOrbitMap D m hm K).left.surjective
  exact { __ := (@LocallyOfFiniteType.isLocallyNoetherian _
    (Spec (.of K)) (L.quotientFieldBorelSaturatedOrbit D m hm K).hom inferInstance inferInstance) }

/-- Open followed by same affine closure structural map is separated. -/
theorem quotientFieldBorelSaturatedOrbit_separated : IsSeparated (L.quotientFieldBorelSaturatedOrbit D m hm K).hom := by
  letI : IsAffine (L.quotientFieldBorelSaturatedConeOrbitClosureOver D m hm K).left := (L.quotientFieldBorelSaturatedConeOrbitClosure_geometry D m hm K).1
  letI : IsAffineHom (L.quotientFieldBorelSaturatedConeOrbitClosureOver D m hm K).hom := isAffineHom_of_isAffine (L.quotientFieldBorelSaturatedConeOrbitClosureOver D m hm K).hom
  letI := L.quotientFieldBorelSaturatedOrbitToClosure_open D m hm K
  change IsSeparated ((L.quotientFieldBorelSaturatedOrbitToClosure D m hm K).left ≫ (L.quotientFieldBorelSaturatedConeOrbitClosureOver D m hm K).hom)
  infer_instance

/-- The whole old source is affine over this nonaffine target. -/
theorem quotientFieldBorelSaturatedOrbitMap_affine : IsAffineHom (L.quotientFieldBorelSaturatedOrbitMap D m hm K).left := by
  letI := L.quotientFieldBorelSaturatedOrbit_separated D m hm K
  exact AffineMorphismFlatOpen.map_affine (L.quotientFieldBorelSaturatedOrbitMap D m hm K)

theorem quotientFieldBorelSaturatedOrbitMap_finiteType : LocallyOfFiniteType (L.quotientFieldBorelSaturatedOrbitMap D m hm K).left :=
  AffineGroupFlatNeighborhood.map_finiteType (L.quotientFieldBorelSaturatedOrbitMap D m hm K)

theorem quotientFieldBorelSaturatedOrbitMap_finitePresentation : LocallyOfFinitePresentation (L.quotientFieldBorelSaturatedOrbitMap D m hm K).left := by
  letI := L.quotientFieldBorelSaturatedOrbit_noetherian D m hm K
  letI := L.quotientFieldBorelSaturatedOrbitMap_finiteType D m hm K
  exact AffineMorphismFlatOpen.finitePresentation (L.quotientFieldBorelSaturatedOrbitMap D m hm K).left

/-- The integral chart and its whole old-map preimage coordinate hom. -/
theorem quotientFieldBorelSaturatedOrbitMap_integralChart :
    ∃ V : (L.quotientFieldBorelSaturatedOrbit D m hm K).left.affineOpens, (V.1 : Set (L.quotientFieldBorelSaturatedOrbit D m hm K).left).Nonempty ∧
      IsIntegral V.1.toScheme ∧ IsDomain Γ((L.quotientFieldBorelSaturatedOrbit D m hm K).left,V.1) ∧ IsNoetherianRing Γ((L.quotientFieldBorelSaturatedOrbit D m hm K).left,V.1) ∧
      IsAffineOpen ((L.quotientFieldBorelSaturatedOrbitMap D m hm K).left ⁻¹ᵁ V.1) ∧
      ((L.quotientFieldBorelSaturatedOrbitMap D m hm K).left.appLE V.1 ((L.quotientFieldBorelSaturatedOrbitMap D m hm K).left ⁻¹ᵁ V.1) le_rfl).hom.FiniteType := by
  letI := L.quotientFieldBorelSaturatedOrbit_noetherian D m hm K
  letI := L.quotientFieldBorelSaturatedOrbitMap_affine D m hm K
  letI := L.quotientFieldBorelSaturatedOrbitMap_finiteType D m hm K
  obtain ⟨V,hV,hI,hD,hN⟩ := IntegralAffineTarget.exists_domain (L.quotientFieldBorelSaturatedOrbit D m hm K).left
  have hA : IsAffineOpen ((L.quotientFieldBorelSaturatedOrbitMap D m hm K).left ⁻¹ᵁ V.1) := IsAffineHom.isAffine_preimage _ V.2
  exact ⟨V,hV,hI,hD,hN,hA,(L.quotientFieldBorelSaturatedOrbitMap D m hm K).left.finiteType_appLE V.2 hA le_rfl⟩

/-- Nonempty target open with flatness on the entire preimage. -/
theorem quotientFieldBorelSaturatedOrbitMap_nonempty_flat_open :
    ∃ W : (L.quotientFieldBorelSaturatedOrbit D m hm K).left.Opens, (W : Set (L.quotientFieldBorelSaturatedOrbit D m hm K).left).Nonempty ∧ Flat (pullback.fst W.ι (L.quotientFieldBorelSaturatedOrbitMap D m hm K).left) := by
  letI := L.quotientFieldBorelSaturatedOrbit_noetherian D m hm K
  letI := L.quotientFieldBorelSaturatedOrbitMap_affine D m hm K
  letI := L.quotientFieldBorelSaturatedOrbitMap_finiteType D m hm K
  exact AffineMorphismFlatOpen.nonempty_flat_open (L.quotientFieldBorelSaturatedOrbitMap D m hm K).left

/-- Whole source/target translation square for the same map to O. -/
theorem quotientFieldBorelSaturatedOrbitMap_translation_square
    (g : 𝟙_ (Over (NaiveOrthogonal.Base (A := K))) ⟶ (Unitriangular.glObject K 1 ⊗ ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)))) :
    (orbitSourceTranslation (Unitriangular.glObject K 1 ⊗ ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm))) g).hom ≫ (L.quotientFieldBorelSaturatedOrbitMap D m hm K) =
      (L.quotientFieldBorelSaturatedOrbitMap D m hm K) ≫ (L.quotientFieldBorelSaturatedOrbitTranslationIso D m hm K g).hom := by
  letI : Mono (L.quotientFieldBorelSaturatedOrbitInclusion D m hm K) := by
    change Mono (saturatedOrbitInclusion (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) (L.quotientFieldBorelSaturatedOrbitOpen D m hm K))
    exact saturatedOrbitInclusion_mono (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) (L.quotientFieldBorelSaturatedOrbitOpen D m hm K)
  apply (cancel_mono (L.quotientFieldBorelSaturatedOrbitInclusion D m hm K)).mp
  rw [Category.assoc,L.quotientFieldBorelSaturatedOrbitMap_triangle,
    Category.assoc,L.quotientFieldBorelSaturatedOrbitTranslation_inclusion,
    ← Category.assoc,L.quotientFieldBorelSaturatedOrbitMap_triangle]
  exact L.quotientFieldBorelSaturatedConeOrbit_translation_square D m hm K g

/-- Flatness is derived from open and translations/transitivity. -/
theorem quotientFieldBorelSaturatedOrbitMap_flat : Flat (L.quotientFieldBorelSaturatedOrbitMap D m hm K).left :=
  (HomogeneousOrbitFlatOpen.flat_iff_nonempty_open (L.quotientFieldBorelSaturatedOrbitMap D m hm K)
    (orbitSourceTranslation (Unitriangular.glObject K 1 ⊗ ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)))) (L.quotientFieldBorelSaturatedOrbitTranslationIso D m hm K)
    (L.quotientFieldBorelSaturatedOrbitMap_translation_square D m hm K)
    (L.quotientFieldBorelSaturatedOrbit_points_transitive D m hm K)).mpr
      (L.quotientFieldBorelSaturatedOrbitMap_nonempty_flat_open D m hm K)

/-- The map is an fppf cover: these are morphism properties. -/
theorem quotientFieldBorelSaturatedOrbitMap_fppf :
    Flat (L.quotientFieldBorelSaturatedOrbitMap D m hm K).left ∧ Surjective (L.quotientFieldBorelSaturatedOrbitMap D m hm K).left ∧ LocallyOfFinitePresentation (L.quotientFieldBorelSaturatedOrbitMap D m hm K).left :=
  ⟨L.quotientFieldBorelSaturatedOrbitMap_flat D m hm K,
    L.quotientFieldBorelSaturatedOrbitMap_surjective D m hm K,
    L.quotientFieldBorelSaturatedOrbitMap_finitePresentation D m hm K⟩

/-- Cover of every receiving scheme point, no affine/reduced premise. -/
def quotientFieldBorelSaturatedOrbitCover {T : Scheme.{u}} (q : T ⟶ (L.quotientFieldBorelSaturatedOrbit D m hm K).left) : Scheme.{u} :=
  pullback (L.quotientFieldBorelSaturatedOrbitMap D m hm K).left q

def quotientFieldBorelSaturatedOrbitCoverMap {T : Scheme.{u}} (q : T ⟶ (L.quotientFieldBorelSaturatedOrbit D m hm K).left) :
    L.quotientFieldBorelSaturatedOrbitCover D m hm K q ⟶ T := pullback.snd _ _

def quotientFieldBorelSaturatedOrbitCoverLift {T : Scheme.{u}} (q : T ⟶ (L.quotientFieldBorelSaturatedOrbit D m hm K).left) :
    L.quotientFieldBorelSaturatedOrbitCover D m hm K q ⟶ (Unitriangular.glObject K 1 ⊗ ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm))).left := pullback.fst _ _

theorem quotientFieldBorelSaturatedOrbitCover_triangle {T : Scheme.{u}} (q : T ⟶ (L.quotientFieldBorelSaturatedOrbit D m hm K).left) :
    L.quotientFieldBorelSaturatedOrbitCoverLift D m hm K q ≫ (L.quotientFieldBorelSaturatedOrbitMap D m hm K).left =
      L.quotientFieldBorelSaturatedOrbitCoverMap D m hm K q ≫ q := pullback.condition

/-- All-scheme fppf-local lifts, not arbitrary global point surjectivity. -/
theorem quotientFieldBorelSaturatedOrbitCover_fppf {T : Scheme.{u}} (q : T ⟶ (L.quotientFieldBorelSaturatedOrbit D m hm K).left) :
    Flat (L.quotientFieldBorelSaturatedOrbitCoverMap D m hm K q) ∧
      Surjective (L.quotientFieldBorelSaturatedOrbitCoverMap D m hm K q) ∧
      LocallyOfFinitePresentation (L.quotientFieldBorelSaturatedOrbitCoverMap D m hm K q) := by
  letI := L.quotientFieldBorelSaturatedOrbitMap_flat D m hm K
  letI := L.quotientFieldBorelSaturatedOrbitMap_surjective D m hm K
  letI := L.quotientFieldBorelSaturatedOrbitMap_finitePresentation D m hm K
  change Flat (pullback.snd (L.quotientFieldBorelSaturatedOrbitMap D m hm K).left q) ∧ Surjective (pullback.snd (L.quotientFieldBorelSaturatedOrbitMap D m hm K).left q) ∧
    LocallyOfFinitePresentation (pullback.snd (L.quotientFieldBorelSaturatedOrbitMap D m hm K).left q)
  exact ⟨inferInstance,inferInstance,inferInstance⟩

end LocalDensityMass.BasedLattice
