import LocalDensityMass.Foundations.GroupSchemes.ProjectiveSaturatedTranslations
import LocalDensityMass.Foundations.FlagVarieties.Orbits.SaturatedDomain
import LocalDensityMass.Foundations.FlagVarieties.Orbits.SaturatedImage
import LocalDensityMass.Foundations.GroupSchemes.ReducedOrbitClosure
import LocalDensityMass.Foundations.FlagVarieties.Families.SymmetricActionGrading
import LocalDensityMass.Foundations.FlagVarieties.Orbits.SaturatedOrbit
import LocalDensityMass.Foundations.FlagVarieties.Families.LineCharacter

/-! Saturated image openness in the same reduced closure.
All translation, geometry and rational-lifting inputs are derived. -/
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
local instance saturatedOpenCentralQGroup : GrpObj (L.identityRightInvariantObject D m hm) :=
  L.identityRightInvariantGroup D m hm
local instance saturatedOpenCentralQAffine : IsAffine (L.identityRightInvariantObject D m hm).left :=
  (L.identityRightInvariantObject_geometry D m hm).1
local instance saturatedOpenCentralQFT : LocallyOfFiniteType (L.identityRightInvariantObject D m hm).hom :=
  (L.identityRightInvariantObject_geometry D m hm).2

variable (K : Type u) [Field K] [Algebra κ K]
local instance saturatedOpenFieldQGroup : GrpObj
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)) := Functor.grpObjObj
local instance saturatedOpenFieldQAffine : IsAffine
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)).left :=
  (GeometricComponentModel.field_geometry (K := K) _).1
local instance saturatedOpenFieldQFT : LocallyOfFiniteType
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)).hom :=
  (GeometricComponentModel.field_geometry (K := K) _).2

open RepresentationProjectiveCharts

variable [IsAlgClosed K]
local instance saturatedOpenGLGroup : GrpObj (Unitriangular.glObject K 1) := NaiveOrthogonal.groupObject 0
local instance saturatedOpenProductReduced : IsReduced (Unitriangular.glObject K 1 ⊗ ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm))).left :=
  L.quotientFieldBorelSaturatedSource_reduced D m hm K
def quotientFieldBorelSaturatedConeTranslationIso (g : 𝟙_ (Over (NaiveOrthogonal.Base (A := K))) ⟶ (Unitriangular.glObject K 1 ⊗ ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)))) :=
  saturatedConeTranslationIso (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) g

def quotientFieldBorelSaturatedClosureTranslationIso (g : 𝟙_ (Over (NaiveOrthogonal.Base (A := K))) ⟶ (Unitriangular.glObject K 1 ⊗ ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)))) : (L.quotientFieldBorelSaturatedConeOrbitClosureOver D m hm K) ≅ (L.quotientFieldBorelSaturatedConeOrbitClosureOver D m hm K) :=
  saturatedClosureTranslationIso (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) g

theorem quotientFieldBorelSaturatedConeOrbit_translation_square (g : 𝟙_ (Over (NaiveOrthogonal.Base (A := K))) ⟶ (Unitriangular.glObject K 1 ⊗ ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)))) :
    (orbitSourceTranslation (Unitriangular.glObject K 1 ⊗ ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm))) g).hom ≫ L.quotientFieldBorelSaturatedConeOrbit D m hm K =
      L.quotientFieldBorelSaturatedConeOrbit D m hm K ≫ (L.quotientFieldBorelSaturatedConeTranslationIso D m hm K g).hom :=
  saturatedConeOrbit_translation_square (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) g

theorem quotientFieldBorelSaturatedClosure_translation_square (g : 𝟙_ (Over (NaiveOrthogonal.Base (A := K))) ⟶ (Unitriangular.glObject K 1 ⊗ ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)))) :
    (orbitSourceTranslation (Unitriangular.glObject K 1 ⊗ ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm))) g).hom ≫ (L.quotientFieldBorelSaturatedConeOrbitClosureFactorOver D m hm K) =
      (L.quotientFieldBorelSaturatedConeOrbitClosureFactorOver D m hm K) ≫ (L.quotientFieldBorelSaturatedClosureTranslationIso D m hm K g).hom :=
  saturatedClosureFactor_translation_square (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) g

theorem quotientFieldBorelSaturatedImage_open :
    IsOpen (Set.range (L.quotientFieldBorelSaturatedConeOrbitClosureFactor D m hm K)) := by
  letI := (L.quotientFieldBorelSaturatedSource_geometry D m hm K).1
  letI := (L.quotientFieldBorelSaturatedSource_geometry D m hm K).2
  letI : IsAffine (L.quotientFieldBorelSaturatedConeOrbitClosureOver D m hm K).left := (L.quotientFieldBorelSaturatedConeOrbitClosure_geometry D m hm K).1
  letI := (L.quotientFieldBorelSaturatedConeOrbitClosure_geometry D m hm K).2
  exact ConstructibleOrbitOpen.isOpen_range (L.quotientFieldBorelSaturatedConeOrbitClosureFactorOver D m hm K)
    (L.quotientFieldBorelSaturatedClosureTranslationIso D m hm K)
    (L.quotientFieldBorelSaturatedClosure_translation_square D m hm K)
    (L.quotientFieldBorelSaturatedConeOrbitClosureFactor_constructible D m hm K)
    (L.quotientFieldBorelSaturatedConeOrbitClosureFactor_dense D m hm K)

/-- The image as an open of the same saturated closure. -/
def quotientFieldBorelSaturatedOrbitOpen :
    (L.quotientFieldBorelSaturatedConeOrbitClosureOver D m hm K).left.Opens :=
  ⟨Set.range (L.quotientFieldBorelSaturatedConeOrbitClosureFactorOver D m hm K).left,
    L.quotientFieldBorelSaturatedImage_open D m hm K⟩

/-- An open subscheme, with the unchanged Spec K base. -/
def quotientFieldBorelSaturatedOrbit : Over (NaiveOrthogonal.Base (A := K)) :=
  OpenFactor.object (L.quotientFieldBorelSaturatedOrbitOpen D m hm K)

def quotientFieldBorelSaturatedOrbitToClosure :
    L.quotientFieldBorelSaturatedOrbit D m hm K ⟶ L.quotientFieldBorelSaturatedConeOrbitClosureOver D m hm K :=
  OpenFactor.inclusion (L.quotientFieldBorelSaturatedOrbitOpen D m hm K)

theorem quotientFieldBorelSaturatedOrbitToClosure_open :
    IsOpenImmersion (L.quotientFieldBorelSaturatedOrbitToClosure D m hm K).left := by
  change IsOpenImmersion (L.quotientFieldBorelSaturatedOrbitOpen D m hm K).ι
  infer_instance

def quotientFieldBorelSaturatedOrbitInclusion :
    L.quotientFieldBorelSaturatedOrbit D m hm K ⟶ L.quotientFieldBorelCone D m hm K :=
  L.quotientFieldBorelSaturatedOrbitToClosure D m hm K ≫
    L.quotientFieldBorelSaturatedConeOrbitClosureInclusionOver D m hm K

/-- The whole map into the orbit open, not a quotient certificate. -/
def quotientFieldBorelSaturatedOrbitMap :
    (Unitriangular.glObject K 1 ⊗ ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm))) ⟶ L.quotientFieldBorelSaturatedOrbit D m hm K :=
  OpenFactor.lift (L.quotientFieldBorelSaturatedConeOrbitClosureFactorOver D m hm K)
    (L.quotientFieldBorelSaturatedOrbitOpen D m hm K) Set.Subset.rfl

theorem quotientFieldBorelSaturatedOrbitMap_toClosure :
    L.quotientFieldBorelSaturatedOrbitMap D m hm K ≫ L.quotientFieldBorelSaturatedOrbitToClosure D m hm K =
      L.quotientFieldBorelSaturatedConeOrbitClosureFactorOver D m hm K :=
  OpenFactor.lift_inclusion (L.quotientFieldBorelSaturatedConeOrbitClosureFactorOver D m hm K)
    (L.quotientFieldBorelSaturatedOrbitOpen D m hm K) Set.Subset.rfl

theorem quotientFieldBorelSaturatedOrbitMap_triangle :
    L.quotientFieldBorelSaturatedOrbitMap D m hm K ≫ L.quotientFieldBorelSaturatedOrbitInclusion D m hm K =
      L.quotientFieldBorelSaturatedConeOrbit D m hm K := by
  rw [quotientFieldBorelSaturatedOrbitInclusion,← Category.assoc,
    L.quotientFieldBorelSaturatedOrbitMap_toClosure,
    L.quotientFieldBorelSaturatedConeOrbitClosure_over_triangle]

/-- Every arbitrary scheme test retains the entire old saturated orbit map. -/
theorem quotientFieldBorelSaturatedOrbitMap_on_tests {T : Scheme.{u}}
    (p : T ⟶ (Unitriangular.glObject K 1 ⊗ ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm))).left) :
    (p ≫ (L.quotientFieldBorelSaturatedOrbitMap D m hm K).left) ≫
      (L.quotientFieldBorelSaturatedOrbitInclusion D m hm K).left =
        p ≫ (L.quotientFieldBorelSaturatedConeOrbit D m hm K).left := by
  rw [Category.assoc]
  exact congrArg (fun t => p ≫ t.left) (L.quotientFieldBorelSaturatedOrbitMap_triangle D m hm K)

/-- All-point surjectivity onto the orbit, without flatness. -/
theorem quotientFieldBorelSaturatedOrbitMap_surjective :
    Surjective (L.quotientFieldBorelSaturatedOrbitMap D m hm K).left := by
  constructor
  intro x
  have hx : (L.quotientFieldBorelSaturatedOrbitOpen D m hm K).ι x ∈
      Set.range (L.quotientFieldBorelSaturatedConeOrbitClosureFactor D m hm K) := x.property
  obtain ⟨p,hp⟩ := hx
  refine ⟨p,(L.quotientFieldBorelSaturatedOrbitOpen D m hm K).ι.isOpenEmbedding.injective ?_⟩
  have h := congrArg (fun t => t.left p) (L.quotientFieldBorelSaturatedOrbitMap_toClosure D m hm K)
  exact h.trans hp

/-- The orbit inclusion has EXACTLY the saturated whole image. -/
theorem quotientFieldBorelSaturatedOrbitInclusion_range :
    Set.range (L.quotientFieldBorelSaturatedOrbitInclusion D m hm K).left =
      Set.range (L.quotientFieldBorelSaturatedConeOrbit D m hm K).left := by
  change Set.range ((L.quotientFieldBorelSaturatedConeOrbitClosureInclusionOver D m hm K).left ∘
    (L.quotientFieldBorelSaturatedOrbitOpen D m hm K).ι) = _
  rw [Set.range_comp,Scheme.Opens.range_ι]
  change (L.quotientFieldBorelSaturatedConeOrbitClosureInclusionOver D m hm K).left ''
    Set.range (L.quotientFieldBorelSaturatedConeOrbitClosureFactorOver D m hm K).left = _
  rw [← Set.range_comp]
  change Set.range (L.quotientFieldBorelSaturatedConeOrbitClosureFactorOver D m hm K ≫
    L.quotientFieldBorelSaturatedConeOrbitClosureInclusionOver D m hm K).left = _
  rw [L.quotientFieldBorelSaturatedConeOrbitClosure_over_triangle]

/-- Local closedness in the same cone, on all scheme points. -/
theorem quotientFieldBorelSaturatedImage_locallyClosed :
    IsLocallyClosed (Set.range (L.quotientFieldBorelSaturatedConeOrbit D m hm K).left) := by
  let j := L.quotientFieldBorelSaturatedConeOrbitClosureInclusion D m hm K
  letI : IsClosedImmersion j := L.quotientFieldBorelSaturatedConeOrbitClosureInclusion_closed D m hm K
  have h : j '' Set.range (L.quotientFieldBorelSaturatedConeOrbitClosureFactor D m hm K) =
      Set.range (L.quotientFieldBorelSaturatedConeOrbit D m hm K).left := by
    rw [← Set.range_comp]
    change Set.range (_ ≫ j) = _
    rw [L.quotientFieldBorelSaturatedConeOrbitClosure_triangle]
  rw [← h]
  exact (L.quotientFieldBorelSaturatedImage_open D m hm K).isLocallyClosed.image
    j.isClosedEmbedding.isInducing j.isClosedEmbedding.isClosed_range.isLocallyClosed

theorem quotientFieldBorelSaturatedOrbit_reduced :
    IsReduced (L.quotientFieldBorelSaturatedOrbit D m hm K).left := by
  letI : IsReduced (L.quotientFieldBorelSaturatedConeOrbitClosureOver D m hm K).left :=
    L.quotientFieldBorelSaturatedConeOrbitClosure_reduced D m hm K
  letI := L.quotientFieldBorelSaturatedOrbitToClosure_open D m hm K
  exact isReduced_of_isOpenImmersion (L.quotientFieldBorelSaturatedOrbitToClosure D m hm K).left

theorem quotientFieldBorelSaturatedOrbit_finiteType :
    LocallyOfFiniteType (L.quotientFieldBorelSaturatedOrbit D m hm K).hom := by
  letI : LocallyOfFiniteType (L.quotientFieldBorelSaturatedConeOrbitClosureOver D m hm K).hom :=
    (L.quotientFieldBorelSaturatedConeOrbitClosure_geometry D m hm K).2
  change LocallyOfFiniteType ((L.quotientFieldBorelSaturatedOrbitOpen D m hm K).ι ≫ _)
  infer_instance

end LocalDensityMass.BasedLattice
