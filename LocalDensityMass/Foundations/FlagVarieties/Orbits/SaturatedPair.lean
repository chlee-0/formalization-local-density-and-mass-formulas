import LocalDensityMass.Foundations.FlagVarieties.Orbits.SaturatedFlat
import LocalDensityMass.Geometry.Kernel.SchemeKernel.ProjectiveSaturatedKernelPair

/-! Same saturated kernel pair with the inverse-character graph.
Both inverses/projections retain whole morphisms. No quotient is assumed. -/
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
local instance saturatedPairCentralQGroup : GrpObj (L.identityRightInvariantObject D m hm) :=
  L.identityRightInvariantGroup D m hm
local instance saturatedPairCentralQAffine : IsAffine (L.identityRightInvariantObject D m hm).left :=
  (L.identityRightInvariantObject_geometry D m hm).1
local instance saturatedPairCentralQFT : LocallyOfFiniteType (L.identityRightInvariantObject D m hm).hom :=
  (L.identityRightInvariantObject_geometry D m hm).2

variable (K : Type u) [Field K] [Algebra κ K]
local instance saturatedPairFieldQGroup : GrpObj
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)) := Functor.grpObjObj
local instance saturatedPairFieldQAffine : IsAffine
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)).left :=
  (GeometricComponentModel.field_geometry (K := K) _).1
local instance saturatedPairFieldQFT : LocallyOfFiniteType
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)).hom :=
  (GeometricComponentModel.field_geometry (K := K) _).2

open RepresentationProjectiveCharts TopologicalSpace

variable [IsAlgClosed K]
local instance saturatedPairGLGroup : GrpObj (Unitriangular.glObject K 1) := NaiveOrthogonal.groupObject 0

local instance saturatedPairProductAffine : IsAffine (Unitriangular.glObject K 1 ⊗ ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm))).left :=
  (L.quotientFieldBorelSaturatedSource_geometry D m hm K).1
local instance saturatedPairProductFT : LocallyOfFiniteType (Unitriangular.glObject K 1 ⊗ ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm))).hom :=
  (L.quotientFieldBorelSaturatedSource_geometry D m hm K).2
local instance pairBorelMono : Mono (L.quotientFieldBorel D m hm K).inclusion := by
  constructor
  intro X p q h
  exact Over.OverMorphism.ext ((cancel_mono (L.quotientFieldBorel D m hm K).inclusion.left).mp (congrArg (fun t => t.left) h))
local instance pairConeMono : Mono (L.quotientFieldBorelSaturatedOrbitInclusion D m hm K) := by
  exact saturatedOrbitInclusion_mono (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) (L.quotientFieldBorelSaturatedOrbitOpen D m hm K)

def quotientFieldBorelSaturatedRight : (Unitriangular.glObject K 1 ⊗ ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm))) ⊗ (L.quotientFieldBorel D m hm K).object ⟶ (Unitriangular.glObject K 1 ⊗ ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm))) :=
  saturatedOrbitRight (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) (L.quotientFieldBorelProjectiveVector_primitive D m hm K) (L.quotientFieldBorel D m hm K).object (L.quotientFieldBorel D m hm K).inclusion (L.quotientFieldBorelLine_preserved D m hm K)

theorem quotientFieldBorelSaturatedRight_on_tests {X : Over (NaiveOrthogonal.Base (A := K))}
    (g : X ⟶ (Unitriangular.glObject K 1 ⊗ ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)))) (h : X ⟶ (L.quotientFieldBorel D m hm K).object) :
    lift g h ≫ (L.quotientFieldBorelSaturatedRight D m hm K) = g * (h ≫ (L.quotientFieldBorelSaturatedStabilizerGraph D m hm K)) :=
  saturatedOrbitRight_on_tests (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) (L.quotientFieldBorelProjectiveVector_primitive D m hm K) (L.quotientFieldBorel D m hm K).object (L.quotientFieldBorel D m hm K).inclusion (L.quotientFieldBorelLine_preserved D m hm K) g h

theorem quotientFieldBorelSaturatedRight_invariant : (L.quotientFieldBorelSaturatedRight D m hm K) ≫ (L.quotientFieldBorelSaturatedOrbitMap D m hm K) = fst (Unitriangular.glObject K 1 ⊗ ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm))) (L.quotientFieldBorel D m hm K).object ≫ (L.quotientFieldBorelSaturatedOrbitMap D m hm K) :=
  saturatedOrbitRight_invariant (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) (L.quotientFieldBorelProjectiveVector_primitive D m hm K) (L.quotientFieldBorel D m hm K).object (L.quotientFieldBorel D m hm K).inclusion (L.quotientFieldBorelLine_preserved D m hm K) (L.quotientFieldBorelSaturatedOrbitInclusion D m hm K) (L.quotientFieldBorelSaturatedOrbitMap D m hm K) (L.quotientFieldBorelSaturatedOrbitMap_triangle D m hm K)

theorem quotientFieldBorelSaturatedOrbitMap_fibres (X : Over (NaiveOrthogonal.Base (A := K)))
    (g gprime : X ⟶ (Unitriangular.glObject K 1 ⊗ ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)))) :
    g ≫ (L.quotientFieldBorelSaturatedOrbitMap D m hm K) = gprime ≫ (L.quotientFieldBorelSaturatedOrbitMap D m hm K) ↔ ∃! h : X ⟶ (L.quotientFieldBorel D m hm K).object, h ≫ (L.quotientFieldBorelSaturatedStabilizerGraph D m hm K) = g⁻¹ * gprime :=
  saturatedOrbitMap_fibres (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) (L.quotientFieldBorelProjectiveVector_primitive D m hm K) (L.quotientFieldBorel D m hm K).object (L.quotientFieldBorel D m hm K).inclusion (L.quotientFieldBorelLine_preserved D m hm K) (L.quotientFieldBorelProjectiveOrbit_stabilizer D m hm K) (L.quotientFieldBorelSaturatedOrbitInclusion D m hm K) (L.quotientFieldBorelSaturatedOrbitMap D m hm K) (L.quotientFieldBorelSaturatedOrbitMap_triangle D m hm K) X g gprime

def quotientFieldBorelSaturatedKernelPairIso : (Unitriangular.glObject K 1 ⊗ ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm))) ⊗ (L.quotientFieldBorel D m hm K).object ≅ pullback (L.quotientFieldBorelSaturatedOrbitMap D m hm K) (L.quotientFieldBorelSaturatedOrbitMap D m hm K) :=
  saturatedOrbitKernelPairIso (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) (L.quotientFieldBorelProjectiveVector_primitive D m hm K) (L.quotientFieldBorel D m hm K).object (L.quotientFieldBorel D m hm K).inclusion (L.quotientFieldBorelLine_preserved D m hm K) (L.quotientFieldBorelProjectiveOrbit_stabilizer D m hm K) (L.quotientFieldBorelSaturatedOrbitInclusion D m hm K) (L.quotientFieldBorelSaturatedOrbitMap D m hm K) (L.quotientFieldBorelSaturatedOrbitMap_triangle D m hm K)

theorem quotientFieldBorelSaturatedKernelPairIso_inverses : (L.quotientFieldBorelSaturatedKernelPairIso D m hm K).hom ≫ (L.quotientFieldBorelSaturatedKernelPairIso D m hm K).inv = 𝟙 _ ∧
    (L.quotientFieldBorelSaturatedKernelPairIso D m hm K).inv ≫ (L.quotientFieldBorelSaturatedKernelPairIso D m hm K).hom = 𝟙 _ := ⟨Iso.hom_inv_id _,Iso.inv_hom_id _⟩

theorem quotientFieldBorelSaturatedKernelPairIso_hom_projections :
    (L.quotientFieldBorelSaturatedKernelPairIso D m hm K).hom ≫ pullback.fst (L.quotientFieldBorelSaturatedOrbitMap D m hm K) (L.quotientFieldBorelSaturatedOrbitMap D m hm K) = fst (Unitriangular.glObject K 1 ⊗ ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm))) (L.quotientFieldBorel D m hm K).object ∧
    (L.quotientFieldBorelSaturatedKernelPairIso D m hm K).hom ≫ pullback.snd (L.quotientFieldBorelSaturatedOrbitMap D m hm K) (L.quotientFieldBorelSaturatedOrbitMap D m hm K) = (L.quotientFieldBorelSaturatedRight D m hm K) :=
  saturatedOrbitKernelPairIso_hom_projections (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) (L.quotientFieldBorelProjectiveVector_primitive D m hm K) (L.quotientFieldBorel D m hm K).object (L.quotientFieldBorel D m hm K).inclusion (L.quotientFieldBorelLine_preserved D m hm K) (L.quotientFieldBorelProjectiveOrbit_stabilizer D m hm K) (L.quotientFieldBorelSaturatedOrbitInclusion D m hm K) (L.quotientFieldBorelSaturatedOrbitMap D m hm K) (L.quotientFieldBorelSaturatedOrbitMap_triangle D m hm K)

theorem quotientFieldBorelSaturatedKernelPairIso_inv_first :
    (L.quotientFieldBorelSaturatedKernelPairIso D m hm K).inv ≫ fst (Unitriangular.glObject K 1 ⊗ ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm))) (L.quotientFieldBorel D m hm K).object = pullback.fst (L.quotientFieldBorelSaturatedOrbitMap D m hm K) (L.quotientFieldBorelSaturatedOrbitMap D m hm K) :=
  saturatedOrbitKernelPairIso_inv_first (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) (L.quotientFieldBorelProjectiveVector_primitive D m hm K) (L.quotientFieldBorel D m hm K).object (L.quotientFieldBorel D m hm K).inclusion (L.quotientFieldBorelLine_preserved D m hm K) (L.quotientFieldBorelProjectiveOrbit_stabilizer D m hm K) (L.quotientFieldBorelSaturatedOrbitInclusion D m hm K) (L.quotientFieldBorelSaturatedOrbitMap D m hm K) (L.quotientFieldBorelSaturatedOrbitMap_triangle D m hm K)

def quotientFieldBorelSaturatedDifference : pullback (L.quotientFieldBorelSaturatedOrbitMap D m hm K) (L.quotientFieldBorelSaturatedOrbitMap D m hm K) ⟶ (L.quotientFieldBorel D m hm K).object :=
  (L.quotientFieldBorelSaturatedKernelPairIso D m hm K).inv ≫ snd (Unitriangular.glObject K 1 ⊗ ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm))) (L.quotientFieldBorel D m hm K).object

theorem quotientFieldBorelSaturatedKernelPairIso_inv_second :
    (L.quotientFieldBorelSaturatedKernelPairIso D m hm K).inv ≫ snd (Unitriangular.glObject K 1 ⊗ ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm))) (L.quotientFieldBorel D m hm K).object = (L.quotientFieldBorelSaturatedDifference D m hm K) := rfl

theorem quotientFieldBorelSaturatedDifference_inclusion :
    (L.quotientFieldBorelSaturatedDifference D m hm K) ≫ (L.quotientFieldBorelSaturatedStabilizerGraph D m hm K) =
      (pullback.fst (L.quotientFieldBorelSaturatedOrbitMap D m hm K) (L.quotientFieldBorelSaturatedOrbitMap D m hm K))⁻¹ * pullback.snd (L.quotientFieldBorelSaturatedOrbitMap D m hm K) (L.quotientFieldBorelSaturatedOrbitMap D m hm K) := by
  rw [quotientFieldBorelSaturatedDifference,Category.assoc]
  exact saturatedOrbitKernelPairIso_inv_difference (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) (L.quotientFieldBorelProjectiveVector_primitive D m hm K) (L.quotientFieldBorel D m hm K).object (L.quotientFieldBorel D m hm K).inclusion (L.quotientFieldBorelLine_preserved D m hm K) (L.quotientFieldBorelProjectiveOrbit_stabilizer D m hm K) (L.quotientFieldBorelSaturatedOrbitInclusion D m hm K) (L.quotientFieldBorelSaturatedOrbitMap D m hm K) (L.quotientFieldBorelSaturatedOrbitMap_triangle D m hm K)

theorem quotientFieldBorelSaturatedStabilizerGraph_isMonHom : IsMonHom (L.quotientFieldBorelSaturatedStabilizerGraph D m hm K) :=
  saturatedStabilizerGraph_isMonHom (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) (L.quotientFieldBorelProjectiveVector_primitive D m hm K) (L.quotientFieldBorel D m hm K).object (L.quotientFieldBorel D m hm K).inclusion (L.quotientFieldBorelLine_preserved D m hm K)

theorem quotientFieldBorelSaturatedStabilizerGraph_mul {X : Over (NaiveOrthogonal.Base (A := K))} (h t : X ⟶ (L.quotientFieldBorel D m hm K).object) :
    (h*t) ≫ (L.quotientFieldBorelSaturatedStabilizerGraph D m hm K) = (h ≫ (L.quotientFieldBorelSaturatedStabilizerGraph D m hm K)) * (t ≫ (L.quotientFieldBorelSaturatedStabilizerGraph D m hm K)) :=
  saturatedStabilizerGraph_mul (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) (L.quotientFieldBorelProjectiveVector_primitive D m hm K) (L.quotientFieldBorel D m hm K).object (L.quotientFieldBorel D m hm K).inclusion (L.quotientFieldBorelLine_preserved D m hm K) h t

theorem quotientFieldBorelSaturatedStabilizerGraph_one {X : Over (NaiveOrthogonal.Base (A := K))} :
    (1 : X ⟶ (L.quotientFieldBorel D m hm K).object) ≫ (L.quotientFieldBorelSaturatedStabilizerGraph D m hm K) = 1 :=
  saturatedStabilizerGraph_one (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) (L.quotientFieldBorelProjectiveVector_primitive D m hm K) (L.quotientFieldBorel D m hm K).object (L.quotientFieldBorel D m hm K).inclusion (L.quotientFieldBorelLine_preserved D m hm K)

theorem quotientFieldBorelSaturatedStabilizerGraph_inv {X : Over (NaiveOrthogonal.Base (A := K))} (h : X ⟶ (L.quotientFieldBorel D m hm K).object) :
    h⁻¹ ≫ (L.quotientFieldBorelSaturatedStabilizerGraph D m hm K) = (h ≫ (L.quotientFieldBorelSaturatedStabilizerGraph D m hm K))⁻¹ :=
  saturatedStabilizerGraph_inv (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) (L.quotientFieldBorelProjectiveVector_primitive D m hm K) (L.quotientFieldBorel D m hm K).object (L.quotientFieldBorel D m hm K).inclusion (L.quotientFieldBorelLine_preserved D m hm K) h

theorem quotientFieldBorelSaturatedRight_one {X : Over (NaiveOrthogonal.Base (A := K))} (g : X ⟶ (Unitriangular.glObject K 1 ⊗ ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)))) :
    lift g (1 : X ⟶ (L.quotientFieldBorel D m hm K).object) ≫ (L.quotientFieldBorelSaturatedRight D m hm K) = g :=
  saturatedOrbitRight_one (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) (L.quotientFieldBorelProjectiveVector_primitive D m hm K) (L.quotientFieldBorel D m hm K).object (L.quotientFieldBorel D m hm K).inclusion (L.quotientFieldBorelLine_preserved D m hm K) g

theorem quotientFieldBorelSaturatedRight_mul {X : Over (NaiveOrthogonal.Base (A := K))} (g : X ⟶ (Unitriangular.glObject K 1 ⊗ ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)))) (h t : X ⟶ (L.quotientFieldBorel D m hm K).object) :
    lift (lift g h ≫ (L.quotientFieldBorelSaturatedRight D m hm K)) t ≫ (L.quotientFieldBorelSaturatedRight D m hm K) = lift g (h*t) ≫ (L.quotientFieldBorelSaturatedRight D m hm K) :=
  saturatedOrbitRight_mul (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) (L.quotientFieldBorelProjectiveVector_primitive D m hm K) (L.quotientFieldBorel D m hm K).object (L.quotientFieldBorel D m hm K).inclusion (L.quotientFieldBorelLine_preserved D m hm K) g h t

theorem quotientFieldBorelSaturatedRight_inverse {X : Over (NaiveOrthogonal.Base (A := K))} (g : X ⟶ (Unitriangular.glObject K 1 ⊗ ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)))) (h : X ⟶ (L.quotientFieldBorel D m hm K).object) :
    lift (lift g h ≫ (L.quotientFieldBorelSaturatedRight D m hm K)) h⁻¹ ≫ (L.quotientFieldBorelSaturatedRight D m hm K) = g ∧
    lift (lift g h⁻¹ ≫ (L.quotientFieldBorelSaturatedRight D m hm K)) h ≫ (L.quotientFieldBorelSaturatedRight D m hm K) = g :=
  saturatedOrbitRight_inverse (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) (L.quotientFieldBorelProjectiveVector_primitive D m hm K) (L.quotientFieldBorel D m hm K).object (L.quotientFieldBorel D m hm K).inclusion (L.quotientFieldBorelLine_preserved D m hm K) g h

theorem quotientFieldBorelSaturatedOrbitMap_fppf_pair :
    Flat (L.quotientFieldBorelSaturatedOrbitMap D m hm K).left ∧ Surjective (L.quotientFieldBorelSaturatedOrbitMap D m hm K).left ∧ LocallyOfFinitePresentation (L.quotientFieldBorelSaturatedOrbitMap D m hm K).left ∧
      Nonempty ((Unitriangular.glObject K 1 ⊗ ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm))) ⊗ (L.quotientFieldBorel D m hm K).object ≅ pullback (L.quotientFieldBorelSaturatedOrbitMap D m hm K) (L.quotientFieldBorelSaturatedOrbitMap D m hm K)) := by
  obtain ⟨hf,hs,hp⟩ := L.quotientFieldBorelSaturatedOrbitMap_fppf D m hm K
  exact ⟨hf,hs,hp,⟨(L.quotientFieldBorelSaturatedKernelPairIso D m hm K)⟩⟩

end LocalDensityMass.BasedLattice
