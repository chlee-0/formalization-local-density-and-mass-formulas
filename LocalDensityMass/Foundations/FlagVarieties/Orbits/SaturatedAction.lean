import LocalDensityMass.Foundations.FlagVarieties.Orbits.SaturatedOpen
import LocalDensityMass.Foundations.Representations.ProjectiveSaturatedOrbitAction

/-! Whole regular action on the same locally closed saturated orbit.
Product geometry and all-point containment are internally derived. -/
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
local instance saturatedJointCentralQGroup : GrpObj (L.identityRightInvariantObject D m hm) :=
  L.identityRightInvariantGroup D m hm
local instance saturatedJointCentralQAffine : IsAffine (L.identityRightInvariantObject D m hm).left :=
  (L.identityRightInvariantObject_geometry D m hm).1
local instance saturatedJointCentralQFT : LocallyOfFiniteType (L.identityRightInvariantObject D m hm).hom :=
  (L.identityRightInvariantObject_geometry D m hm).2

variable (K : Type u) [Field K] [Algebra κ K]
local instance saturatedJointFieldQGroup : GrpObj
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)) := Functor.grpObjObj
local instance saturatedJointFieldQAffine : IsAffine
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)).left :=
  (GeometricComponentModel.field_geometry (K := K) _).1
local instance saturatedJointFieldQFT : LocallyOfFiniteType
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)).hom :=
  (GeometricComponentModel.field_geometry (K := K) _).2

open RepresentationProjectiveCharts

variable [IsAlgClosed K]
local instance saturatedJointGLGroup : GrpObj (Unitriangular.glObject K 1) := NaiveOrthogonal.groupObject 0
local instance saturatedJointProductReduced : IsReduced (Unitriangular.glObject K 1 ⊗ ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm))).left :=
  L.quotientFieldBorelSaturatedSource_reduced D m hm K

local instance saturatedJointFieldSmooth : Smooth ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)).hom := by
  letI : Smooth (L.identityRightInvariantObject D m hm).hom := L.identityRightInvariantObject_smooth D m hm
  change Smooth (pullback.snd _ _)
  infer_instance

theorem quotientFieldBorelSaturatedAction_source_geometry :
    IsReduced ((Unitriangular.glObject K 1 ⊗ ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm))) ⊗ (L.quotientFieldBorelSaturatedOrbit D m hm K)).left ∧ LocallyOfFiniteType ((Unitriangular.glObject K 1 ⊗ ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm))) ⊗ (L.quotientFieldBorelSaturatedOrbit D m hm K)).hom :=
  saturatedOrbitAction_source_geometry (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) (L.quotientFieldBorelSaturatedOrbitOpen D m hm K)

def quotientFieldBorelSaturatedAmbientAction : (Unitriangular.glObject K 1 ⊗ ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm))) ⊗ (L.quotientFieldBorelSaturatedOrbit D m hm K) ⟶ (L.quotientFieldBorelCone D m hm K) :=
  saturatedOrbitAmbientAction (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) (L.quotientFieldBorelSaturatedOrbitOpen D m hm K)

def quotientFieldBorelSaturatedAction : (Unitriangular.glObject K 1 ⊗ ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm))) ⊗ (L.quotientFieldBorelSaturatedOrbit D m hm K) ⟶ (L.quotientFieldBorelSaturatedOrbit D m hm K) :=
  saturatedOrbitAction (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) (L.quotientFieldBorelSaturatedOrbitOpen D m hm K) rfl

theorem quotientFieldBorelSaturatedAction_inclusion :
    L.quotientFieldBorelSaturatedAction D m hm K ≫ L.quotientFieldBorelSaturatedOrbitInclusion D m hm K = L.quotientFieldBorelSaturatedAmbientAction D m hm K :=
  saturatedOrbitAction_inclusion (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) (L.quotientFieldBorelSaturatedOrbitOpen D m hm K) rfl

theorem quotientFieldBorelSaturatedAction_on_scheme_tests {T : Scheme.{u}}
    (p : T ⟶ ((Unitriangular.glObject K 1 ⊗ ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm))) ⊗ (L.quotientFieldBorelSaturatedOrbit D m hm K)).left) :
    (p ≫ (L.quotientFieldBorelSaturatedAction D m hm K).left) ≫ (L.quotientFieldBorelSaturatedOrbitInclusion D m hm K).left = p ≫ (L.quotientFieldBorelSaturatedAmbientAction D m hm K).left :=
  saturatedOrbitAction_on_scheme_tests (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) (L.quotientFieldBorelSaturatedOrbitOpen D m hm K) rfl p

theorem quotientFieldBorelSaturatedAction_on_tests {X : Over (NaiveOrthogonal.Base (A := K))}
    (g : X ⟶ (Unitriangular.glObject K 1 ⊗ ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)))) (q : X ⟶ (L.quotientFieldBorelSaturatedOrbit D m hm K)) :
    (lift g q ≫ L.quotientFieldBorelSaturatedAction D m hm K) ≫ L.quotientFieldBorelSaturatedOrbitInclusion D m hm K =
      lift g (q ≫ L.quotientFieldBorelSaturatedOrbitInclusion D m hm K) ≫ L.quotientFieldBorelSaturatedConeAction D m hm K :=
  saturatedOrbitAction_on_tests (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) (L.quotientFieldBorelSaturatedOrbitOpen D m hm K) rfl g q

theorem quotientFieldBorelSaturatedAction_one {X : Over (NaiveOrthogonal.Base (A := K))}
    (q : X ⟶ (L.quotientFieldBorelSaturatedOrbit D m hm K)) : lift (1 : X ⟶ (Unitriangular.glObject K 1 ⊗ ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)))) q ≫ L.quotientFieldBorelSaturatedAction D m hm K = q :=
  saturatedOrbitAction_one (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) (L.quotientFieldBorelSaturatedOrbitOpen D m hm K) rfl q

theorem quotientFieldBorelSaturatedAction_associative {X : Over (NaiveOrthogonal.Base (A := K))}
    (g h : X ⟶ (Unitriangular.glObject K 1 ⊗ ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)))) (q : X ⟶ (L.quotientFieldBorelSaturatedOrbit D m hm K)) :
    lift (g*h) q ≫ L.quotientFieldBorelSaturatedAction D m hm K =
      lift g (lift h q ≫ L.quotientFieldBorelSaturatedAction D m hm K) ≫ L.quotientFieldBorelSaturatedAction D m hm K :=
  saturatedOrbitAction_associative (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) (L.quotientFieldBorelSaturatedOrbitOpen D m hm K) rfl g h q

theorem quotientFieldBorelSaturatedAction_inverse {X : Over (NaiveOrthogonal.Base (A := K))}
    (g : X ⟶ (Unitriangular.glObject K 1 ⊗ ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)))) (q : X ⟶ (L.quotientFieldBorelSaturatedOrbit D m hm K)) :
    lift g (lift g⁻¹ q ≫ L.quotientFieldBorelSaturatedAction D m hm K) ≫ L.quotientFieldBorelSaturatedAction D m hm K = q ∧
    lift g⁻¹ (lift g q ≫ L.quotientFieldBorelSaturatedAction D m hm K) ≫ L.quotientFieldBorelSaturatedAction D m hm K = q :=
  saturatedOrbitAction_inverse (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) (L.quotientFieldBorelSaturatedOrbitOpen D m hm K) rfl g q

theorem quotientFieldBorelSaturatedAction_unitor :
    ((η[(Unitriangular.glObject K 1 ⊗ ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)))]) ▷ (L.quotientFieldBorelSaturatedOrbit D m hm K)) ≫ L.quotientFieldBorelSaturatedAction D m hm K = (λ_ (L.quotientFieldBorelSaturatedOrbit D m hm K)).hom :=
  saturatedOrbitAction_unitor (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) (L.quotientFieldBorelSaturatedOrbitOpen D m hm K) rfl

theorem quotientFieldBorelSaturatedAction_associator :
    (μ[(Unitriangular.glObject K 1 ⊗ ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)))] ▷ (L.quotientFieldBorelSaturatedOrbit D m hm K)) ≫ L.quotientFieldBorelSaturatedAction D m hm K =
      (α_ (Unitriangular.glObject K 1 ⊗ ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm))) (Unitriangular.glObject K 1 ⊗ ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm))) (L.quotientFieldBorelSaturatedOrbit D m hm K)).hom ≫ ((Unitriangular.glObject K 1 ⊗ ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm))) ◁ L.quotientFieldBorelSaturatedAction D m hm K) ≫ L.quotientFieldBorelSaturatedAction D m hm K :=
  saturatedOrbitAction_associator (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) (L.quotientFieldBorelSaturatedOrbitOpen D m hm K) rfl


theorem quotientFieldBorelSaturatedAction_equivariant {X : Over (NaiveOrthogonal.Base (A := K))}
    (g h : X ⟶ (Unitriangular.glObject K 1 ⊗ ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)))) :
    lift g (h ≫ (L.quotientFieldBorelSaturatedOrbitMap D m hm K)) ≫ L.quotientFieldBorelSaturatedAction D m hm K = (g*h) ≫ (L.quotientFieldBorelSaturatedOrbitMap D m hm K) :=
  saturatedOrbitAction_equivariant (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) (L.quotientFieldBorelSaturatedOrbitOpen D m hm K) rfl (L.quotientFieldBorelSaturatedOrbitMap D m hm K) (L.quotientFieldBorelSaturatedOrbitMap_triangle D m hm K) g h

theorem quotientFieldBorelSaturatedAction_equivariant_square :
    lift (fst (Unitriangular.glObject K 1 ⊗ ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm))) (Unitriangular.glObject K 1 ⊗ ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)))) (snd (Unitriangular.glObject K 1 ⊗ ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm))) (Unitriangular.glObject K 1 ⊗ ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm))) ≫ (L.quotientFieldBorelSaturatedOrbitMap D m hm K)) ≫ L.quotientFieldBorelSaturatedAction D m hm K = μ[(Unitriangular.glObject K 1 ⊗ ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)))] ≫ (L.quotientFieldBorelSaturatedOrbitMap D m hm K) :=
  saturatedOrbitAction_equivariant_square (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) (L.quotientFieldBorelSaturatedOrbitOpen D m hm K) rfl (L.quotientFieldBorelSaturatedOrbitMap D m hm K) (L.quotientFieldBorelSaturatedOrbitMap_triangle D m hm K)

def quotientFieldBorelSaturatedOrbitTranslationIso
    (g : 𝟙_ (Over (NaiveOrthogonal.Base (A := K))) ⟶ (Unitriangular.glObject K 1 ⊗ ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)))) : (L.quotientFieldBorelSaturatedOrbit D m hm K) ≅ (L.quotientFieldBorelSaturatedOrbit D m hm K) :=
  saturatedOrbitTranslationIso (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) (L.quotientFieldBorelSaturatedOrbitOpen D m hm K) rfl g

theorem quotientFieldBorelSaturatedOrbitTranslation_inclusion
    (g : 𝟙_ (Over (NaiveOrthogonal.Base (A := K))) ⟶ (Unitriangular.glObject K 1 ⊗ ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)))) :
    (L.quotientFieldBorelSaturatedOrbitTranslationIso D m hm K g).hom ≫ L.quotientFieldBorelSaturatedOrbitInclusion D m hm K =
      L.quotientFieldBorelSaturatedOrbitInclusion D m hm K ≫ (L.quotientFieldBorelSaturatedConeTranslationIso D m hm K g).hom :=
  saturatedOrbitTranslation_inclusion (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) (L.quotientFieldBorelSaturatedOrbitOpen D m hm K) rfl g

def quotientFieldBorelSaturatedOrbitToPunctured : (L.quotientFieldBorelSaturatedOrbit D m hm K) ⟶ (L.quotientFieldBorelPuncturedCone D m hm K) :=
  saturatedOrbitToPunctured (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) (L.quotientFieldBorelSaturatedOrbitOpen D m hm K) rfl (L.quotientFieldBorelProjectiveVector_primitive D m hm K)

theorem quotientFieldBorelSaturatedOrbitToPunctured_inclusion :
    L.quotientFieldBorelSaturatedOrbitToPunctured D m hm K ≫ L.quotientFieldBorelPuncturedConeInclusion D m hm K = L.quotientFieldBorelSaturatedOrbitInclusion D m hm K :=
  saturatedOrbitToPunctured_inclusion (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) (L.quotientFieldBorelSaturatedOrbitOpen D m hm K) rfl (L.quotientFieldBorelProjectiveVector_primitive D m hm K)

theorem quotientFieldBorelSaturatedOrbitMap_punctured_triangle :
    (L.quotientFieldBorelSaturatedOrbitMap D m hm K) ≫ L.quotientFieldBorelSaturatedOrbitToPunctured D m hm K = L.quotientFieldBorelSaturatedPuncturedOrbit D m hm K := by
  letI : Mono (L.quotientFieldBorelPuncturedConeInclusion D m hm K) := by
    change Mono (puncturedConeInclusion (L.quotientFieldBorelLineBasis D m hm K))
    infer_instance
  apply (cancel_mono (L.quotientFieldBorelPuncturedConeInclusion D m hm K)).mp
  rw [Category.assoc,L.quotientFieldBorelSaturatedOrbitToPunctured_inclusion,
    L.quotientFieldBorelSaturatedOrbitMap_triangle]
  exact (L.quotientFieldBorelSaturatedPuncturedOrbit_triangle D m hm K).symm


theorem quotientFieldBorelSaturatedOrbitTranslation_inclusions
    (g : 𝟙_ (Over (NaiveOrthogonal.Base (A := K))) ⟶ (Unitriangular.glObject K 1 ⊗ ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)))) :
    (L.quotientFieldBorelSaturatedOrbitTranslationIso D m hm K g).hom ≫ L.quotientFieldBorelSaturatedOrbitInclusion D m hm K =
      L.quotientFieldBorelSaturatedOrbitInclusion D m hm K ≫ (L.quotientFieldBorelSaturatedConeTranslationIso D m hm K g).hom ∧
    (L.quotientFieldBorelSaturatedOrbitTranslationIso D m hm K g).inv ≫ L.quotientFieldBorelSaturatedOrbitInclusion D m hm K =
      L.quotientFieldBorelSaturatedOrbitInclusion D m hm K ≫ (L.quotientFieldBorelSaturatedConeTranslationIso D m hm K g).inv :=
  saturatedOrbitTranslation_inclusions (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) (L.quotientFieldBorelSaturatedOrbitOpen D m hm K) rfl g

theorem quotientFieldBorelSaturatedOrbit_point_lift
    (q : 𝟙_ (Over (NaiveOrthogonal.Base (A := K))) ⟶ (L.quotientFieldBorelSaturatedOrbit D m hm K)) :
    ∃ g : 𝟙_ (Over (NaiveOrthogonal.Base (A := K))) ⟶ (Unitriangular.glObject K 1 ⊗ ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm))), g ≫ (L.quotientFieldBorelSaturatedOrbitMap D m hm K) = q :=
  saturatedOrbit_point_lift (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) (L.quotientFieldBorelSaturatedOrbitOpen D m hm K) rfl (L.quotientFieldBorelSaturatedOrbitMap D m hm K) (L.quotientFieldBorelSaturatedOrbitMap_triangle D m hm K) q

theorem quotientFieldBorelSaturatedOrbit_points_transitive
    (x y : 𝟙_ (Over (NaiveOrthogonal.Base (A := K))) ⟶ (L.quotientFieldBorelSaturatedOrbit D m hm K)) :
    ∃ g : 𝟙_ (Over (NaiveOrthogonal.Base (A := K))) ⟶ (Unitriangular.glObject K 1 ⊗ ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm))), x ≫ (L.quotientFieldBorelSaturatedOrbitTranslationIso D m hm K g).hom = y :=
  saturatedOrbit_points_transitive (L.quotientFieldBorelLineBasis D m hm K) ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj (L.identityRightInvariantObject D m hm)) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) (L.quotientFieldBorelSaturatedOrbitOpen D m hm K) rfl (L.quotientFieldBorelSaturatedOrbitMap D m hm K) (L.quotientFieldBorelSaturatedOrbitMap_triangle D m hm K) x y

end LocalDensityMass.BasedLattice
