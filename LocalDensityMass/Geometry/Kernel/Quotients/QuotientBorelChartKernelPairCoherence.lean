import LocalDensityMass.Geometry.Kernel.SchemeKernel.ProjectiveChartKernelPairCoherence
import LocalDensityMass.Geometry.Kernel.Quotients.QuotientBorelChartKernelPairOverlap
import LocalDensityMass.Geometry.Kernel.Quotients.QuotientBorelChartKernelPair
import LocalDensityMass.Foundations.FlagVarieties.Charts.DomainOverlap
import LocalDensityMass.Foundations.FlagVarieties.Families.LineCharacter

/-! Coherence on the triple intersection of same source opens.
The Away/Proj and semisimplicity gates are unchanged. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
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
local instance borelChartCoherenceCentralQGroup : GrpObj (L.identityRightInvariantObject D m hm) :=
  L.identityRightInvariantGroup D m hm
local instance borelChartCoherenceCentralQAffine : IsAffine (L.identityRightInvariantObject D m hm).left :=
  (L.identityRightInvariantObject_geometry D m hm).1
local instance borelChartCoherenceCentralQFT : LocallyOfFiniteType (L.identityRightInvariantObject D m hm).hom :=
  (L.identityRightInvariantObject_geometry D m hm).2

variable (K : Type u) [Field K] [Algebra κ K]
local instance borelChartCoherenceFieldQGroup : GrpObj
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)) := Functor.grpObjObj
local instance borelChartCoherenceFieldQAffine : IsAffine
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)).left :=
  (GeometricComponentModel.field_geometry (K := K) _).1
local instance borelChartCoherenceFieldQFT : LocallyOfFiniteType
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)).hom :=
  (GeometricComponentModel.field_geometry (K := K) _).2

variable [IsAlgClosed K]





local instance borelChartCoherenceInclusionMono : Mono (L.quotientFieldBorel D m hm K).inclusion := by
  constructor
  intro X p q h
  apply Over.OverMorphism.ext
  exact (cancel_mono (L.quotientFieldBorel D m hm K).inclusion.left).mp
    (congrArg (fun f => f.left) h)

/-- Old source pair intersection with the third source open. -/
abbrev quotientFieldBorelTripleSource (i j l : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :=
  RepresentationProjectiveCharts.orbitTripleSource _ _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j l

/-- Whole old chart restricted to the common source. -/
def quotientFieldBorelTripleChart (i j l : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) (s : Fin 3) :=
  RepresentationProjectiveCharts.orbitTripleChart _ _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j l s

/-- Canonical homOfLE to any of the old source overlaps. -/
def quotientFieldBorelTriplePairRestriction (i j l : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) (s t : Fin 3) :=
  RepresentationProjectiveCharts.orbitTriplePairRestriction _ _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j l s t

/-- Same Borel regular right translation on the common source. -/
def quotientFieldBorelTripleRightAction (i j l : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :=
  RepresentationProjectiveCharts.orbitTripleRightAction _ _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) _ _ (L.quotientFieldBorelProjectiveVector_primitive D m hm K) (L.quotientFieldBorelProjectiveOrbit_stabilizer D m hm K) i j l

/-- Common-source times same Borel is the whole restricted-chart kernel pair. -/
def quotientFieldBorelTripleKernelIso (i j l : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) (s : Fin 3) :=
  RepresentationProjectiveCharts.orbitTripleKernelIso _ _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) _ _ (L.quotientFieldBorelProjectiveVector_primitive D m hm K) (L.quotientFieldBorelProjectiveOrbit_stabilizer D m hm K) i j l s

/-- Whole chart change through the same common-source times Borel. -/
def quotientFieldBorelTripleKernelTransition (i j l : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) (s t : Fin 3) :=
  RepresentationProjectiveCharts.orbitTripleKernelTransition _ _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) _ _ (L.quotientFieldBorelProjectiveVector_primitive D m hm K) (L.quotientFieldBorelProjectiveOrbit_stabilizer D m hm K) i j l s t

/-- Both canonical projections, with the right translation. -/
theorem quotientFieldBorelTripleKernelIso_projections (i j l : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) (s : Fin 3) :
    (L.quotientFieldBorelTripleKernelIso D m hm K i j l s).hom ≫ pullback.fst _ _ = fst _ _ ∧
    (L.quotientFieldBorelTripleKernelIso D m hm K i j l s).hom ≫ pullback.snd _ _ = L.quotientFieldBorelTripleRightAction D m hm K i j l  :=
  RepresentationProjectiveCharts.orbitTripleKernelIso_projections _ _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) _ _ (L.quotientFieldBorelProjectiveVector_primitive D m hm K) (L.quotientFieldBorelProjectiveOrbit_stabilizer D m hm K) i j l s

/-- The inverse subgroup coordinate retains the same inverse difference. -/
theorem quotientFieldBorelTripleKernelIso_difference (i j l : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) (s : Fin 3) :
    (L.quotientFieldBorelTripleKernelIso D m hm K i j l s).inv ≫ (snd _ _ ≫ (L.quotientFieldBorel D m hm K).inclusion) =
      (pullback.fst (L.quotientFieldBorelTripleChart D m hm K i j l s) (L.quotientFieldBorelTripleChart D m hm K i j l s) ≫ RepresentationProjectiveCharts.orbitTripleInclusion _ _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j l)⁻¹ *
      (pullback.snd (L.quotientFieldBorelTripleChart D m hm K i j l s) (L.quotientFieldBorelTripleChart D m hm K i j l s) ≫ RepresentationProjectiveCharts.orbitTripleInclusion _ _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j l) :=
  RepresentationProjectiveCharts.orbitTripleKernelIso_difference _ _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) _ _ (L.quotientFieldBorelProjectiveVector_primitive D m hm K) (L.quotientFieldBorelProjectiveOrbit_stabilizer D m hm K) i j l s

/-- Both canonical projections are preserved by chart change. -/
theorem quotientFieldBorelTripleKernelTransition_projections (i j l : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) (s t : Fin 3) :
    (L.quotientFieldBorelTripleKernelTransition D m hm K i j l s t).hom ≫ pullback.fst _ _ = pullback.fst _ _ ∧
    (L.quotientFieldBorelTripleKernelTransition D m hm K i j l s t).hom ≫ pullback.snd _ _ = pullback.snd _ _ :=
  RepresentationProjectiveCharts.orbitTripleKernelTransition_projections _ _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) _ _ (L.quotientFieldBorelProjectiveVector_primitive D m hm K) (L.quotientFieldBorelProjectiveOrbit_stabilizer D m hm K) i j l s t

/-- The whole inverse pair, including the Borel difference, is chart independent. -/
theorem quotientFieldBorelTripleKernelTransition_inverse (i j l : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) (s t : Fin 3) :
    (L.quotientFieldBorelTripleKernelTransition D m hm K i j l s t).hom ≫ (L.quotientFieldBorelTripleKernelIso D m hm K i j l t).inv = (L.quotientFieldBorelTripleKernelIso D m hm K i j l s).inv :=
  RepresentationProjectiveCharts.orbitTripleKernelTransition_inverse _ _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) _ _ (L.quotientFieldBorelProjectiveVector_primitive D m hm K) (L.quotientFieldBorelProjectiveOrbit_stabilizer D m hm K) i j l s t

/-- Identity chart change, including repeated coordinate indices. -/
theorem quotientFieldBorelTripleKernelTransition_id (i j l : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) (s : Fin 3) :
    (L.quotientFieldBorelTripleKernelTransition D m hm K i j l s s).hom = 𝟙 _ :=
  RepresentationProjectiveCharts.orbitTripleKernelTransition_id _ _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) _ _ (L.quotientFieldBorelProjectiveVector_primitive D m hm K) (L.quotientFieldBorelProjectiveOrbit_stabilizer D m hm K) i j l s

/-- Composition of the three chart changes is exactly the direct change. -/
theorem quotientFieldBorelTripleKernelTransition_cocycle (i j l : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) (s t w : Fin 3) :
    (L.quotientFieldBorelTripleKernelTransition D m hm K i j l s t).hom ≫ (L.quotientFieldBorelTripleKernelTransition D m hm K i j l t w).hom =
      (L.quotientFieldBorelTripleKernelTransition D m hm K i j l s w).hom := by
  apply pullback.hom_ext
  · rw [Category.assoc,
      (L.quotientFieldBorelTripleKernelTransition_projections D m hm K i j l t w).1,
      (L.quotientFieldBorelTripleKernelTransition_projections D m hm K i j l s t).1,
      (L.quotientFieldBorelTripleKernelTransition_projections D m hm K i j l s w).1]
  · rw [Category.assoc,
      (L.quotientFieldBorelTripleKernelTransition_projections D m hm K i j l t w).2,
      (L.quotientFieldBorelTripleKernelTransition_projections D m hm K i j l s t).2,
      (L.quotientFieldBorelTripleKernelTransition_projections D m hm K i j l s w).2]

/-- Both old target localization inclusions and whole old transition on the common source. -/
theorem quotientFieldBorelTripleChart_old_transition (i j l : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) (s t : Fin 3) :
    (L.quotientFieldBorelTripleChart D m hm K i j l s).left =
      (L.quotientFieldBorelTriplePairRestriction D m hm K i j l s t).left ≫
      L.quotientFieldBorelSourcePairLeftChart D m hm K (RepresentationProjectiveCharts.orbitTripleIndex i j l s) (RepresentationProjectiveCharts.orbitTripleIndex i j l t) ≫
      (RepresentationProjectiveCharts.localizationInclusion (k := K)
        (RepresentationProjectiveCharts.coordinate (k := K) (RepresentationProjectiveCharts.orbitTripleIndex i j l s) (RepresentationProjectiveCharts.orbitTripleIndex i j l t))).left ∧
    (L.quotientFieldBorelTripleChart D m hm K i j l t).left =
      (L.quotientFieldBorelTriplePairRestriction D m hm K i j l s t).left ≫
      L.quotientFieldBorelSourcePairRightChart D m hm K (RepresentationProjectiveCharts.orbitTripleIndex i j l s) (RepresentationProjectiveCharts.orbitTripleIndex i j l t) ≫
      (RepresentationProjectiveCharts.localizationInclusion (k := K)
        (RepresentationProjectiveCharts.coordinate (k := K) (RepresentationProjectiveCharts.orbitTripleIndex i j l t) (RepresentationProjectiveCharts.orbitTripleIndex i j l s))).left ∧
    (L.quotientFieldBorelTriplePairRestriction D m hm K i j l s t).left ≫
      L.quotientFieldBorelSourcePairLeftChart D m hm K (RepresentationProjectiveCharts.orbitTripleIndex i j l s) (RepresentationProjectiveCharts.orbitTripleIndex i j l t) ≫
      (L.quotientFieldBorelOverlapIso D m hm K (RepresentationProjectiveCharts.orbitTripleIndex i j l s) (RepresentationProjectiveCharts.orbitTripleIndex i j l t)).hom.left =
    (L.quotientFieldBorelTriplePairRestriction D m hm K i j l s t).left ≫
      L.quotientFieldBorelSourcePairRightChart D m hm K (RepresentationProjectiveCharts.orbitTripleIndex i j l s) (RepresentationProjectiveCharts.orbitTripleIndex i j l t) :=
  RepresentationProjectiveCharts.orbitTripleChart_old_transition _ _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j l s t

/-- Pullback.lift into the old left pair kernel pair; unit derived internally. -/
def quotientFieldBorelTripleKernelPairLeftRestriction (i j l : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) (s t : Fin 3) :=
  RepresentationProjectiveCharts.orbitTripleKernelPairRestriction _ _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j l s t s (RepresentationProjectiveCharts.orbitOverlap_left_unit _ (L.quotientFieldBorelLineBasis D m hm K) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) (RepresentationProjectiveCharts.orbitTripleIndex i j l s) (RepresentationProjectiveCharts.orbitTripleIndex i j l t))

/-- Pullback.lift into the old right pair kernel pair; unit derived internally. -/
def quotientFieldBorelTripleKernelPairRightRestriction (i j l : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) (s t : Fin 3) :=
  RepresentationProjectiveCharts.orbitTripleKernelPairRestriction _ _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j l s t t (RepresentationProjectiveCharts.orbitOverlap_right_unit _ (L.quotientFieldBorelLineBasis D m hm K) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) (RepresentationProjectiveCharts.orbitTripleIndex i j l s) (RepresentationProjectiveCharts.orbitTripleIndex i j l t))

/-- Both entire forward squares with the previous pair comparisons. -/
theorem quotientFieldBorelTripleKernel_pair_squares (i j l : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) (s t : Fin 3) :
    (L.quotientFieldBorelTriplePairRestriction D m hm K i j l s t ⊗ₘ 𝟙 (L.quotientFieldBorel D m hm K).object) ≫ (L.quotientFieldBorelPairKernelLeftIso D m hm K (RepresentationProjectiveCharts.orbitTripleIndex i j l s) (RepresentationProjectiveCharts.orbitTripleIndex i j l t)).hom =
      (L.quotientFieldBorelTripleKernelIso D m hm K i j l s).hom ≫ L.quotientFieldBorelTripleKernelPairLeftRestriction D m hm K i j l s t ∧
    (L.quotientFieldBorelTriplePairRestriction D m hm K i j l s t ⊗ₘ 𝟙 (L.quotientFieldBorel D m hm K).object) ≫ (L.quotientFieldBorelPairKernelRightIso D m hm K (RepresentationProjectiveCharts.orbitTripleIndex i j l s) (RepresentationProjectiveCharts.orbitTripleIndex i j l t)).hom =
      (L.quotientFieldBorelTripleKernelIso D m hm K i j l t).hom ≫ L.quotientFieldBorelTripleKernelPairRightRestriction D m hm K i j l s t :=
  And.intro (RepresentationProjectiveCharts.orbitTripleKernel_pair_square _ _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) _ _ (L.quotientFieldBorelProjectiveVector_primitive D m hm K) (L.quotientFieldBorelProjectiveOrbit_stabilizer D m hm K) i j l s t s (RepresentationProjectiveCharts.orbitOverlap_left_unit _ (L.quotientFieldBorelLineBasis D m hm K) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) (RepresentationProjectiveCharts.orbitTripleIndex i j l s) (RepresentationProjectiveCharts.orbitTripleIndex i j l t)))
    (RepresentationProjectiveCharts.orbitTripleKernel_pair_square _ _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) _ _ (L.quotientFieldBorelProjectiveVector_primitive D m hm K) (L.quotientFieldBorelProjectiveOrbit_stabilizer D m hm K) i j l s t t (RepresentationProjectiveCharts.orbitOverlap_right_unit _ (L.quotientFieldBorelLineBasis D m hm K) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) (RepresentationProjectiveCharts.orbitTripleIndex i j l s) (RepresentationProjectiveCharts.orbitTripleIndex i j l t)))

/-- Both entire inverse squares with the previous pair comparisons. -/
theorem quotientFieldBorelTripleKernel_pair_inverse_squares (i j l : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) (s t : Fin 3) :
    L.quotientFieldBorelTripleKernelPairLeftRestriction D m hm K i j l s t ≫ (L.quotientFieldBorelPairKernelLeftIso D m hm K (RepresentationProjectiveCharts.orbitTripleIndex i j l s) (RepresentationProjectiveCharts.orbitTripleIndex i j l t)).inv =
      (L.quotientFieldBorelTripleKernelIso D m hm K i j l s).inv ≫ (L.quotientFieldBorelTriplePairRestriction D m hm K i j l s t ⊗ₘ 𝟙 (L.quotientFieldBorel D m hm K).object) ∧
    L.quotientFieldBorelTripleKernelPairRightRestriction D m hm K i j l s t ≫ (L.quotientFieldBorelPairKernelRightIso D m hm K (RepresentationProjectiveCharts.orbitTripleIndex i j l s) (RepresentationProjectiveCharts.orbitTripleIndex i j l t)).inv =
      (L.quotientFieldBorelTripleKernelIso D m hm K i j l t).inv ≫ (L.quotientFieldBorelTriplePairRestriction D m hm K i j l s t ⊗ₘ 𝟙 (L.quotientFieldBorel D m hm K).object) :=
  And.intro (RepresentationProjectiveCharts.orbitTripleKernel_pair_square_inverse _ _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) _ _ (L.quotientFieldBorelProjectiveVector_primitive D m hm K) (L.quotientFieldBorelProjectiveOrbit_stabilizer D m hm K) i j l s t s (RepresentationProjectiveCharts.orbitOverlap_left_unit _ (L.quotientFieldBorelLineBasis D m hm K) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) (RepresentationProjectiveCharts.orbitTripleIndex i j l s) (RepresentationProjectiveCharts.orbitTripleIndex i j l t)))
    (RepresentationProjectiveCharts.orbitTripleKernel_pair_square_inverse _ _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) _ _ (L.quotientFieldBorelProjectiveVector_primitive D m hm K) (L.quotientFieldBorelProjectiveOrbit_stabilizer D m hm K) i j l s t t (RepresentationProjectiveCharts.orbitOverlap_right_unit _ (L.quotientFieldBorelLineBasis D m hm K) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) (RepresentationProjectiveCharts.orbitTripleIndex i j l s) (RepresentationProjectiveCharts.orbitTripleIndex i j l t)))

/-- Both projection equations for both old pair kernel restrictions. -/
theorem quotientFieldBorelTripleKernelPairRestriction_projections
    (i j l : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) (s t : Fin 3) :
    L.quotientFieldBorelTripleKernelPairLeftRestriction D m hm K i j l s t ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ L.quotientFieldBorelTriplePairRestriction D m hm K i j l s t ∧
    L.quotientFieldBorelTripleKernelPairLeftRestriction D m hm K i j l s t ≫ pullback.snd _ _ =
      pullback.snd _ _ ≫ L.quotientFieldBorelTriplePairRestriction D m hm K i j l s t ∧
    L.quotientFieldBorelTripleKernelPairRightRestriction D m hm K i j l s t ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ L.quotientFieldBorelTriplePairRestriction D m hm K i j l s t ∧
    L.quotientFieldBorelTripleKernelPairRightRestriction D m hm K i j l s t ≫ pullback.snd _ _ =
      pullback.snd _ _ ≫ L.quotientFieldBorelTriplePairRestriction D m hm K i j l s t :=
  ⟨RepresentationProjectiveCharts.orbitTripleKernelPairRestriction_fst _ _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j l s t s (RepresentationProjectiveCharts.orbitOverlap_left_unit _ (L.quotientFieldBorelLineBasis D m hm K) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) (RepresentationProjectiveCharts.orbitTripleIndex i j l s) (RepresentationProjectiveCharts.orbitTripleIndex i j l t)),
    RepresentationProjectiveCharts.orbitTripleKernelPairRestriction_snd _ _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j l s t s (RepresentationProjectiveCharts.orbitOverlap_left_unit _ (L.quotientFieldBorelLineBasis D m hm K) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) (RepresentationProjectiveCharts.orbitTripleIndex i j l s) (RepresentationProjectiveCharts.orbitTripleIndex i j l t)),
    RepresentationProjectiveCharts.orbitTripleKernelPairRestriction_fst _ _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j l s t t (RepresentationProjectiveCharts.orbitOverlap_right_unit _ (L.quotientFieldBorelLineBasis D m hm K) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) (RepresentationProjectiveCharts.orbitTripleIndex i j l s) (RepresentationProjectiveCharts.orbitTripleIndex i j l t)),
    RepresentationProjectiveCharts.orbitTripleKernelPairRestriction_snd _ _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j l s t t (RepresentationProjectiveCharts.orbitOverlap_right_unit _ (L.quotientFieldBorelLineBasis D m hm K) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) (RepresentationProjectiveCharts.orbitTripleIndex i j l s) (RepresentationProjectiveCharts.orbitTripleIndex i j l t))⟩

/-- Exact whole equation K_st ≫ R_right = R_left ≫ K_old on the common source.
This transparent proof definition infers its proposition from the complete generic specialization to avoid costly
conversion of the Borel package. Its complete type is audited explicitly. -/
def quotientFieldBorelTripleKernelTransitionRestrict (i j l : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) (s t : Fin 3) :=
  RepresentationProjectiveCharts.orbitTripleKernelTransition_restrict _ _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) _ _ (L.quotientFieldBorelProjectiveVector_primitive D m hm K) (L.quotientFieldBorelProjectiveOrbit_stabilizer D m hm K) i j l s t

end LocalDensityMass.BasedLattice
