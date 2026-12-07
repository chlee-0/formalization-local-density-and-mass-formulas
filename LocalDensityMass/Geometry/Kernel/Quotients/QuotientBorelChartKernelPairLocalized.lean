import LocalDensityMass.Geometry.Kernel.SchemeKernel.ProjectiveChartKernelPairLocalized
import LocalDensityMass.Geometry.Kernel.Quotients.QuotientBorelChartKernelPairCoherence
import LocalDensityMass.Foundations.FlagVarieties.Charts.DomainOverlap
import LocalDensityMass.Foundations.FlagVarieties.Families.LineCharacter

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
local instance borelChartLocalizedCentralQGroup : GrpObj (L.identityRightInvariantObject D m hm) :=
  L.identityRightInvariantGroup D m hm
local instance borelChartLocalizedCentralQAffine : IsAffine (L.identityRightInvariantObject D m hm).left :=
  (L.identityRightInvariantObject_geometry D m hm).1
local instance borelChartLocalizedCentralQFT : LocallyOfFiniteType (L.identityRightInvariantObject D m hm).hom :=
  (L.identityRightInvariantObject_geometry D m hm).2

variable (K : Type u) [Field K] [Algebra κ K]
local instance borelChartLocalizedFieldQGroup : GrpObj
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)) := Functor.grpObjObj
local instance borelChartLocalizedFieldQAffine : IsAffine
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)).left :=
  (GeometricComponentModel.field_geometry (K := K) _).1
local instance borelChartLocalizedFieldQFT : LocallyOfFiniteType
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)).hom :=
  (GeometricComponentModel.field_geometry (K := K) _).2

variable [IsAlgClosed K]





local instance borelChartLocalizedInclusionMono : Mono (L.quotientFieldBorel D m hm K).inclusion := by
  constructor
  intro X p q h
  apply Over.OverMorphism.ext
  exact (cancel_mono (L.quotientFieldBorel D m hm K).inclusion.left).mp
    (congrArg (fun f => f.left) h)


open RepresentationProjectiveCharts

def quotientFieldBorelPairLocalizedChart (i j : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :=
  orbitPairLocalizedChart (L.quotientFieldBorelLineBasis D m hm K) _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j

def quotientFieldBorelPairLocalizedOppositeChart (i j : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :=
  orbitPairLocalizedOppositeChart (L.quotientFieldBorelLineBasis D m hm K) _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j

theorem quotientFieldBorelPairLocalizedChart_old (i j : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :
    (orbitPairLocalizedChart (L.quotientFieldBorelLineBasis D m hm K) _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j).left = orbitSourcePairChart _ (L.quotientFieldBorelLineBasis D m hm K) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j ∧
    (orbitPairLocalizedOppositeChart (L.quotientFieldBorelLineBasis D m hm K) _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j).left = orbitSourcePairOppositeChart _ (L.quotientFieldBorelLineBasis D m hm K) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j:=
  orbitPairLocalizedChart_old (L.quotientFieldBorelLineBasis D m hm K) _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j

theorem quotientFieldBorelPairLocalizedChart_factors (i j : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :
    orbitPairLocalizedChart (L.quotientFieldBorelLineBasis D m hm K) _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j ≫ localizationInclusion (k := K) (coordinate (k := K) i j) =
      orbitPairChart (L.quotientFieldBorelLineBasis D m hm K) _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j i (orbitOverlap_left_unit _ (L.quotientFieldBorelLineBasis D m hm K) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j) ∧
    orbitPairLocalizedOppositeChart (L.quotientFieldBorelLineBasis D m hm K) _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j ≫ localizationInclusion (k := K) (coordinate (k := K) j i) =
      orbitPairChart (L.quotientFieldBorelLineBasis D m hm K) _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j j (orbitOverlap_right_unit _ (L.quotientFieldBorelLineBasis D m hm K) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j):=
  orbitPairLocalizedChart_factors (L.quotientFieldBorelLineBasis D m hm K) _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j

def quotientFieldBorelPairLocalizedComparison (i j : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :=
  orbitPairLocalizedComparison (L.quotientFieldBorelLineBasis D m hm K) _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j

def quotientFieldBorelPairLocalizedOppositeComparison (i j : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :=
  orbitPairLocalizedOppositeComparison (L.quotientFieldBorelLineBasis D m hm K) _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j

theorem quotientFieldBorelPairLocalizedComparison_projections (i j : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :
    (orbitPairLocalizedComparison (L.quotientFieldBorelLineBasis D m hm K) _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j).hom ≫ pullback.fst _ _ = pullback.fst _ _ ∧
    (orbitPairLocalizedComparison (L.quotientFieldBorelLineBasis D m hm K) _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j).hom ≫ pullback.snd _ _ = pullback.snd _ _ ∧
    (orbitPairLocalizedComparison (L.quotientFieldBorelLineBasis D m hm K) _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j).inv ≫ pullback.fst _ _ = pullback.fst _ _ ∧
    (orbitPairLocalizedComparison (L.quotientFieldBorelLineBasis D m hm K) _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j).inv ≫ pullback.snd _ _ = pullback.snd _ _:=
  orbitPairLocalizedComparison_projections (L.quotientFieldBorelLineBasis D m hm K) _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j

theorem quotientFieldBorelPairLocalizedOppositeComparison_projections (i j : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :
    (orbitPairLocalizedOppositeComparison (L.quotientFieldBorelLineBasis D m hm K) _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j).hom ≫ pullback.fst _ _ = pullback.fst _ _ ∧
    (orbitPairLocalizedOppositeComparison (L.quotientFieldBorelLineBasis D m hm K) _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j).hom ≫ pullback.snd _ _ = pullback.snd _ _ ∧
    (orbitPairLocalizedOppositeComparison (L.quotientFieldBorelLineBasis D m hm K) _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j).inv ≫ pullback.fst _ _ = pullback.fst _ _ ∧
    (orbitPairLocalizedOppositeComparison (L.quotientFieldBorelLineBasis D m hm K) _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j).inv ≫ pullback.snd _ _ = pullback.snd _ _:=
  orbitPairLocalizedOppositeComparison_projections (L.quotientFieldBorelLineBasis D m hm K) _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j

def quotientFieldBorelPairLocalizedTransition (i j : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :=
  orbitPairLocalizedTransition (L.quotientFieldBorelLineBasis D m hm K) _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j

theorem quotientFieldBorelPairLocalizedTransition_projections (i j : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :
    (orbitPairLocalizedTransition (L.quotientFieldBorelLineBasis D m hm K) _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j).hom ≫ pullback.fst _ _ = pullback.fst _ _ ∧
    (orbitPairLocalizedTransition (L.quotientFieldBorelLineBasis D m hm K) _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j).hom ≫ pullback.snd _ _ = pullback.snd _ _:=
  orbitPairLocalizedTransition_projections (L.quotientFieldBorelLineBasis D m hm K) _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j

def quotientFieldBorelTripleLocalizedChart (i j l : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) (s t : Fin 3) :=
  orbitTripleLocalizedChart (L.quotientFieldBorelLineBasis D m hm K) _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j l s t

theorem quotientFieldBorelTripleLocalizedChart_factors (i j l : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) (s t : Fin 3) :
    orbitTripleLocalizedChart (L.quotientFieldBorelLineBasis D m hm K) _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j l s t ≫
      localizationInclusion (k := K) (coordinate (k := K) (orbitTripleIndex i j l s) (orbitTripleIndex i j l t)) =
      orbitTripleChart (L.quotientFieldBorelLineBasis D m hm K) _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j l s:=
  orbitTripleLocalizedChart_factors (L.quotientFieldBorelLineBasis D m hm K) _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j l s t

def quotientFieldBorelTripleLocalizedComparison (i j l : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) (s t : Fin 3) :=
  orbitTripleLocalizedComparison (L.quotientFieldBorelLineBasis D m hm K) _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j l s t

theorem quotientFieldBorelTripleLocalizedComparison_projections (i j l : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) (s t : Fin 3) :
    (orbitTripleLocalizedComparison (L.quotientFieldBorelLineBasis D m hm K) _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j l s t).hom ≫ pullback.fst _ _ = pullback.fst _ _ ∧
    (orbitTripleLocalizedComparison (L.quotientFieldBorelLineBasis D m hm K) _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j l s t).hom ≫ pullback.snd _ _ = pullback.snd _ _ ∧
    (orbitTripleLocalizedComparison (L.quotientFieldBorelLineBasis D m hm K) _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j l s t).inv ≫ pullback.fst _ _ = pullback.fst _ _ ∧
    (orbitTripleLocalizedComparison (L.quotientFieldBorelLineBasis D m hm K) _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j l s t).inv ≫ pullback.snd _ _ = pullback.snd _ _:=
  orbitTripleLocalizedComparison_projections (L.quotientFieldBorelLineBasis D m hm K) _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j l s t

def quotientFieldBorelTripleLocalizedKernelRestriction (i j l : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) (s t : Fin 3) :=
  orbitTripleLocalizedKernelRestriction (L.quotientFieldBorelLineBasis D m hm K) _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j l s t

theorem quotientFieldBorelTripleLocalizedKernelRestriction_projections (i j l : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) (s t : Fin 3) :
    orbitTripleLocalizedKernelRestriction (L.quotientFieldBorelLineBasis D m hm K) _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j l s t ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ orbitTriplePairRestriction (L.quotientFieldBorelLineBasis D m hm K) _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j l s t ∧
    orbitTripleLocalizedKernelRestriction (L.quotientFieldBorelLineBasis D m hm K) _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j l s t ≫ pullback.snd _ _ =
      pullback.snd _ _ ≫ orbitTriplePairRestriction (L.quotientFieldBorelLineBasis D m hm K) _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j l s t:=
  orbitTripleLocalizedKernelRestriction_projections (L.quotientFieldBorelLineBasis D m hm K) _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j l s t

theorem quotientFieldBorelTripleLocalizedComparison_restrict (i j l : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) (s t : Fin 3) :
    orbitTripleLocalizedKernelRestriction (L.quotientFieldBorelLineBasis D m hm K) _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j l s t ≫
      (orbitPairLocalizedComparison (L.quotientFieldBorelLineBasis D m hm K) _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) (orbitTripleIndex i j l s) (orbitTripleIndex i j l t)).hom =
    (orbitTripleLocalizedComparison (L.quotientFieldBorelLineBasis D m hm K) _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j l s t).hom ≫
      orbitTripleKernelPairRestriction (L.quotientFieldBorelLineBasis D m hm K) _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j l s t s (orbitOverlap_left_unit _ (L.quotientFieldBorelLineBasis D m hm K) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) _ _):=
  orbitTripleLocalizedComparison_restrict (L.quotientFieldBorelLineBasis D m hm K) _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j l s t

def quotientFieldBorelPairLocalizedKernelIso (i j : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :=
  orbitPairLocalizedKernelIso (L.quotientFieldBorelLineBasis D m hm K) _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) _ _ (L.quotientFieldBorelProjectiveVector_primitive D m hm K) (L.quotientFieldBorelProjectiveOrbit_stabilizer D m hm K) i j

def quotientFieldBorelPairLocalizedOppositeKernelIso (i j : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :=
  orbitPairLocalizedOppositeKernelIso (L.quotientFieldBorelLineBasis D m hm K) _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) _ _ (L.quotientFieldBorelProjectiveVector_primitive D m hm K) (L.quotientFieldBorelProjectiveOrbit_stabilizer D m hm K) i j

theorem quotientFieldBorelPairLocalizedKernelIso_projections (i j : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :
    (orbitPairLocalizedKernelIso (L.quotientFieldBorelLineBasis D m hm K) _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) _ _ (L.quotientFieldBorelProjectiveVector_primitive D m hm K) (L.quotientFieldBorelProjectiveOrbit_stabilizer D m hm K) i j).hom ≫ pullback.fst _ _ = fst _ _ ∧
    (orbitPairLocalizedKernelIso (L.quotientFieldBorelLineBasis D m hm K) _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) _ _ (L.quotientFieldBorelProjectiveVector_primitive D m hm K) (L.quotientFieldBorelProjectiveOrbit_stabilizer D m hm K) i j).hom ≫ pullback.snd _ _ =
      orbitPairRightAction (L.quotientFieldBorelLineBasis D m hm K) _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) _ _ (L.quotientFieldBorelProjectiveVector_primitive D m hm K) (L.quotientFieldBorelProjectiveOrbit_stabilizer D m hm K) i j:=
  orbitPairLocalizedKernelIso_projections (L.quotientFieldBorelLineBasis D m hm K) _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) _ _ (L.quotientFieldBorelProjectiveVector_primitive D m hm K) (L.quotientFieldBorelProjectiveOrbit_stabilizer D m hm K) i j

theorem quotientFieldBorelPairLocalizedKernel_square (i j : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :
    (orbitPairLocalizedKernelIso (L.quotientFieldBorelLineBasis D m hm K) _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) _ _ (L.quotientFieldBorelProjectiveVector_primitive D m hm K) (L.quotientFieldBorelProjectiveOrbit_stabilizer D m hm K) i j).hom ≫
      (orbitPairLocalizedComparison (L.quotientFieldBorelLineBasis D m hm K) _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j).hom =
      (orbitPairKernelIso (L.quotientFieldBorelLineBasis D m hm K) _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) _ _ (L.quotientFieldBorelProjectiveVector_primitive D m hm K) (L.quotientFieldBorelProjectiveOrbit_stabilizer D m hm K) i j i (orbitOverlap_left_unit _ (L.quotientFieldBorelLineBasis D m hm K) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j)).hom:=
  orbitPairLocalizedKernel_square (L.quotientFieldBorelLineBasis D m hm K) _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) _ _ (L.quotientFieldBorelProjectiveVector_primitive D m hm K) (L.quotientFieldBorelProjectiveOrbit_stabilizer D m hm K) i j

theorem quotientFieldBorelPairLocalizedKernel_inverse_square (i j : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :
    (orbitPairLocalizedComparison (L.quotientFieldBorelLineBasis D m hm K) _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j).hom ≫
      (orbitPairKernelIso (L.quotientFieldBorelLineBasis D m hm K) _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) _ _ (L.quotientFieldBorelProjectiveVector_primitive D m hm K) (L.quotientFieldBorelProjectiveOrbit_stabilizer D m hm K) i j i (orbitOverlap_left_unit _ (L.quotientFieldBorelLineBasis D m hm K) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j)).inv =
      (orbitPairLocalizedKernelIso (L.quotientFieldBorelLineBasis D m hm K) _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) _ _ (L.quotientFieldBorelProjectiveVector_primitive D m hm K) (L.quotientFieldBorelProjectiveOrbit_stabilizer D m hm K) i j).inv:=
  orbitPairLocalizedKernel_inverse_square (L.quotientFieldBorelLineBasis D m hm K) _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) _ _ (L.quotientFieldBorelProjectiveVector_primitive D m hm K) (L.quotientFieldBorelProjectiveOrbit_stabilizer D m hm K) i j

theorem quotientFieldBorelPairLocalizedTransition_square (i j : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :
    (orbitPairLocalizedTransition (L.quotientFieldBorelLineBasis D m hm K) _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j).hom ≫
      (orbitPairLocalizedOppositeComparison (L.quotientFieldBorelLineBasis D m hm K) _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j).hom =
    (orbitPairLocalizedComparison (L.quotientFieldBorelLineBasis D m hm K) _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j).hom ≫
      (orbitPairKernelTransition (L.quotientFieldBorelLineBasis D m hm K) _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) _ _ (L.quotientFieldBorelProjectiveVector_primitive D m hm K) (L.quotientFieldBorelProjectiveOrbit_stabilizer D m hm K) i j i j
        (orbitOverlap_left_unit _ (L.quotientFieldBorelLineBasis D m hm K) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j) (orbitOverlap_right_unit _ (L.quotientFieldBorelLineBasis D m hm K) (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j)).hom:=
  orbitPairLocalizedTransition_square (L.quotientFieldBorelLineBasis D m hm K) _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) _ _ (L.quotientFieldBorelProjectiveVector_primitive D m hm K) (L.quotientFieldBorelProjectiveOrbit_stabilizer D m hm K) i j

theorem quotientFieldBorelPairLocalizedKernelIso_difference (i j : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :
    (orbitPairLocalizedKernelIso (L.quotientFieldBorelLineBasis D m hm K) _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) _ _ (L.quotientFieldBorelProjectiveVector_primitive D m hm K) (L.quotientFieldBorelProjectiveOrbit_stabilizer D m hm K) i j).inv ≫ (snd _ _ ≫ (L.quotientFieldBorel D m hm K).inclusion) =
      (pullback.fst (orbitPairLocalizedChart (L.quotientFieldBorelLineBasis D m hm K) _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j) _ ≫ orbitPairInclusion (L.quotientFieldBorelLineBasis D m hm K) _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j)⁻¹ *
      (pullback.snd (orbitPairLocalizedChart (L.quotientFieldBorelLineBasis D m hm K) _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j) _ ≫ orbitPairInclusion (L.quotientFieldBorelLineBasis D m hm K) _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j):=
  orbitPairLocalizedKernelIso_difference (L.quotientFieldBorelLineBasis D m hm K) _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) _ _ (L.quotientFieldBorelProjectiveVector_primitive D m hm K) (L.quotientFieldBorelProjectiveOrbit_stabilizer D m hm K) i j

theorem quotientFieldBorelPairLocalizedTransition_inverse (i j : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :
    (orbitPairLocalizedTransition (L.quotientFieldBorelLineBasis D m hm K) _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j).hom ≫
      (orbitPairLocalizedOppositeKernelIso (L.quotientFieldBorelLineBasis D m hm K) _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) _ _ (L.quotientFieldBorelProjectiveVector_primitive D m hm K) (L.quotientFieldBorelProjectiveOrbit_stabilizer D m hm K) i j).inv =
      (orbitPairLocalizedKernelIso (L.quotientFieldBorelLineBasis D m hm K) _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) _ _ (L.quotientFieldBorelProjectiveVector_primitive D m hm K) (L.quotientFieldBorelProjectiveOrbit_stabilizer D m hm K) i j).inv:=
  orbitPairLocalizedTransition_inverse (L.quotientFieldBorelLineBasis D m hm K) _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) _ _ (L.quotientFieldBorelProjectiveVector_primitive D m hm K) (L.quotientFieldBorelProjectiveOrbit_stabilizer D m hm K) i j

def quotientFieldBorelTripleLocalizedKernelIso (i j l : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) (s t : Fin 3) :=
  orbitTripleLocalizedKernelIso (L.quotientFieldBorelLineBasis D m hm K) _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) _ _ (L.quotientFieldBorelProjectiveVector_primitive D m hm K) (L.quotientFieldBorelProjectiveOrbit_stabilizer D m hm K) i j l s t

theorem quotientFieldBorelTripleLocalizedKernelIso_projections (i j l : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) (s t : Fin 3) :
    (orbitTripleLocalizedKernelIso (L.quotientFieldBorelLineBasis D m hm K) _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) _ _ (L.quotientFieldBorelProjectiveVector_primitive D m hm K) (L.quotientFieldBorelProjectiveOrbit_stabilizer D m hm K) i j l s t).hom ≫ pullback.fst _ _ = fst _ _ ∧
    (orbitTripleLocalizedKernelIso (L.quotientFieldBorelLineBasis D m hm K) _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) _ _ (L.quotientFieldBorelProjectiveVector_primitive D m hm K) (L.quotientFieldBorelProjectiveOrbit_stabilizer D m hm K) i j l s t).hom ≫ pullback.snd _ _ =
      orbitTripleRightAction (L.quotientFieldBorelLineBasis D m hm K) _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) _ _ (L.quotientFieldBorelProjectiveVector_primitive D m hm K) (L.quotientFieldBorelProjectiveOrbit_stabilizer D m hm K) i j l:=
  orbitTripleLocalizedKernelIso_projections (L.quotientFieldBorelLineBasis D m hm K) _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) _ _ (L.quotientFieldBorelProjectiveVector_primitive D m hm K) (L.quotientFieldBorelProjectiveOrbit_stabilizer D m hm K) i j l s t

theorem quotientFieldBorelTripleLocalizedKernel_square (i j l : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) (s t : Fin 3) :
    (orbitTripleLocalizedKernelIso (L.quotientFieldBorelLineBasis D m hm K) _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) _ _ (L.quotientFieldBorelProjectiveVector_primitive D m hm K) (L.quotientFieldBorelProjectiveOrbit_stabilizer D m hm K) i j l s t).hom ≫
      (orbitTripleLocalizedComparison (L.quotientFieldBorelLineBasis D m hm K) _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j l s t).hom =
      (orbitTripleKernelIso (L.quotientFieldBorelLineBasis D m hm K) _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) _ _ (L.quotientFieldBorelProjectiveVector_primitive D m hm K) (L.quotientFieldBorelProjectiveOrbit_stabilizer D m hm K) i j l s).hom:=
  orbitTripleLocalizedKernel_square (L.quotientFieldBorelLineBasis D m hm K) _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) _ _ (L.quotientFieldBorelProjectiveVector_primitive D m hm K) (L.quotientFieldBorelProjectiveOrbit_stabilizer D m hm K) i j l s t

theorem quotientFieldBorelTripleLocalizedKernel_inverse_square (i j l : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) (s t : Fin 3) :
    (orbitTripleLocalizedComparison (L.quotientFieldBorelLineBasis D m hm K) _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j l s t).hom ≫
      (orbitTripleKernelIso (L.quotientFieldBorelLineBasis D m hm K) _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) _ _ (L.quotientFieldBorelProjectiveVector_primitive D m hm K) (L.quotientFieldBorelProjectiveOrbit_stabilizer D m hm K) i j l s).inv =
      (orbitTripleLocalizedKernelIso (L.quotientFieldBorelLineBasis D m hm K) _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) _ _ (L.quotientFieldBorelProjectiveVector_primitive D m hm K) (L.quotientFieldBorelProjectiveOrbit_stabilizer D m hm K) i j l s t).inv:=
  orbitTripleLocalizedKernel_inverse_square (L.quotientFieldBorelLineBasis D m hm K) _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) _ _ (L.quotientFieldBorelProjectiveVector_primitive D m hm K) (L.quotientFieldBorelProjectiveOrbit_stabilizer D m hm K) i j l s t

theorem quotientFieldBorelTripleLocalizedKernelIso_difference (i j l : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) (s t : Fin 3) :
    (orbitTripleLocalizedKernelIso (L.quotientFieldBorelLineBasis D m hm K) _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) _ _ (L.quotientFieldBorelProjectiveVector_primitive D m hm K) (L.quotientFieldBorelProjectiveOrbit_stabilizer D m hm K) i j l s t).inv ≫ (snd _ _ ≫ (L.quotientFieldBorel D m hm K).inclusion) =
      (pullback.fst (orbitTripleLocalizedChart (L.quotientFieldBorelLineBasis D m hm K) _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j l s t) _ ≫ orbitTripleInclusion (L.quotientFieldBorelLineBasis D m hm K) _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j l)⁻¹ *
      (pullback.snd (orbitTripleLocalizedChart (L.quotientFieldBorelLineBasis D m hm K) _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j l s t) _ ≫ orbitTripleInclusion (L.quotientFieldBorelLineBasis D m hm K) _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j l):=
  orbitTripleLocalizedKernelIso_difference (L.quotientFieldBorelLineBasis D m hm K) _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) _ _ (L.quotientFieldBorelProjectiveVector_primitive D m hm K) (L.quotientFieldBorelProjectiveOrbit_stabilizer D m hm K) i j l s t

theorem quotientFieldBorelTripleLocalizedKernel_pair_square (i j l : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) (s t : Fin 3) :
    (orbitTripleLocalizedKernelIso (L.quotientFieldBorelLineBasis D m hm K) _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) _ _ (L.quotientFieldBorelProjectiveVector_primitive D m hm K) (L.quotientFieldBorelProjectiveOrbit_stabilizer D m hm K) i j l s t).hom ≫
      orbitTripleLocalizedKernelRestriction (L.quotientFieldBorelLineBasis D m hm K) _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j l s t =
    (orbitTriplePairRestriction (L.quotientFieldBorelLineBasis D m hm K) _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j l s t ⊗ₘ 𝟙 (L.quotientFieldBorel D m hm K).object) ≫
      (orbitPairLocalizedKernelIso (L.quotientFieldBorelLineBasis D m hm K) _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) _ _ (L.quotientFieldBorelProjectiveVector_primitive D m hm K) (L.quotientFieldBorelProjectiveOrbit_stabilizer D m hm K) (orbitTripleIndex i j l s) (orbitTripleIndex i j l t)).hom:=
  orbitTripleLocalizedKernel_pair_square (L.quotientFieldBorelLineBasis D m hm K) _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) _ _ (L.quotientFieldBorelProjectiveVector_primitive D m hm K) (L.quotientFieldBorelProjectiveOrbit_stabilizer D m hm K) i j l s t

theorem quotientFieldBorelTripleLocalizedKernel_pair_inverse_square (i j l : Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) (s t : Fin 3) :
    orbitTripleLocalizedKernelRestriction (L.quotientFieldBorelLineBasis D m hm K) _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j l s t ≫
      (orbitPairLocalizedKernelIso (L.quotientFieldBorelLineBasis D m hm K) _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) _ _ (L.quotientFieldBorelProjectiveVector_primitive D m hm K) (L.quotientFieldBorelProjectiveOrbit_stabilizer D m hm K) (orbitTripleIndex i j l s) (orbitTripleIndex i j l t)).inv =
    (orbitTripleLocalizedKernelIso (L.quotientFieldBorelLineBasis D m hm K) _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) _ _ (L.quotientFieldBorelProjectiveVector_primitive D m hm K) (L.quotientFieldBorelProjectiveOrbit_stabilizer D m hm K) i j l s t).inv ≫
      (orbitTriplePairRestriction (L.quotientFieldBorelLineBasis D m hm K) _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) i j l s t ⊗ₘ 𝟙 (L.quotientFieldBorel D m hm K).object):=
  orbitTripleLocalizedKernel_pair_inverse_square (L.quotientFieldBorelLineBasis D m hm K) _ (L.quotientFieldBorelLineRepresentation D m hm K) (L.quotientFieldBorelProjectiveVector D m hm K) _ _ (L.quotientFieldBorelProjectiveVector_primitive D m hm K) (L.quotientFieldBorelProjectiveOrbit_stabilizer D m hm K) i j l s t

end LocalDensityMass.BasedLattice
