import LocalDensityMass.Foundations.Unipotence.ProjectiveChartCocycleOrbit
import LocalDensityMass.Foundations.FlagVarieties.Charts.ChartTransition

/-! Same Borel triple-overlap cocycle and whole triangles. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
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
local instance borelCocycleCentralQGroup : GrpObj (L.identityRightInvariantObject D m hm) :=
  L.identityRightInvariantGroup D m hm
local instance borelCocycleCentralQAffine : IsAffine (L.identityRightInvariantObject D m hm).left :=
  (L.identityRightInvariantObject_geometry D m hm).1
local instance borelCocycleCentralQFT : LocallyOfFiniteType (L.identityRightInvariantObject D m hm).hom :=
  (L.identityRightInvariantObject_geometry D m hm).2

variable (K : Type u) [Field K] [Algebra κ K]
local instance borelCocycleFieldQGroup : GrpObj
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)) := Functor.grpObjObj
local instance borelCocycleFieldQAffine : IsAffine
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)).left :=
  (GeometricComponentModel.field_geometry (K := K) _).1
local instance borelCocycleFieldQFT : LocallyOfFiniteType
    ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)).hom :=
  (GeometricComponentModel.field_geometry (K := K) _).2

variable [IsAlgClosed K]




/-- Same orbit triple coefficient localization. -/
abbrev latticeQuotientFieldBorelTripleSource (t : Fin 3 → Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) :=
  RepresentationProjectiveCharts.orbitTripleRing _
    (L.quotientFieldBorelLineBasis D m hm K)
    (L.quotientFieldBorelLineRepresentation D m hm K)
    (L.quotientFieldBorelProjectiveVector D m hm K) t

/-- Whole triple evaluation. All units are derived internally. -/
def quotientFieldBorelTripleEvaluation (t : Fin 3 → Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) (p : Fin 3) :=
  RepresentationProjectiveCharts.orbitTripleEvaluation _
    (L.quotientFieldBorelLineBasis D m hm K)
    (L.quotientFieldBorelLineRepresentation D m hm K)
    (L.quotientFieldBorelProjectiveVector D m hm K) t p

/-- Affine triple-chart iso with both inverse maps. -/
def quotientFieldBorelTripleIso (t : Fin 3 → Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) (p q : Fin 3) :=
  RepresentationProjectiveCharts.tripleSchemeIso (k := K) t p q

/-- Entire orbit coordinate-ring triangle. -/
theorem quotientFieldBorelTriple_triangle (t : Fin 3 → Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) (p q : Fin 3) :
    (L.quotientFieldBorelTripleEvaluation D m hm K t p).comp
      (RepresentationProjectiveCharts.tripleTransition (k := K) t p q) =
    L.quotientFieldBorelTripleEvaluation D m hm K t q :=
  RepresentationProjectiveCharts.orbitTriple_triangle _ _ _ _ t p q

/-- Same affine scheme triangle. -/
theorem quotientFieldBorelTriple_scheme_triangle (t : Fin 3 → Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) (p q : Fin 3) :
    AffineEtaleReduction.affineMap (L.quotientFieldBorelTripleEvaluation D m hm K t p) ≫
      (L.quotientFieldBorelTripleIso D m hm K t p q).hom =
    AffineEtaleReduction.affineMap (L.quotientFieldBorelTripleEvaluation D m hm K t q) :=
  RepresentationProjectiveCharts.orbitTriple_scheme_triangle _ _ _ _ t p q

/-- Affine cocycle on the triple neighborhoods,including repeated indices. -/
theorem quotientFieldBorelTriple_cocycle (t : Fin 3 → Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) (p q s : Fin 3) :
    (L.quotientFieldBorelTripleIso D m hm K t p q).hom ≫
      (L.quotientFieldBorelTripleIso D m hm K t q s).hom =
    (L.quotientFieldBorelTripleIso D m hm K t p s).hom :=
  RepresentationProjectiveCharts.tripleScheme_cocycle t p q s

/-- The triple cocycle restricts the same prior pair-overlap transition. -/
theorem lattice_quotientFieldBorelTriple_restricts_pair (t : Fin 3 → Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) (p q : Fin 3) :
    (RepresentationProjectiveCharts.tripleTransition (k := K) t p q).comp
      (RepresentationProjectiveCharts.tripleRestrictOverlap t q p) =
    (RepresentationProjectiveCharts.tripleRestrictOverlap t p q).comp
      (RepresentationProjectiveCharts.transition (t p) (t q)) :=
  RepresentationProjectiveCharts.tripleTransition_restricts_pair t p q

/-- Whole restriction from same earlier Borel pair-overlap map. -/
theorem quotientFieldBorelTriple_restricts_pair
    (t : Fin 3 → Fin (Fintype.card (L.quotientFieldBorelLineIndex D m hm K))) (p q : Fin 3) :
    (RepresentationProjectiveCharts.orbitTripleLocalization _
      (L.quotientFieldBorelLineBasis D m hm K)
      (L.quotientFieldBorelLineRepresentation D m hm K)
      (L.quotientFieldBorelProjectiveVector D m hm K) t p q).comp
      (L.quotientFieldBorelOverlapEvaluation D m hm K (t p) (t q)) =
    (L.quotientFieldBorelTripleEvaluation D m hm K t p).comp
      (RepresentationProjectiveCharts.tripleRestrictOverlap t p q) :=
  RepresentationProjectiveCharts.orbitTriple_restricts_localized_pair _ _ _ _ t p q

end LocalDensityMass.BasedLattice
