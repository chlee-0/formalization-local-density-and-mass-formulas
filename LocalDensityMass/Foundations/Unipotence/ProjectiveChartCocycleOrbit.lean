import LocalDensityMass.Foundations.Unipotence.ProjectiveChartCocycle

/-! Restriction of same pair overlaps and same orbit on triple charts. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Module
open scoped BigOperators
universe u
namespace LocalDensityMass.RepresentationProjectiveCharts
open PrimitiveProjectiveChart AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] {n : ℕ}

/-- Map from a prior pair overlap into the triple neighborhood. -/
def tripleRestrictOverlap (t : Fin 3 → Fin n) (p q : Fin 3) :
    overlapRing (k := k) (t p) (t q) →ₐ[k] tripleRing (k := k) t p :=
  overlapEvaluation (tripleCoordinate t p) (t p) (t q)
    (tripleCoordinate_unit t p p) (tripleCoordinate_unit t p q)

theorem tripleRestrictOverlap_coordinate (t : Fin 3 → Fin n) (p q : Fin 3) (l : Fin n) :
    tripleRestrictOverlap (k := k) t p q (overlapCoordinate (t p) (t q) l) = tripleCoordinate t p l :=
  (overlapEvaluation_coordinate _ _ _ _ _ _).trans
    (congrFun (ratios_of_one (tripleCoordinate (k := k) t p) (t p)
      (tripleCoordinate_unit t p p) (tripleCoordinate_self t p)) l)

/-- Entire restriction square for the same pair transition. -/
theorem tripleTransition_restricts_pair (t : Fin 3 → Fin n) (p q : Fin 3) :
    (tripleTransition (k := k) t p q).comp (tripleRestrictOverlap t q p) =
    (tripleRestrictOverlap t p q).comp (transition (t p) (t q)) := by
  apply IsLocalization.algHom_ext (W := Submonoid.powers (coordinate (k := k) (t q) (t p)))
  apply chartHom_ext (k := k) (t q)
  intro l
  change tripleTransition (k := k) t p q
      (tripleRestrictOverlap t q p (overlapCoordinate (t q) (t p) l)) =
    tripleRestrictOverlap (k := k) t p q
      (transition (t p) (t q) (overlapCoordinate (t q) (t p) l))
  rw [tripleRestrictOverlap_coordinate,tripleTransition_coordinate,transition_coordinate]
  have hn := ratios_map (tripleRestrictOverlap (k := k) t p q).toRingHom
    (overlapCoordinate (t p) (t q)) (t q) (overlapCoordinate_unit (t p) (t q))
  have he : (tripleRestrictOverlap (k := k) t p q).toRingHom ∘ overlapCoordinate (t p) (t q) =
      tripleCoordinate t p := funext (tripleRestrictOverlap_coordinate t p q)
  exact ((congrFun hn l).symm.trans
    (congrFun (ratios_congr he (t q) _ (tripleCoordinate_unit t p q)) l)).symm

/-- Affine scheme restriction square. These are the same pair maps. -/
theorem tripleScheme_restricts_pair (t : Fin 3 → Fin n) (p q : Fin 3) :
    affineMap (tripleRestrictOverlap (k := k) t p q) ≫ (overlapSchemeIso (t p) (t q)).hom =
    (tripleSchemeIso t p q).hom ≫ affineMap (tripleRestrictOverlap t q p) := by
  rw [overlapSchemeIso,tripleSchemeIso,← affineMap_comp,← affineMap_comp,
    tripleTransition_restricts_pair]

/-- Every receiver triple evaluation restricts the pair evaluation. -/
theorem tripleEvaluation_restricts_pair {R : Type u} [CommRing R] [Algebra k R]
    (t : Fin 3 → Fin n) (v : Fin n → R) (hv : ∀ q,IsUnit (v (t q))) (p q : Fin 3) :
    (tripleEvaluation (k := k) t p v hv).comp (tripleRestrictOverlap t p q) =
    overlapEvaluation v (t p) (t q) (hv p) (hv q) := by
  apply IsLocalization.algHom_ext (W := Submonoid.powers (coordinate (k := k) (t p) (t q)))
  apply chartHom_ext (k := k) (t p)
  intro l
  change tripleEvaluation (k := k) t p v hv
      (tripleRestrictOverlap t p q (overlapCoordinate (t p) (t q) l)) =
    overlapEvaluation (k := k) v (t p) (t q) (hv p) (hv q) (overlapCoordinate (t p) (t q) l)
  rw [tripleRestrictOverlap_coordinate,tripleEvaluation_coordinate,overlapEvaluation_coordinate]

variable (E : Over (NaiveOrthogonal.Base (A := k))) [GrpObj E]
  {V : Type u} [AddCommGroup V] [Module k V] (b : Basis (Fin n) k V)
  (r : SchemeLinear.Representation E b) (v : Fin n → k)

/-- ONE triple product of same universal orbit coefficients. -/
def orbitTripleDenominator (t : Fin 3 → Fin n) : NaiveOrthogonal.globalRing E :=
  ∏ q : Fin 3,RepresentationOrbit.coefficients E b r v (t q)

abbrev orbitTripleRing (t : Fin 3 → Fin n) := Localization.Away (orbitTripleDenominator E b r v t)

def orbitTripleCoordinates (t : Fin 3 → Fin n) (l : Fin n) : orbitTripleRing E b r v t :=
  algebraMap _ _ (RepresentationOrbit.coefficients E b r v l)

/-- All three units are derived internally,also for repeated indices. -/
theorem orbitTriple_unit (t : Fin 3 → Fin n) (q : Fin 3) :
    IsUnit (orbitTripleCoordinates E b r v t (t q)) :=
  isUnit_of_dvd_unit
    (map_dvd (algebraMap _ (orbitTripleRing E b r v t))
      (Finset.dvd_prod_of_mem (fun a : Fin 3 => RepresentationOrbit.coefficients E b r v (t a))
        (Finset.mem_univ q)))
    (IsLocalization.Away.algebraMap_isUnit (orbitTripleDenominator E b r v t))

/-- Same triple source, with no supplied unit/transition/cocycle certificate. -/
def orbitTripleEvaluation (t : Fin 3 → Fin n) (p : Fin 3) :
    tripleRing (k := k) t p →ₐ[k] orbitTripleRing E b r v t :=
  tripleEvaluation t p (orbitTripleCoordinates E b r v t) (orbitTriple_unit E b r v t)

theorem orbitTriple_coordinate (t : Fin 3 → Fin n) (p : Fin 3) (l : Fin n) :
    orbitTripleEvaluation E b r v t p (tripleCoordinate t p l) =
      ratios (orbitTripleCoordinates E b r v t) (t p) (orbitTriple_unit E b r v t p) l :=
  tripleEvaluation_coordinate _ _ _ _ _

/-- Entire triple-source orbit triangle. -/
theorem orbitTriple_triangle (t : Fin 3 → Fin n) (p q : Fin 3) :
    (orbitTripleEvaluation E b r v t p).comp (tripleTransition t p q) =
    orbitTripleEvaluation E b r v t q := tripleEvaluation_transition _ _ _ _ _

/-- Scheme triangle on the same triple product localization. -/
theorem orbitTriple_scheme_triangle (t : Fin 3 → Fin n) (p q : Fin 3) :
    affineMap (orbitTripleEvaluation E b r v t p) ≫ (tripleSchemeIso (k := k) t p q).hom =
      affineMap (orbitTripleEvaluation E b r v t q) := by
  rw [tripleSchemeIso,← affineMap_comp,orbitTriple_triangle]

/-- Whole triple evaluation restricts the same pair-overlap formula. -/
theorem orbitTriple_restricts_pair (t : Fin 3 → Fin n) (p q : Fin 3) :
    (orbitTripleEvaluation E b r v t p).comp (tripleRestrictOverlap t p q) =
    overlapEvaluation (orbitTripleCoordinates E b r v t) (t p) (t q)
      (orbitTriple_unit E b r v t p) (orbitTriple_unit E b r v t q) :=
  tripleEvaluation_restricts_pair _ _ _ _ _

/-- Restriction from the same prior pair coefficient localization. -/
def orbitTripleLocalization (t : Fin 3 → Fin n) (p q : Fin 3) :
    orbitOverlapRing E b r v (t p) (t q) →ₐ[k] orbitTripleRing E b r v t :=
  IsLocalization.Away.liftAlgHom
    (RepresentationOrbit.coefficients E b r v (t p) * RepresentationOrbit.coefficients E b r v (t q))
    (f := IsScalarTower.toAlgHom k (NaiveOrthogonal.globalRing E) (orbitTripleRing E b r v t))
    (show IsUnit (algebraMap _ (orbitTripleRing E b r v t)
      (RepresentationOrbit.coefficients E b r v (t p) * RepresentationOrbit.coefficients E b r v (t q))) from by
      rw [map_mul]
      exact (orbitTriple_unit E b r v t p).mul (orbitTriple_unit E b r v t q))

theorem orbitTripleLocalization_coefficient (t : Fin 3 → Fin n) (p q : Fin 3) (l : Fin n) :
    orbitTripleLocalization E b r v t p q (orbitOverlapCoordinates E b r v (t p) (t q) l) =
      orbitTripleCoordinates E b r v t l :=
  IsLocalization.Away.lift_eq
    (RepresentationOrbit.coefficients E b r v (t p) * RepresentationOrbit.coefficients E b r v (t q))
    (show IsUnit (algebraMap _ (orbitTripleRing E b r v t)
      (RepresentationOrbit.coefficients E b r v (t p) * RepresentationOrbit.coefficients E b r v (t q))) from by
      rw [map_mul]
      exact (orbitTriple_unit E b r v t p).mul (orbitTriple_unit E b r v t q)) _

/-- Whole restriction of the old pair evaluation, not only its ratio formula. -/
theorem orbitTriple_restricts_localized_pair (t : Fin 3 → Fin n) (p q : Fin 3) :
    (orbitTripleLocalization E b r v t p q).comp (orbitOverlapEvaluation E b r v (t p) (t q)) =
    (orbitTripleEvaluation E b r v t p).comp (tripleRestrictOverlap t p q) := by
  rw [orbitTriple_restricts_pair]
  apply IsLocalization.algHom_ext (W := Submonoid.powers (coordinate (k := k) (t p) (t q)))
  apply chartHom_ext (k := k) (t p)
  intro l
  change orbitTripleLocalization E b r v t p q
      (overlapEvaluation (orbitOverlapCoordinates E b r v (t p) (t q)) (t p) (t q)
        (orbitOverlap_left_unit E b r v (t p) (t q)) (orbitOverlap_right_unit E b r v (t p) (t q))
        (overlapCoordinate (t p) (t q) l)) =
    overlapEvaluation (orbitTripleCoordinates E b r v t) (t p) (t q)
      (orbitTriple_unit E b r v t p) (orbitTriple_unit E b r v t q)
      (overlapCoordinate (t p) (t q) l)
  rw [overlapEvaluation_coordinate,overlapEvaluation_coordinate]
  have hn := ratios_map (orbitTripleLocalization E b r v t p q).toRingHom
    (orbitOverlapCoordinates E b r v (t p) (t q)) (t p) (orbitOverlap_left_unit E b r v (t p) (t q))
  have he : (orbitTripleLocalization E b r v t p q).toRingHom ∘
      orbitOverlapCoordinates E b r v (t p) (t q) = orbitTripleCoordinates E b r v t :=
    funext (orbitTripleLocalization_coefficient E b r v t p q)
  exact (congrFun hn l).symm.trans (congrFun (ratios_congr he (t p) _ (orbitTriple_unit E b r v t p)) l)

end LocalDensityMass.RepresentationProjectiveCharts
