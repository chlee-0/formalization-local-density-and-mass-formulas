import LocalDensityMass.Foundations.GroupSchemes.ProjectiveChartTransitionOrbit

/-! Whole transitions on one fixed ordered triple of coordinate charts.
Affine cocycles, not Proj identification or global gluing. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped BigOperators
universe u
namespace LocalDensityMass.RepresentationProjectiveCharts
open PrimitiveProjectiveChart AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] {n : ℕ}

/-- ONE shared coordinate order for every anchor,including repetitions. -/
def tripleDenominator (t : Fin 3 → Fin n) (p : Fin 3) : chartRing (k := k) (t p) :=
  ∏ q : Fin 3,coordinate (t p) (t q)

abbrev tripleRing (t : Fin 3 → Fin n) (p : Fin 3) := Localization.Away (tripleDenominator (k := k) t p)

def tripleCoordinate (t : Fin 3 → Fin n) (p : Fin 3) (l : Fin n) : tripleRing (k := k) t p :=
  algebraMap (chartRing (k := k) (t p)) _ (coordinate (t p) l)

theorem tripleCoordinate_self (t : Fin 3 → Fin n) (p : Fin 3) :
    tripleCoordinate (k := k) t p (t p) = 1 := by rw [tripleCoordinate,coordinate_self,map_one]

/-- All three units are derived inside the product localization. -/
theorem tripleCoordinate_unit (t : Fin 3 → Fin n) (p q : Fin 3) :
    IsUnit (tripleCoordinate (k := k) t p (t q)) :=
  isUnit_of_dvd_unit
    (map_dvd (algebraMap (chartRing (k := k) (t p)) (tripleRing (k := k) t p))
      (Finset.dvd_prod_of_mem (fun a : Fin 3 => coordinate (k := k) (t p) (t a)) (Finset.mem_univ q)))
    (IsLocalization.Away.algebraMap_isUnit (tripleDenominator (k := k) t p))

/-- Whole quotient evaluation sends the product denominator to a unit. -/
theorem tripleEvaluation_denominator_unit {R : Type u} [CommRing R] [Algebra k R]
    (t : Fin 3 → Fin n) (p : Fin 3) (v : Fin n → R) (hv : ∀ q,IsUnit (v (t q))) :
    IsUnit (evaluate (k := k) v (t p) (hv p) (tripleDenominator t p)) := by
  rw [tripleDenominator,map_prod]
  apply IsUnit.prod_iff.mpr
  intro q _
  rw [evaluate_coordinate]
  exact overlap_isUnit v (t p) (t q) (hv p) (hv q)

/-- Whole triple-localization evaluation on every scalar receiver. -/
def tripleEvaluation {R : Type u} [CommRing R] [Algebra k R]
    (t : Fin 3 → Fin n) (p : Fin 3) (v : Fin n → R) (hv : ∀ q,IsUnit (v (t q))) :
    tripleRing (k := k) t p →ₐ[k] R :=
  IsLocalization.Away.liftAlgHom (tripleDenominator t p) (f := evaluate v (t p) (hv p))
    (tripleEvaluation_denominator_unit t p v hv)

theorem tripleEvaluation_coordinate {R : Type u} [CommRing R] [Algebra k R]
    (t : Fin 3 → Fin n) (p : Fin 3) (v : Fin n → R) (hv : ∀ q,IsUnit (v (t q))) (l : Fin n) :
    tripleEvaluation (k := k) t p v hv (tripleCoordinate t p l) = ratios v (t p) (hv p) l :=
  (IsLocalization.Away.lift_eq (tripleDenominator (k := k) t p)
    (tripleEvaluation_denominator_unit t p v hv) (coordinate (t p) l)).trans
    (evaluate_coordinate v (t p) (hv p) l)

/-- Whole map from the q chart's triple localization to the p chart's. -/
def tripleTransition (t : Fin 3 → Fin n) (p q : Fin 3) :
    tripleRing (k := k) t q →ₐ[k] tripleRing (k := k) t p :=
  tripleEvaluation t q (tripleCoordinate t p) (tripleCoordinate_unit t p)

theorem tripleTransition_coordinate (t : Fin 3 → Fin n) (p q : Fin 3) (l : Fin n) :
    tripleTransition (k := k) t p q (tripleCoordinate t q l) =
      ratios (tripleCoordinate t p) (t q) (tripleCoordinate_unit t p q) l :=
  tripleEvaluation_coordinate _ _ _ _ _

/-- Entire scalar-receiver compatibility with the triple transition. -/
theorem tripleEvaluation_transition {R : Type u} [CommRing R] [Algebra k R]
    (t : Fin 3 → Fin n) (v : Fin n → R) (hv : ∀ q,IsUnit (v (t q))) (p q : Fin 3) :
    (tripleEvaluation (k := k) t p v hv).comp (tripleTransition t p q) = tripleEvaluation t q v hv := by
  apply IsLocalization.algHom_ext (W := Submonoid.powers (tripleDenominator (k := k) t q))
  apply chartHom_ext (k := k) (t q)
  intro l
  change tripleEvaluation (k := k) t p v hv
    (tripleTransition (k := k) t p q (tripleCoordinate (k := k) t q l)) =
      tripleEvaluation (k := k) t q v hv (tripleCoordinate (k := k) t q l)
  rw [tripleTransition_coordinate,tripleEvaluation_coordinate]
  have hn := ratios_map (tripleEvaluation (k := k) t p v hv).toRingHom
    (tripleCoordinate t p) (t q) (tripleCoordinate_unit t p q)
  have he : (tripleEvaluation (k := k) t p v hv).toRingHom ∘ tripleCoordinate t p =
      ratios v (t p) (hv p) := funext (tripleEvaluation_coordinate t p v hv)
  have hr := overlap_isUnit v (t p) (t q) (hv p) (hv q)
  exact (congrFun hn l).symm.trans
    ((congrFun (ratios_congr he (t q) _ hr) l).trans
      (congrFun (ratios_twice v (t p) (t q) (hv p) (hv q) hr) l))

/-- The cocycle is an equality of whole homomorphisms on exact same rings. -/
theorem tripleTransition_cocycle (t : Fin 3 → Fin n) (p q r : Fin 3) :
    (tripleTransition (k := k) t p q).comp (tripleTransition t q r) = tripleTransition t p r :=
  tripleEvaluation_transition t (tripleCoordinate t p) (tripleCoordinate_unit t p) q r

/-- Normalizing at a coordinate1 retains the entire vector. -/
theorem ratios_of_one {R : Type u} [CommRing R] (v : Fin n → R) (i : Fin n)
    (hi : IsUnit (v i)) (h : v i=1) : ratios v i hi = v := by
  have he := inverse_eq_of_mul (v i) 1 hi (by rw [h,one_mul])
  funext l
  change v l * inverse (v i) hi = v l
  rw [he,mul_one]

/-- The identity transition is the entire identity algebra map. -/
theorem tripleTransition_self (t : Fin 3 → Fin n) (p : Fin 3) :
    tripleTransition (k := k) t p p = AlgHom.id k (tripleRing (k := k) t p) := by
  apply IsLocalization.algHom_ext (W := Submonoid.powers (tripleDenominator (k := k) t p))
  apply chartHom_ext (k := k) (t p)
  intro l
  change tripleTransition (k := k) t p p (tripleCoordinate (k := k) t p l) = tripleCoordinate t p l
  rw [tripleTransition_coordinate]
  exact congrFun (ratios_of_one (tripleCoordinate (k := k) t p) (t p)
    (tripleCoordinate_unit t p p) (tripleCoordinate_self t p)) l

theorem tripleTransition_inverse (t : Fin 3 → Fin n) (p q : Fin 3) :
    (tripleTransition (k := k) t p q).comp (tripleTransition t q p) = AlgHom.id k (tripleRing (k := k) t p) := by
  rw [tripleTransition_cocycle,tripleTransition_self]

/-- Both inverse triple maps, with no permutation/cocycle certificate. -/
def tripleEquiv (t : Fin 3 → Fin n) (p q : Fin 3) :
    tripleRing (k := k) t p ≃ₐ[k] tripleRing (k := k) t q :=
  AlgEquiv.ofAlgHom (tripleTransition t q p) (tripleTransition t p q)
    (tripleTransition_inverse t q p) (tripleTransition_inverse t p q)

/-- Affine scheme isomorphism on the same triple neighborhoods. -/
def tripleSchemeIso (t : Fin 3 → Fin n) (p q : Fin 3) :
    affine (A := k) (tripleRing (k := k) t p) ≅ affine (A := k) (tripleRing (k := k) t q) where
  hom := affineMap (tripleTransition t p q)
  inv := affineMap (tripleTransition t q p)
  hom_inv_id := by
    rw [← affineMap_comp,tripleTransition_inverse]
    apply Over.OverMorphism.ext
    exact Spec.map_id _
  inv_hom_id := by
    rw [← affineMap_comp,tripleTransition_inverse]
    apply Over.OverMorphism.ext
    exact Spec.map_id _

/-- Whole affine scheme cocycle, not just scalar-point ratios. -/
theorem tripleScheme_cocycle (t : Fin 3 → Fin n) (p q r : Fin 3) :
    (tripleSchemeIso (k := k) t p q).hom ≫ (tripleSchemeIso t q r).hom = (tripleSchemeIso t p r).hom := by
  rw [tripleSchemeIso,tripleSchemeIso,tripleSchemeIso,← affineMap_comp,tripleTransition_cocycle]
end LocalDensityMass.RepresentationProjectiveCharts
