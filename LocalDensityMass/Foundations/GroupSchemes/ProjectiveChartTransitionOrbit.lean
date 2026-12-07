import LocalDensityMass.Foundations.GroupSchemes.ProjectiveChartTransition

/-! Affine overlap isomorphisms and whole orbit triangles. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Module
universe u
namespace LocalDensityMass.RepresentationProjectiveCharts
open PrimitiveProjectiveChart AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] {n : ℕ}

/-- The coordinate ratios satisfy renormalization on every overlap. -/
theorem ratios_twice {R : Type u} [CommRing R] (v : Fin n → R) (i j : Fin n)
    (hi : IsUnit (v i)) (hj : IsUnit (v j))
    (hr : IsUnit (ratios v i hi j)) : ratios (ratios v i hi) j hr = ratios v j hj := by
  have he : ratios v i hi j * (v i * inverse (v j) hj) = 1 := by
    change (v j * inverse (v i) hi) * (v i * inverse (v j) hj) = 1
    calc
      _ = (v i * inverse (v i) hi) * (v j * inverse (v j) hj) := by ring
      _ = 1 := by rw [mul_inverse,mul_inverse,one_mul]
  have hinv := inverse_eq_of_mul _ _ hr he
  funext l
  change (v l * inverse (v i) hi) * inverse (ratios v i hi j) hr = v l * inverse (v j) hj
  rw [hinv]
  calc
    _ = (v l * inverse (v j) hj) * (v i * inverse (v i) hi) := by ring
    _ = _ := by rw [mul_inverse,mul_one]

/-- Every pair of unit coordinates gives a whole overlap evaluation. -/
def overlapEvaluation {R : Type u} [CommRing R] [Algebra k R] (v : Fin n → R)
    (i j : Fin n) (hi : IsUnit (v i)) (hj : IsUnit (v j)) : overlapRing (k := k) i j →ₐ[k] R :=
  IsLocalization.Away.liftAlgHom (coordinate i j) (f := evaluate v i hi) (by
    rw [evaluate_coordinate]
    exact overlap_isUnit v i j hi hj)

theorem overlapEvaluation_coordinate {R : Type u} [CommRing R] [Algebra k R]
    (v : Fin n → R) (i j : Fin n) (hi : IsUnit (v i)) (hj : IsUnit (v j)) (l : Fin n) :
    overlapEvaluation (k := k) v i j hi hj (overlapCoordinate i j l) = ratios v i hi l := by
  exact (IsLocalization.Away.lift_eq (coordinate (k := k) i j)
    (show IsUnit (evaluate (k := k) v i hi (coordinate i j)) from by
      rw [evaluate_coordinate];exact overlap_isUnit v i j hi hj) (coordinate i l)).trans
    (evaluate_coordinate v i hi l)

/-- The transition triangle commutes as an entire homomorphism,over every receiver. -/
theorem overlapEvaluation_transition {R : Type u} [CommRing R] [Algebra k R]
    (v : Fin n → R) (i j : Fin n) (hi : IsUnit (v i)) (hj : IsUnit (v j)) :
    (overlapEvaluation (k := k) v i j hi hj).comp (transition i j) = overlapEvaluation v j i hj hi := by
  apply IsLocalization.algHom_ext (W := Submonoid.powers (coordinate (k := k) j i))
  apply chartHom_ext (k := k) j
  intro l
  change overlapEvaluation (k := k) v i j hi hj
    (transition (k := k) i j (overlapCoordinate (k := k) j i l)) =
      overlapEvaluation (k := k) v j i hj hi (overlapCoordinate (k := k) j i l)
  rw [transition_coordinate,overlapEvaluation_coordinate]
  have hn := ratios_map (overlapEvaluation (k := k) v i j hi hj).toRingHom
    (overlapCoordinate i j) j (overlapCoordinate_unit i j)
  have hv : (overlapEvaluation (k := k) v i j hi hj).toRingHom ∘ overlapCoordinate i j =
      ratios v i hi := funext (overlapEvaluation_coordinate v i j hi hj)
  have hr := overlap_isUnit v i j hi hj
  exact (congrFun hn l).symm.trans
    ((congrFun (ratios_congr hv j _ hr) l).trans
      (congrFun (ratios_twice v i j hi hj hr) l))

/-- Affine scheme isomorphism with both inverse chart maps. -/
def overlapSchemeIso (i j : Fin n) :
    affine (A := k) (overlapRing (k := k) i j) ≅ affine (A := k) (overlapRing (k := k) j i) where
  hom := affineMap (transition i j)
  inv := affineMap (transition j i)
  hom_inv_id := by
    rw [← affineMap_comp,transition_comp]
    apply Over.OverMorphism.ext
    exact Spec.map_id _
  inv_hom_id := by
    rw [← affineMap_comp,transition_comp]
    apply Over.OverMorphism.ext
    exact Spec.map_id _

variable (E : Over (NaiveOrthogonal.Base (A := k))) [GrpObj E]
  {V : Type u} [AddCommGroup V] [Module k V] (b : Basis (Fin n) k V)
  (r : SchemeLinear.Representation E b) (v : Fin n → k)

/-- Intersection localization of both same orbit coefficients. -/
abbrev orbitOverlapRing (i j : Fin n) := Localization.Away
  (RepresentationOrbit.coefficients E b r v i * RepresentationOrbit.coefficients E b r v j)

def orbitOverlapCoordinates (i j : Fin n) (l : Fin n) : orbitOverlapRing E b r v i j :=
  algebraMap _ _ (RepresentationOrbit.coefficients E b r v l)

theorem orbitOverlap_left_unit (i j : Fin n) : IsUnit (orbitOverlapCoordinates E b r v i j i) :=
  isUnit_of_dvd_unit (map_dvd (algebraMap _ (orbitOverlapRing E b r v i j)) ⟨_,rfl⟩)
    (IsLocalization.Away.algebraMap_isUnit
      (RepresentationOrbit.coefficients E b r v i * RepresentationOrbit.coefficients E b r v j))

theorem orbitOverlap_right_unit (i j : Fin n) : IsUnit (orbitOverlapCoordinates E b r v i j j) :=
  isUnit_of_dvd_unit (map_dvd (algebraMap _ (orbitOverlapRing E b r v i j)) ⟨_,mul_comm _ _⟩)
    (IsLocalization.Away.algebraMap_isUnit
      (RepresentationOrbit.coefficients E b r v i * RepresentationOrbit.coefficients E b r v j))

/-- Both units are derived inside the product localization. -/
def orbitOverlapEvaluation (i j : Fin n) : overlapRing (k := k) i j →ₐ[k] orbitOverlapRing E b r v i j :=
  overlapEvaluation (orbitOverlapCoordinates E b r v i j) i j
    (orbitOverlap_left_unit E b r v i j) (orbitOverlap_right_unit E b r v i j)

/-- The entire opposite overlap evaluation on the same product localization. -/
def orbitOppositeOverlapEvaluation (i j : Fin n) : overlapRing (k := k) j i →ₐ[k] orbitOverlapRing E b r v i j :=
  overlapEvaluation (orbitOverlapCoordinates E b r v i j) j i
    (orbitOverlap_right_unit E b r v i j) (orbitOverlap_left_unit E b r v i j)

/-- Exact whole overlap-coordinate triangle. -/
theorem orbitOverlap_triangle (i j : Fin n) :
    (orbitOverlapEvaluation E b r v i j).comp (transition i j) =
      orbitOppositeOverlapEvaluation E b r v i j :=
  overlapEvaluation_transition _ _ _ _ _

/-- Affine chart maps commute with the transition isomorphism. -/
theorem orbitOverlap_scheme_triangle (i j : Fin n) :
    affineMap (orbitOverlapEvaluation E b r v i j) ≫ (overlapSchemeIso (k := k) i j).hom =
      affineMap (orbitOppositeOverlapEvaluation E b r v i j) := by
  rw [overlapSchemeIso,← affineMap_comp,orbitOverlap_triangle]

/-- Restriction from the prior single-coordinate orbit source to its overlap. -/
def orbitOverlapLocalization (i j : Fin n) :
    coordinateLocalization E b r v i →ₐ[k] orbitOverlapRing E b r v i j :=
  IsLocalization.Away.liftAlgHom (RepresentationOrbit.coefficients E b r v i)
    (f := IsScalarTower.toAlgHom k (NaiveOrthogonal.globalRing E) (orbitOverlapRing E b r v i j))
    (orbitOverlap_left_unit E b r v i j)

theorem orbitOverlapLocalization_coefficient (i j l : Fin n) :
    orbitOverlapLocalization E b r v i j
      (algebraMap _ (coordinateLocalization E b r v i) (RepresentationOrbit.coefficients E b r v l)) =
    orbitOverlapCoordinates E b r v i j l :=
  IsLocalization.Away.lift_eq (RepresentationOrbit.coefficients E b r v i)
    (orbitOverlap_left_unit E b r v i j) _

/-- The whole new overlap map restricts the same prior orbit chart map. -/
theorem orbitOverlap_restricts_chart (i j : Fin n) :
    (orbitOverlapLocalization E b r v i j).comp (orbitChartEvaluation E b r v i) =
    (orbitOverlapEvaluation E b r v i j).comp
      (IsScalarTower.toAlgHom k (chartRing (k := k) i) (overlapRing (k := k) i j)) := by
  apply chartHom_ext (k := k) i
  intro l
  change orbitOverlapLocalization E b r v i j (orbitChartEvaluation E b r v i (coordinate i l)) =
    overlapEvaluation (orbitOverlapCoordinates E b r v i j) i j
      (orbitOverlap_left_unit E b r v i j) (orbitOverlap_right_unit E b r v i j)
      (overlapCoordinate i j l)
  rw [overlapEvaluation_coordinate]
  change orbitOverlapLocalization E b r v i j
    (evaluate (fun a => algebraMap _ (coordinateLocalization E b r v i)
      (RepresentationOrbit.coefficients E b r v a)) i (IsLocalization.Away.algebraMap_isUnit _)
      (coordinate i l)) = _
  rw [evaluate_coordinate]
  have hn := ratios_map (orbitOverlapLocalization E b r v i j).toRingHom
    (fun a => algebraMap _ (coordinateLocalization E b r v i)
      (RepresentationOrbit.coefficients E b r v a)) i (IsLocalization.Away.algebraMap_isUnit _)
  have hv : (orbitOverlapLocalization E b r v i j).toRingHom ∘
      (fun a => algebraMap _ (coordinateLocalization E b r v i)
        (RepresentationOrbit.coefficients E b r v a)) = orbitOverlapCoordinates E b r v i j :=
    funext (orbitOverlapLocalization_coefficient E b r v i j)
  exact (congrFun hn l).symm.trans
    (congrFun (ratios_congr hv i _ (orbitOverlap_left_unit E b r v i j)) l)

end LocalDensityMass.RepresentationProjectiveCharts
