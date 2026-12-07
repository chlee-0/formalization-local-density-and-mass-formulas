import LocalDensityMass.Foundations.GroupSchemes.ProjectiveDomainRestriction

/-! Source intersections and both old ratio-chart restrictions. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Module
universe u
namespace LocalDensityMass.RepresentationProjectiveCharts
open PrimitiveProjectiveChart AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
/-- Normalization preserves the principal open of every coordinate. -/
theorem ratios_basicOpen {R : Type u} [CommRing R] {n : ℕ}
    (v : Fin n → R) (i j : Fin n) (hi : IsUnit (v i)) :
    PrimeSpectrum.basicOpen (ratios v i hi j) = PrimeSpectrum.basicOpen (v j) := by
  apply TopologicalSpace.Opens.ext
  ext p
  change (ratios v i hi j ∉ p.asIdeal) ↔ (v j ∉ p.asIdeal)
  apply not_congr
  constructor
  · intro h
    have hm := p.asIdeal.mul_mem_left (v i) h
    have he := congrFun (reconstruct v i hi) j
    change v j = v i * ratios v i hi j at he
    rw [← he] at hm
    exact hm
  · intro h
    exact p.asIdeal.mul_mem_right (inverse (v i) hi) h

variable {k : Type u} [Field k] {n : ℕ}
  (E : Over (NaiveOrthogonal.Base (A := k))) [GrpObj E]
  {V : Type u} [AddCommGroup V] [Module k V] (b : Basis (Fin n) k V)
  (r : SchemeLinear.Representation E b) (v : Fin n → k) [IsAffine E.left]

/-- Source intersection, not an overlap certificate. -/
def orbitSourcePairOpen (i j : Fin n) : E.left.Opens :=
  E.left.basicOpen (RepresentationOrbit.coefficients E b r v i * RepresentationOrbit.coefficients E b r v j)

/-- Same D(a_i*a_j) and same old pair coefficient localization. -/
def orbitSourcePairIso (i j : Fin n) : (orbitSourcePairOpen E b r v i j).toScheme ≅
    (affine (A := k) (orbitOverlapRing E b r v i j)).left :=
  principalOpenIso E _

theorem orbitSourcePair_intersection (i j : Fin n) :
    orbitSourcePairOpen E b r v i j = orbitSourceOpen E b r v i ⊓ orbitSourceOpen E b r v j :=
  orbitSourceOpen_pair E b r v i j

/-- Canonical coefficient restriction at any genuinely invertible coordinate. -/
def orbitPairLocalization (i j p : Fin n)
    (hp : IsUnit (orbitOverlapCoordinates E b r v i j p)) :=
  localizationMap E (RepresentationOrbit.coefficients E b r v p)
    (RepresentationOrbit.coefficients E b r v i * RepresentationOrbit.coefficients E b r v j) hp

theorem orbitPairLocalization_coefficient (i j p l : Fin n)
    (hp : IsUnit (orbitOverlapCoordinates E b r v i j p)) :
    orbitPairLocalization E b r v i j p hp
      (algebraMap _ (coordinateLocalization E b r v p) (RepresentationOrbit.coefficients E b r v l)) =
    orbitOverlapCoordinates E b r v i j l := localizationMap_coefficient E _ _ _ hp

/-- Coordinate unit derives the source-open containment. -/
theorem orbitSourcePair_le (i j p : Fin n)
    (hp : IsUnit (orbitOverlapCoordinates E b r v i j p)) :
    orbitSourcePairOpen E b r v i j ≤ orbitSourceOpen E b r v p := open_le_of_unit E _ _ hp

/-- Whole restriction on same E,retaining both Gamma-Spec maps. -/
theorem orbitSourcePair_restriction (i j p : Fin n)
    (hp : IsUnit (orbitOverlapCoordinates E b r v i j p)) :
    (orbitSourcePairIso E b r v i j).hom ≫ (affineMap (orbitPairLocalization E b r v i j p hp)).left ≫
      (orbitSourceOpenIso E b r v p).inv = E.left.homOfLE (orbitSourcePair_le E b r v i j p hp) :=
  principalOpenIso_restriction E _ _ hp

/-- Entire pair evaluation restricts the same old p chart map. -/
theorem orbitPair_restricts_chart (i j p q : Fin n)
    (hp : IsUnit (orbitOverlapCoordinates E b r v i j p))
    (hq : IsUnit (orbitOverlapCoordinates E b r v i j q)) :
    (orbitPairLocalization E b r v i j p hp).comp (orbitChartEvaluation E b r v p) =
    (overlapEvaluation (orbitOverlapCoordinates E b r v i j) p q hp hq).comp
      (IsScalarTower.toAlgHom k (chartRing (k := k) p) (overlapRing (k := k) p q)) := by
  apply chartHom_ext (k := k) p
  intro l
  change orbitPairLocalization E b r v i j p hp (orbitChartEvaluation E b r v p (coordinate p l)) =
    overlapEvaluation (orbitOverlapCoordinates E b r v i j) p q hp hq (overlapCoordinate p q l)
  rw [overlapEvaluation_coordinate]
  change orbitPairLocalization E b r v i j p hp
    (evaluate (fun a => algebraMap _ (coordinateLocalization E b r v p)
      (RepresentationOrbit.coefficients E b r v a)) p (IsLocalization.Away.algebraMap_isUnit _)
      (coordinate p l)) = _
  rw [evaluate_coordinate]
  have hn := ratios_map (orbitPairLocalization E b r v i j p hp).toRingHom
    (fun a => algebraMap _ (coordinateLocalization E b r v p)
      (RepresentationOrbit.coefficients E b r v a)) p (IsLocalization.Away.algebraMap_isUnit _)
  have he : (orbitPairLocalization E b r v i j p hp).toRingHom ∘
      (fun a => algebraMap _ (coordinateLocalization E b r v p)
        (RepresentationOrbit.coefficients E b r v a)) = orbitOverlapCoordinates E b r v i j :=
    funext (fun l => orbitPairLocalization_coefficient E b r v i j p l hp)
  exact (congrFun hn l).symm.trans (congrFun (ratios_congr he p _ hp) l)

/-- Source-open chart restriction through the target pair open. -/
theorem orbitSourcePair_chart_restriction (i j p q : Fin n)
    (hp : IsUnit (orbitOverlapCoordinates E b r v i j p))
    (hq : IsUnit (orbitOverlapCoordinates E b r v i j q)) :
    E.left.homOfLE (orbitSourcePair_le E b r v i j p hp) ≫ orbitSourceOpenChart E b r v p =
    (orbitSourcePairIso E b r v i j).hom ≫
      (affineMap (overlapEvaluation (orbitOverlapCoordinates E b r v i j) p q hp hq)).left ≫
      (localizationInclusion (k := k) (coordinate (k := k) p q)).left := by
  rw [← orbitSourcePair_restriction E b r v i j p hp]
  simp only [Category.assoc,orbitSourceOpenChart_recover]
  have hc := congrArg (fun f => (affineMap f).left) (orbitPair_restricts_chart E b r v i j p q hp hq)
  rw [affineMap_comp,affineMap_comp] at hc
  exact congrArg (fun f => (orbitSourcePairIso E b r v i j).hom ≫ f) hc

/-- Same earlier left overlap evaluation on the intersection. -/
def orbitSourcePairChart (i j : Fin n) :=
  (orbitSourcePairIso E b r v i j).hom ≫ (affineMap (orbitOverlapEvaluation E b r v i j)).left

/-- Same earlier opposite evaluation,still on D(a_i*a_j). -/
def orbitSourcePairOppositeChart (i j : Fin n) :=
  (orbitSourcePairIso E b r v i j).hom ≫ (affineMap (orbitOppositeOverlapEvaluation E b r v i j)).left

/-- Exact transition equality on source intersection. -/
theorem orbitSourcePair_transition (i j : Fin n) :
    orbitSourcePairChart E b r v i j ≫ (overlapSchemeIso (k := k) i j).hom.left =
      orbitSourcePairOppositeChart E b r v i j := by
  have hc := congrArg (fun f => f.left) (orbitOverlap_scheme_triangle E b r v i j)
  exact (Category.assoc _ _ _).trans
    (congrArg (fun f => (orbitSourcePairIso E b r v i j).hom ≫ f) hc)

/-- Left restriction, with the needed coefficient units derived internally. -/
theorem orbitSourcePair_chart_left (i j : Fin n) :
    E.left.homOfLE (orbitSourcePair_le E b r v i j i (orbitOverlap_left_unit E b r v i j)) ≫
      orbitSourceOpenChart E b r v i =
    orbitSourcePairChart E b r v i j ≫ (localizationInclusion (k := k) (coordinate (k := k) i j)).left :=
  (orbitSourcePair_chart_restriction E b r v i j i j
    (orbitOverlap_left_unit E b r v i j) (orbitOverlap_right_unit E b r v i j)).trans
    (Category.assoc _ _ _).symm

/-- Right restriction on same source open, with no swapped-source replacement. -/
theorem orbitSourcePair_chart_right (i j : Fin n) :
    E.left.homOfLE (orbitSourcePair_le E b r v i j j (orbitOverlap_right_unit E b r v i j)) ≫
      orbitSourceOpenChart E b r v j =
    orbitSourcePairOppositeChart E b r v i j ≫ (localizationInclusion (k := k) (coordinate (k := k) j i)).left :=
  (orbitSourcePair_chart_restriction E b r v i j j i
    (orbitOverlap_right_unit E b r v i j) (orbitOverlap_left_unit E b r v i j)).trans
    (Category.assoc _ _ _).symm

/-- Exact inverse image of target pair-coordinate open under same old chart map. -/
theorem orbitChart_preimage_pair (i j : Fin n) :
    (orbitChartMorphism E b r v i).left ⁻¹ᵁ
        (PrimeSpectrum.basicOpen (coordinate (k := k) i j)) =
    PrimeSpectrum.basicOpen (algebraMap _ (coordinateLocalization E b r v i)
      (RepresentationOrbit.coefficients E b r v j)) := by
  change PrimeSpectrum.basicOpen (orbitChartEvaluation E b r v i (coordinate (k := k) i j)) = _
  change PrimeSpectrum.basicOpen
    (evaluate (fun l => algebraMap _ (coordinateLocalization E b r v i)
      (RepresentationOrbit.coefficients E b r v l)) i (IsLocalization.Away.algebraMap_isUnit _)
      (coordinate (k := k) i j)) = _
  rw [evaluate_coordinate]
  exact ratios_basicOpen _ i j _

/-- Target pair open pulls back to exact source intersection on its chart. -/
theorem orbitSourceOpenChart_preimage_pair (i j : Fin n) :
    orbitSourceOpenChart E b r v i ⁻¹ᵁ (PrimeSpectrum.basicOpen (coordinate (k := k) i j)) =
      (orbitSourceOpen E b r v i).ι ⁻¹ᵁ orbitSourceOpen E b r v j := by
  calc
    _ = (orbitSourceOpenIso E b r v i).hom ⁻¹ᵁ
        ((orbitChartMorphism E b r v i).left ⁻¹ᵁ PrimeSpectrum.basicOpen (coordinate (k := k) i j)) :=
      Scheme.Hom.comp_preimage (orbitSourceOpenIso E b r v i).hom (orbitChartMorphism E b r v i).left _
    _ = (orbitSourceOpenIso E b r v i).hom ⁻¹ᵁ
        PrimeSpectrum.basicOpen (algebraMap _ (coordinateLocalization E b r v i)
          (RepresentationOrbit.coefficients E b r v j)) :=
      congrArg (fun U : (affine (A := k) (coordinateLocalization E b r v i)).left.Opens =>
        (orbitSourceOpenIso E b r v i).hom ⁻¹ᵁ U) (orbitChart_preimage_pair E b r v i j)
    _ = (orbitSourceOpen E b r v i).ι ⁻¹ᵁ orbitSourceOpen E b r v j :=
      principalOpenIso_preimage (k := k) E
        (RepresentationOrbit.coefficients E b r v i) (RepresentationOrbit.coefficients E b r v j)

end LocalDensityMass.RepresentationProjectiveCharts
