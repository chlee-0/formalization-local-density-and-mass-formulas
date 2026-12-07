import LocalDensityMass.Foundations.HopfAlgebras.PrimitiveProjectiveChart
import LocalDensityMass.Foundations.Representations.RepresentationProjectiveOrbit

/-! Affine unit-coordinate chart schemes and orbit maps.
Proj identification/gluing is separate and unclaimed. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Module
universe u
namespace LocalDensityMass.RepresentationProjectiveCharts
open AffineEtaleReduction PrimitiveProjectiveChart
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] {n : ℕ}

/-- The unit-coordinate affine chart relation. -/
def chartIdeal (i : Fin n) : Ideal (MvPolynomial (Fin n) k) :=
  Ideal.span {MvPolynomial.X i - 1}

def chartRing (i : Fin n) := MvPolynomial (Fin n) k ⧸ chartIdeal (k := k) i
instance (i : Fin n) : CommRing (chartRing (k := k) i) := inferInstanceAs (CommRing (_ ⧸ _))
instance (i : Fin n) : Algebra k (chartRing (k := k) i) := inferInstanceAs (Algebra k (_ ⧸ _))

/-- Quotient coordinate, not a supplied chart parameter. -/
def coordinate (i j : Fin n) : chartRing (k := k) i :=
  Ideal.Quotient.mkₐ k (chartIdeal i) (MvPolynomial.X j)

/-- Whole normalized evaluation kills the entire unit-coordinate ideal. -/
theorem chartIdeal_le_ker {R : Type u} [CommRing R] [Algebra k R]
    (v : Fin n → R) (i : Fin n) (hi : IsUnit (v i)) :
    chartIdeal (k := k) i ≤ RingHom.ker (MvPolynomial.aeval (ratios v i hi)).toRingHom := by
  apply Ideal.span_le.mpr
  rintro x rfl
  change MvPolynomial.aeval (ratios v i hi) (MvPolynomial.X i - 1) = 0
  simp only [map_sub,MvPolynomial.aeval_X,map_one,ratios_self,sub_self]

/-- Coordinate ratios give a map from the whole quotient chart ring. -/
def evaluate {R : Type u} [CommRing R] [Algebra k R]
    (v : Fin n → R) (i : Fin n) (hi : IsUnit (v i)) : chartRing (k := k) i →ₐ[k] R :=
  Ideal.Quotient.liftₐ (chartIdeal i) (MvPolynomial.aeval (ratios v i hi)) (chartIdeal_le_ker v i hi)

theorem evaluate_coordinate {R : Type u} [CommRing R] [Algebra k R]
    (v : Fin n → R) (i : Fin n) (hi : IsUnit (v i)) (j : Fin n) :
    evaluate (k := k) v i hi (coordinate i j) = ratios v i hi j := by
  change Ideal.Quotient.lift _ _ _ (Ideal.Quotient.mk _ (MvPolynomial.X j)) = _
  exact (Ideal.Quotient.lift_mk (chartIdeal (k := k) i)
    (MvPolynomial.aeval (ratios v i hi)).toRingHom
    (chartIdeal_le_ker v i hi)).trans (MvPolynomial.aeval_X _ _)

/-- A scalar algebra map retains every element of the quotient chart. -/
theorem evaluate_natural {R S : Type u} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
    (f : R →ₐ[k] S) (v : Fin n → R) (i : Fin n) (hi : IsUnit (v i)) :
    f.comp (evaluate (k := k) v i hi) = evaluate (f ∘ v) i (hi.map f.toRingHom) := by
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  intro j
  change f (evaluate v i hi (coordinate i j)) =
    evaluate (f ∘ v) i (hi.map f.toRingHom) (coordinate i j)
  rw [evaluate_coordinate,evaluate_coordinate]
  exact (congrFun (ratios_map f.toRingHom v i hi) j).symm

/-- Both quotient chart coordinate maps satisfy the exact entire overlap equations. -/
theorem evaluate_overlap {R : Type u} [CommRing R] [Algebra k R]
    (v : Fin n → R) (i j : Fin n) (hi : IsUnit (v i)) (hj : IsUnit (v j)) (l : Fin n) :
    evaluate (k := k) v i hi (coordinate i l) =
      evaluate (k := k) v i hi (coordinate i j) * evaluate (k := k) v j hj (coordinate j l) := by
  rw [evaluate_coordinate,evaluate_coordinate,evaluate_coordinate]
  exact congrFun (overlap v i j hi hj) l

variable (E : Over (NaiveOrthogonal.Base (A := k))) [GrpObj E]
  {V : Type u} [AddCommGroup V] [Module k V] (b : Basis (Fin n) k V)
  (r : SchemeLinear.Representation E b) (v : Fin n → k)

/-- The localization of the same whole orbit coefficient. -/
abbrev coordinateLocalization (i : Fin n) :=
  Localization.Away (RepresentationOrbit.coefficients E b r v i)

/-- Chart coordinates over this exact localization. -/
def orbitChartEvaluation (i : Fin n) : chartRing (k := k) i →ₐ[k] coordinateLocalization E b r v i :=
  evaluate (fun j => algebraMap _ (coordinateLocalization E b r v i)
    (RepresentationOrbit.coefficients E b r v j)) i (IsLocalization.Away.algebraMap_isUnit _)

/-- An affine scheme chart map, with the full quotient chart relation. -/
def orbitChartMorphism (i : Fin n) :
    affine (A := k) (coordinateLocalization E b r v i) ⟶ affine (A := k) (chartRing (k := k) i) :=
  affineMap (orbitChartEvaluation E b r v i)

/-- Every quotient coordinate retains the localized ratio. -/
theorem orbitChart_coordinate (i j : Fin n) :
    coordinates _ (orbitChartMorphism E b r v i) (coordinate i j) =
      ratios (fun l => algebraMap _ (coordinateLocalization E b r v i)
        (RepresentationOrbit.coefficients E b r v l)) i
        (IsLocalization.Away.algebraMap_isUnit _) j :=
  by
    rw [orbitChartMorphism,coordinates_affineMap]
    exact evaluate_coordinate _ _ _ _

/-- The universal chart has coordinate1 internally,including zero localization. -/
theorem orbitChart_coordinate_self (i : Fin n) :
    coordinates _ (orbitChartMorphism E b r v i) (coordinate i i) = 1 := by
  rw [orbitChart_coordinate,ratios_self]

/-- Exact orbit-class equality on a common unit-coordinate chart. -/
theorem ratios_eq_iff_orbitClass_eq (hv : PrimitiveProjective.Primitive v)
    (X : Over (NaiveOrthogonal.Base (A := k))) (p q : X ⟶ E) (i : Fin n)
    (hp : IsUnit ((RepresentationOrbit.arrays E b r X p).matrix.mulVec (PrimitiveLine.extend _ v) i))
    (hq : IsUnit ((RepresentationOrbit.arrays E b r X q).matrix.mulVec (PrimitiveLine.extend _ v) i)) :
    ratios ((RepresentationOrbit.arrays E b r X p).matrix.mulVec (PrimitiveLine.extend _ v)) i hp =
      ratios ((RepresentationOrbit.arrays E b r X q).matrix.mulVec (PrimitiveLine.extend _ v)) i hq ↔
    RepresentationProjectiveOrbit.orbitClass E b r v hv X p =
      RepresentationProjectiveOrbit.orbitClass E b r v hv X q := by
  rw [RepresentationProjectiveOrbit.orbitClass_point,RepresentationProjectiveOrbit.orbitClass_point]
  exact ratios_eq_iff_point_eq _ _ _ _ i hp hq

end LocalDensityMass.RepresentationProjectiveCharts
