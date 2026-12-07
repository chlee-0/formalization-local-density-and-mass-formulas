import LocalDensityMass.Foundations.Unipotence.ProjectiveChartCocycleOrbit
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! Whole homogeneous numerators on same ratio charts.
The homogeneous-localization/Proj import boundary remains separate. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Module
open scoped BigOperators
universe u
namespace LocalDensityMass.RepresentationProjectiveCharts
open PrimitiveProjectiveChart AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] {n : ℕ}

/-- Homogeneous scaling,over every receiving ring,from the support degrees. -/
theorem homogeneous_aeval_smul {R : Type u} [CommRing R] [Algebra k R]
    (p : MvPolynomial (Fin n) k) {d : ℕ} (hp : p.IsHomogeneous d)
    (c : R) (v : Fin n → R) :
    MvPolynomial.aeval (c • v) p = c^d * MvPolynomial.aeval v p := by
  classical
  simp only [MvPolynomial.aeval_def,MvPolynomial.eval₂_eq,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  simp only [Pi.smul_apply,smul_eq_mul,mul_pow,Finset.prod_mul_distrib]
  rw [Finset.prod_pow_eq_pow_sum,← hp.degree_eq_sum_deg_support hs]
  ring

/-- The entire quotient polynomial still evaluates by the same normalized vector. -/
theorem evaluate_mk {R : Type u} [CommRing R] [Algebra k R]
    (v : Fin n → R) (i : Fin n) (hi : IsUnit (v i)) (p : MvPolynomial (Fin n) k) :
    evaluate (k := k) v i hi (Ideal.Quotient.mkₐ k (chartIdeal i) p) =
      MvPolynomial.aeval (ratios v i hi) p :=
  Ideal.Quotient.lift_mk (chartIdeal (k := k) i)
    (MvPolynomial.aeval (ratios v i hi)).toRingHom (chartIdeal_le_ker v i hi)

/-- Exact homogeneous numerator divided by the unit coordinate power. -/
theorem evaluate_homogeneous {R : Type u} [CommRing R] [Algebra k R]
    (v : Fin n → R) (i : Fin n) (hi : IsUnit (v i))
    (p : MvPolynomial (Fin n) k) {d : ℕ} (hp : p.IsHomogeneous d) :
    evaluate (k := k) v i hi (Ideal.Quotient.mkₐ k (chartIdeal i) p) =
      MvPolynomial.aeval v p * (inverse (v i) hi)^d := by
  rw [evaluate_mk]
  have hv : ratios v i hi = inverse (v i) hi • v := by
    funext j
    exact mul_comm _ _
  rw [hv,homogeneous_aeval_smul p hp,mul_comm]

/-- Clearing the denominator retains the whole homogeneous numerator. -/
theorem evaluate_homogeneous_clear {R : Type u} [CommRing R] [Algebra k R]
    (v : Fin n → R) (i : Fin n) (hi : IsUnit (v i))
    (p : MvPolynomial (Fin n) k) {d : ℕ} (hp : p.IsHomogeneous d) :
    (v i)^d * evaluate (k := k) v i hi (Ideal.Quotient.mkₐ k (chartIdeal i) p) =
      MvPolynomial.aeval v p := by
  rw [evaluate_homogeneous v i hi p hp,mul_left_comm,← mul_pow,mul_inverse,one_pow,mul_one]

/-- Whole polynomial evaluation is natural under every receiving algebra map. -/
theorem homogeneous_aeval_natural {R S : Type u} [CommRing R] [CommRing S]
    [Algebra k R] [Algebra k S] (f : R →ₐ[k] S) (v : Fin n → R)
    (p : MvPolynomial (Fin n) k) :
    MvPolynomial.aeval (f ∘ v) p = f (MvPolynomial.aeval v p) := by
  have h : MvPolynomial.aeval (f ∘ v) = f.comp (MvPolynomial.aeval v) := by
    apply MvPolynomial.algHom_ext
    intro l
    simp
  exact congrArg (fun g : MvPolynomial (Fin n) k →ₐ[k] S => g p) h

/-- Any algebra map out of the quotient retains every polynomial numerator. -/
theorem aeval_coordinate_map {R : Type u} [CommRing R] [Algebra k R]
    (i : Fin n) (f : chartRing (k := k) i →ₐ[k] R) (p : MvPolynomial (Fin n) k) :
    MvPolynomial.aeval (fun l => f (coordinate i l)) p =
      f (Ideal.Quotient.mkₐ k (chartIdeal i) p) := by
  have h : MvPolynomial.aeval (fun l => f (coordinate i l)) =
      f.comp (Ideal.Quotient.mkₐ k (chartIdeal i)) := by
    apply MvPolynomial.algHom_ext
    intro l
    simp only [MvPolynomial.aeval_X,AlgHom.comp_apply]
    rfl
  exact congrArg (fun g : MvPolynomial (Fin n) k →ₐ[k] R => g p) h

/-- The same old pair transition has the exact degree-zero homogeneous fraction formula. -/
theorem transition_homogeneous (i j : Fin n) (p : MvPolynomial (Fin n) k)
    {d : ℕ} (hp : p.IsHomogeneous d) :
    transition (k := k) i j
        (algebraMap (chartRing (k := k) j) (overlapRing (k := k) j i)
          (Ideal.Quotient.mkₐ k (chartIdeal j) p)) =
      algebraMap (chartRing (k := k) i) (overlapRing (k := k) i j)
        (Ideal.Quotient.mkₐ k (chartIdeal i) p) *
          (inverse (overlapCoordinate (k := k) i j j) (overlapCoordinate_unit i j))^d := by
  change IsLocalization.Away.lift (coordinate (k := k) j i)
    (transitionBase_denominator_unit (k := k) i j) _ = _
  refine (IsLocalization.Away.lift_eq (coordinate (k := k) j i)
    (transitionBase_denominator_unit (k := k) i j) (Ideal.Quotient.mkₐ k (chartIdeal j) p)).trans ?_
  refine (evaluate_homogeneous (k := k) (overlapCoordinate i j) j (overlapCoordinate_unit i j) p hp).trans ?_
  exact congrArg (fun a => a * (inverse (overlapCoordinate (k := k) i j j)
    (overlapCoordinate_unit i j))^d)
    (aeval_coordinate_map i (IsScalarTower.toAlgHom k (chartRing (k := k) i)
      (overlapRing (k := k) i j)) p)

/-- The same old triple transition retains the homogeneous fraction formula. -/
theorem tripleTransition_homogeneous (t : Fin 3 → Fin n) (a b : Fin 3)
    (p : MvPolynomial (Fin n) k) {d : ℕ} (hp : p.IsHomogeneous d) :
    tripleTransition (k := k) t a b
        (algebraMap (chartRing (k := k) (t b)) (tripleRing (k := k) t b)
          (Ideal.Quotient.mkₐ k (chartIdeal (t b)) p)) =
      algebraMap (chartRing (k := k) (t a)) (tripleRing (k := k) t a)
        (Ideal.Quotient.mkₐ k (chartIdeal (t a)) p) *
          (inverse (tripleCoordinate (k := k) t a (t b)) (tripleCoordinate_unit t a b))^d := by
  change IsLocalization.Away.lift (tripleDenominator (k := k) t b)
    (tripleEvaluation_denominator_unit t b (tripleCoordinate t a) (tripleCoordinate_unit t a)) _ = _
  refine (IsLocalization.Away.lift_eq (tripleDenominator (k := k) t b)
    (tripleEvaluation_denominator_unit t b (tripleCoordinate t a) (tripleCoordinate_unit t a))
    (Ideal.Quotient.mkₐ k (chartIdeal (t b)) p)).trans ?_
  refine (evaluate_homogeneous (k := k) (tripleCoordinate t a) (t b) (tripleCoordinate_unit t a b) p hp).trans ?_
  exact congrArg (fun c => c * (inverse (tripleCoordinate (k := k) t a (t b))
    (tripleCoordinate_unit t a b))^d)
    (aeval_coordinate_map (t a) (IsScalarTower.toAlgHom k (chartRing (k := k) (t a))
      (tripleRing (k := k) t a)) p)

variable (E : Over (NaiveOrthogonal.Base (A := k))) [GrpObj E]
  {V : Type u} [AddCommGroup V] [Module k V] (basis : Basis (Fin n) k V)
  (r : SchemeLinear.Representation E basis) (v : Fin n → k)

/-- Same orbit chart evaluates every homogeneous numerator with its denominator. -/
theorem orbitChart_homogeneous (i : Fin n) (p : MvPolynomial (Fin n) k)
    {d : ℕ} (hp : p.IsHomogeneous d) :
    orbitChartEvaluation E basis r v i (Ideal.Quotient.mkₐ k (chartIdeal i) p) =
      algebraMap _ (coordinateLocalization E basis r v i)
        (MvPolynomial.aeval (RepresentationOrbit.coefficients E basis r v) p) *
      (inverse (algebraMap _ (coordinateLocalization E basis r v i)
        (RepresentationOrbit.coefficients E basis r v i))
        (IsLocalization.Away.algebraMap_isUnit _))^d := by
  change evaluate (k := k) _ i _ _ = _
  rw [evaluate_homogeneous _ _ _ p hp]
  exact congrArg (fun a => a * (inverse (algebraMap _ (coordinateLocalization E basis r v i)
    (RepresentationOrbit.coefficients E basis r v i)) (IsLocalization.Away.algebraMap_isUnit _))^d)
    (homogeneous_aeval_natural
      (IsScalarTower.toAlgHom k (NaiveOrthogonal.globalRing E) (coordinateLocalization E basis r v i))
      (RepresentationOrbit.coefficients E basis r v) p)

/-- Cleared formula for same whole numerator, no unlocalized cancellation. -/
theorem orbitChart_homogeneous_clear (i : Fin n) (p : MvPolynomial (Fin n) k)
    {d : ℕ} (hp : p.IsHomogeneous d) :
    (algebraMap _ (coordinateLocalization E basis r v i)
        (RepresentationOrbit.coefficients E basis r v i))^d *
      orbitChartEvaluation E basis r v i (Ideal.Quotient.mkₐ k (chartIdeal i) p) =
      algebraMap _ (coordinateLocalization E basis r v i)
        (MvPolynomial.aeval (RepresentationOrbit.coefficients E basis r v) p) := by
  rw [orbitChart_homogeneous E basis r v i p hp,mul_left_comm,← mul_pow,mul_inverse,one_pow,mul_one]

/-- Every receiving algebra map retains the homogeneous-numerator chart formula. -/
theorem orbitChart_homogeneous_natural {R : Type u} [CommRing R] [Algebra k R]
    (i : Fin n) (f : coordinateLocalization E basis r v i →ₐ[k] R)
    (p : MvPolynomial (Fin n) k) {d : ℕ} (hp : p.IsHomogeneous d) :
    f (orbitChartEvaluation E basis r v i (Ideal.Quotient.mkₐ k (chartIdeal i) p)) =
      MvPolynomial.aeval (fun l => f (algebraMap _ (coordinateLocalization E basis r v i)
        (RepresentationOrbit.coefficients E basis r v l))) p *
      (inverse (f (algebraMap _ (coordinateLocalization E basis r v i)
        (RepresentationOrbit.coefficients E basis r v i)))
        ((IsLocalization.Away.algebraMap_isUnit _).map f.toRingHom))^d := by
  have h := congrArg (fun g : chartRing (k := k) i →ₐ[k] R => g (Ideal.Quotient.mkₐ k (chartIdeal i) p))
    (evaluate_natural f (fun l => algebraMap _ (coordinateLocalization E basis r v i)
      (RepresentationOrbit.coefficients E basis r v l)) i (IsLocalization.Away.algebraMap_isUnit _))
  exact h.trans (evaluate_homogeneous _ i _ p hp)

end LocalDensityMass.RepresentationProjectiveCharts
