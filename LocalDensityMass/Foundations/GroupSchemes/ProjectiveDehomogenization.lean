import LocalDensityMass.Foundations.GroupSchemes.ProjectiveHomogeneousEvaluation

/-! Exact dehomogenization into the ordinary polynomial localization.
No substitute degree-zero ring or projective model is defined. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Module
open scoped BigOperators
universe u
namespace LocalDensityMass.RepresentationProjectiveCharts
open PrimitiveProjectiveChart AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k] {n : ℕ}

abbrev standardPolynomialLocalization (i : Fin n) :=
  Localization.Away (MvPolynomial.X (R := k) i)

def standardPolynomialCoordinates (i j : Fin n) : standardPolynomialLocalization (k := k) i :=
  algebraMap (MvPolynomial (Fin n) k) _ (MvPolynomial.X j)

/-- Same quotient chart evaluated at the universal localized coordinates. -/
def standardChartMap (i : Fin n) : chartRing (k := k) i →ₐ[k] standardPolynomialLocalization (k := k) i :=
  evaluate (standardPolynomialCoordinates i) i (IsLocalization.Away.algebraMap_isUnit _)

/-- The polynomial localization map is injective. Only the source polynomial ring is a domain. -/
theorem standardPolynomialLocalization_injective (i : Fin n) :
    Function.Injective (algebraMap (MvPolynomial (Fin n) k) (standardPolynomialLocalization (k := k) i)) :=
  IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors (MvPolynomial.X_ne_zero i))

/-- Universal localized polynomial evaluation retains the entire polynomial. -/
theorem standardPolynomialCoordinates_aeval (i : Fin n) (p : MvPolynomial (Fin n) k) :
    MvPolynomial.aeval (standardPolynomialCoordinates (k := k) i) p =
      algebraMap _ (standardPolynomialLocalization (k := k) i) p := by
  have h : MvPolynomial.aeval (standardPolynomialCoordinates (k := k) i) =
      IsScalarTower.toAlgHom k (MvPolynomial (Fin n) k) (standardPolynomialLocalization (k := k) i) := by
    apply MvPolynomial.algHom_ext
    intro j
    simp only [MvPolynomial.aeval_X]
    rfl
  exact congrArg (fun f : MvPolynomial (Fin n) k →ₐ[k] standardPolynomialLocalization (k := k) i => f p) h

/-- Every homogeneous numerator has its fraction value. -/
theorem standardChartMap_homogeneous (i : Fin n) (p : MvPolynomial (Fin n) k)
    {d : ℕ} (hp : p.IsHomogeneous d) :
    standardChartMap (k := k) i (Ideal.Quotient.mkₐ k (chartIdeal i) p) =
      algebraMap _ (standardPolynomialLocalization (k := k) i) p *
        (inverse (standardPolynomialCoordinates (k := k) i i) (IsLocalization.Away.algebraMap_isUnit _))^d := by
  refine (evaluate_homogeneous (standardPolynomialCoordinates (k := k) i) i
    (IsLocalization.Away.algebraMap_isUnit _) p hp).trans ?_
  exact congrArg (fun a => a * (inverse (standardPolynomialCoordinates (k := k) i i)
    (IsLocalization.Away.algebraMap_isUnit _))^d) (standardPolynomialCoordinates_aeval i p)

/-- Homogeneous numerator zero detection is on the whole localization, not points. -/
theorem standardChartMap_homogeneous_zero (i : Fin n) (p : MvPolynomial (Fin n) k)
    {d : ℕ} (hp : p.IsHomogeneous d)
    (h : standardChartMap (k := k) i (Ideal.Quotient.mkₐ k (chartIdeal i) p) = 0) : p=0 := by
  apply standardPolynomialLocalization_injective (k := k) i
  have he := evaluate_homogeneous_clear (standardPolynomialCoordinates (k := k) i) i
    (IsLocalization.Away.algebraMap_isUnit _) p hp
  change (standardPolynomialCoordinates (k := k) i i)^d *
    standardChartMap (k := k) i (Ideal.Quotient.mkₐ k (chartIdeal i) p) = _ at he
  rw [h,mul_zero] at he
  rw [map_zero]
  exact (standardPolynomialCoordinates_aeval (k := k) i p).symm.trans he.symm

/-- Homogeneous padding is a finite polynomial in the same variables. -/
def homogenizeAt (i : Fin n) (p : MvPolynomial (Fin n) k) : MvPolynomial (Fin n) k :=
  ∑ s ∈ p.support,MvPolynomial.monomial s (p.coeff s) *
    MvPolynomial.X i ^ (p.totalDegree - s.degree)

theorem homogenizeAt_homogeneous (i : Fin n) (p : MvPolynomial (Fin n) k) :
    (homogenizeAt i p).IsHomogeneous p.totalDegree := by
  classical
  apply MvPolynomial.IsHomogeneous.sum
  intro s hs
  have hd : s.degree ≤ p.totalDegree := MvPolynomial.le_totalDegree hs
  have h := (MvPolynomial.isHomogeneous_monomial (p.coeff s) (rfl : s.degree=s.degree)).mul
    (MvPolynomial.isHomogeneous_X_pow (R := k) i (p.totalDegree-s.degree))
  simpa only [Nat.add_sub_of_le hd] using h

/-- Setting the same coordinate to1 retains the entire arbitrary polynomial class. -/
theorem homogenizeAt_class (i : Fin n) (p : MvPolynomial (Fin n) k) :
    Ideal.Quotient.mkₐ k (chartIdeal i) (homogenizeAt i p) =
      Ideal.Quotient.mkₐ k (chartIdeal i) p := by
  classical
  unfold homogenizeAt
  simp only [map_sum,map_mul,map_pow]
  have hi : Ideal.Quotient.mkₐ k (chartIdeal i) (MvPolynomial.X i) = 1 := coordinate_self i
  simp only [hi,one_pow,mul_one]
  rw [← map_sum,MvPolynomial.support_sum_monomial_coeff]

/-- Every quotient element has an homogeneous representative. -/
theorem exists_homogeneous_representative (i : Fin n) (x : chartRing (k := k) i) :
    ∃ (p : MvPolynomial (Fin n) k) (d : ℕ),p.IsHomogeneous d ∧
      Ideal.Quotient.mkₐ k (chartIdeal i) p = x := by
  obtain ⟨p,hp⟩ := Ideal.Quotient.mk_surjective x
  exact ⟨homogenizeAt i p,p.totalDegree,homogenizeAt_homogeneous i p,(homogenizeAt_class i p).trans hp⟩

/-- Injectivity of the whole quotient chart map, without a supplied homogeneous basis/representative. -/
theorem standardChartMap_injective (i : Fin n) : Function.Injective (standardChartMap (k := k) i) := by
  apply (injective_iff_map_eq_zero (standardChartMap (k := k) i)).mpr
  intro x hx
  obtain ⟨p,d,hp,he⟩ := exists_homogeneous_representative (k := k) i x
  have h0 := standardChartMap_homogeneous_zero i p hp (he ▸ hx)
  rw [← he,h0,map_zero]
  rfl

/-- Equality of ordinary homogeneous fractions is EXACTLY equality in same quotient chart. -/
theorem homogeneous_fraction_eq_iff (i : Fin n) (p q : MvPolynomial (Fin n) k)
    {d e : ℕ} (hp : p.IsHomogeneous d) (hq : q.IsHomogeneous e) :
    algebraMap _ (standardPolynomialLocalization (k := k) i) p *
        (inverse (standardPolynomialCoordinates (k := k) i i) (IsLocalization.Away.algebraMap_isUnit _))^d =
      algebraMap _ (standardPolynomialLocalization (k := k) i) q *
        (inverse (standardPolynomialCoordinates (k := k) i i) (IsLocalization.Away.algebraMap_isUnit _))^e ↔
      Ideal.Quotient.mkₐ k (chartIdeal i) p = Ideal.Quotient.mkₐ k (chartIdeal i) q := by
  rw [← standardChartMap_homogeneous i p hp,← standardChartMap_homogeneous i q hq]
  exact (standardChartMap_injective i).eq_iff

/-- Exact image in the same ordinary localization, without defining a replacement homogeneous ring. -/
theorem standardChartMap_range (i : Fin n) :
    Set.range (standardChartMap (k := k) i) =
      {x | ∃ (p : MvPolynomial (Fin n) k) (d : ℕ),p.IsHomogeneous d ∧
        x = algebraMap _ (standardPolynomialLocalization (k := k) i) p *
          (inverse (standardPolynomialCoordinates (k := k) i i) (IsLocalization.Away.algebraMap_isUnit _))^d} := by
  ext x
  constructor
  · rintro ⟨c,rfl⟩
    obtain ⟨p,d,hp,he⟩ := exists_homogeneous_representative (k := k) i c
    exact ⟨p,d,hp,(congrArg (standardChartMap (k := k) i) he).symm.trans
      (standardChartMap_homogeneous i p hp)⟩
  · rintro ⟨p,d,hp,rfl⟩
    exact ⟨Ideal.Quotient.mkₐ k (chartIdeal i) p,standardChartMap_homogeneous i p hp⟩

/-- Universal localization evaluation at any unit coordinate. No grading premise. -/
def standardChartLift {R : Type u} [CommRing R] [Algebra k R]
    (v : Fin n → R) (i : Fin n) (hi : IsUnit (v i)) :
    standardPolynomialLocalization (k := k) i →ₐ[k] R :=
  IsLocalization.Away.liftAlgHom (MvPolynomial.X i) (f := MvPolynomial.aeval v)
    (by simpa only [MvPolynomial.aeval_X] using hi)

/-- The whole polynomial numerator is retained by this localization lift. -/
theorem standardChartLift_polynomial {R : Type u} [CommRing R] [Algebra k R]
    (v : Fin n → R) (i : Fin n) (hi : IsUnit (v i)) (p : MvPolynomial (Fin n) k) :
    standardChartLift (k := k) v i hi
        (algebraMap _ (standardPolynomialLocalization (k := k) i) p) = MvPolynomial.aeval v p :=
  IsLocalization.Away.lift_eq (MvPolynomial.X i)
    (show IsUnit (MvPolynomial.aeval v (MvPolynomial.X i)) from by
      simpa only [MvPolynomial.aeval_X] using hi) p

/-- Exact entire quotient-map factorization over every receiving algebra,including zero/nonreduced. -/
theorem standardChartLift_triangle {R : Type u} [CommRing R] [Algebra k R]
    (v : Fin n → R) (i : Fin n) (hi : IsUnit (v i)) :
    (standardChartLift (k := k) v i hi).comp (standardChartMap i) = evaluate v i hi := by
  simpa only [standardChartMap,Function.comp_def,standardPolynomialCoordinates,
    standardChartLift_polynomial,MvPolynomial.aeval_X] using
    (evaluate_natural (standardChartLift (k := k) v i hi) (standardPolynomialCoordinates i) i
      (IsLocalization.Away.algebraMap_isUnit _))

variable (E : Over (NaiveOrthogonal.Base (A := k))) [GrpObj E]
  {V : Type u} [AddCommGroup V] [Module k V] (basis : Basis (Fin n) k V)
  (r : SchemeLinear.Representation E basis) (v : Fin n → k)

/-- The orbit coefficient evaluation lifts from the same ordinary localization. -/
def orbitStandardChartLift (i : Fin n) :
    standardPolynomialLocalization (k := k) i →ₐ[k] coordinateLocalization E basis r v i :=
  standardChartLift (fun l => algebraMap _ (coordinateLocalization E basis r v i)
    (RepresentationOrbit.coefficients E basis r v l)) i (IsLocalization.Away.algebraMap_isUnit _)

/-- Same old chart evaluation factors as an entire AlgHom equality. -/
theorem orbitStandardChart_triangle (i : Fin n) :
    (orbitStandardChartLift E basis r v i).comp (standardChartMap (k := k) i) =
      orbitChartEvaluation E basis r v i := standardChartLift_triangle _ _ _

/-- The affine scheme chart map has the exact factorization. -/
theorem orbitStandardChart_scheme_triangle (i : Fin n) :
    affineMap (orbitStandardChartLift E basis r v i) ≫ affineMap (standardChartMap (k := k) i) =
      orbitChartMorphism E basis r v i := by
  rw [← affineMap_comp,orbitStandardChart_triangle]
  rfl

end LocalDensityMass.RepresentationProjectiveCharts
