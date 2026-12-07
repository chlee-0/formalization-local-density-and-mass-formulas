import LocalDensityMass.Foundations.Unipotence.PolynomialCocycleRowRemoval
import Mathlib.Algebra.MvPolynomial.CommRing

/-! Degree control for the row correction,including zero rings and
zero coefficients. No degree bound is received as a certificate. -/
noncomputable section
open MvPolynomial Finsupp
namespace LocalDensityMass.PolynomialCocycleHalving
universe u v w
variable {R : Type u} [CommRing R]

theorem degree_variable_le {σ : Type v} (i : σ) :
    (X i : MvPolynomial σ R).totalDegree ≤ 1 := by
  have h := totalDegree_monomial_le (Finsupp.single i 1) (1 : R)
  simpa [← X_pow_eq_monomial,Function.id_def] using h

/-- A substitution with linear variable images does not raise degree. -/
theorem degree_linear_substitution {σ : Type v} {τ : Type w}
    (f : σ → MvPolynomial τ R) (hf : ∀ i, (f i).totalDegree ≤ 1)
    (p : MvPolynomial σ R) : (aeval f p).totalDegree ≤ p.totalDegree := by
  classical
  have hm (d : σ →₀ ℕ) (c : R) :
      (aeval f (monomial d c)).totalDegree ≤ d.sum (fun _ n => n) := by
    rw [aeval_monomial]
    change (C c * d.prod (fun i n => f i ^ n)).totalDegree ≤ _
    refine (totalDegree_mul _ _).trans ?_
    simp only [totalDegree_C,zero_add,Finsupp.prod,Finsupp.sum]
    refine (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (d i) (hf i))
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  exact totalDegree_finsetSum_le fun d hd => (hm d (p.coeff d)).trans (le_totalDegree hd)

theorem degree_line_le (x : PairRing (R := R)) (hx : x.totalDegree ≤ 1)
    (g : LineRing (R := R)) : (line x g).totalDegree ≤ g.totalDegree :=
  degree_linear_substitution (fun _ => x) (fun _ => hx) g

theorem pair_exponents (d : Fin 2 →₀ ℕ) :
    d = Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1) := by
  ext i
  fin_cases i <;> simp

theorem pair_weight (d : Fin 2 →₀ ℕ) : d.sum (fun _ n => n) = d 0 + d 1 := by
  rw [pair_exponents d]
  simp [Finsupp.sum_add_index]

/-- Moving one derivative exponent from y to x preserves monomial degree. -/
theorem degree_shift_derivative (p : PairRing (R := R)) :
    (X 0 * pderiv 1 p).totalDegree ≤ p.totalDegree := by
  classical
  have hm (d : Fin 2 →₀ ℕ) (c : R) :
      (X 0 * pderiv 1 (monomial d c : PairRing (R := R))).totalDegree ≤
        d.sum (fun _ n => n) := by
    by_cases hd : d 1 = 0
    · simp [pderiv_monomial,hd]
    · have he : (X 0 * pderiv 1 (monomial d c : PairRing (R := R))) =
          monomial (Finsupp.single 0 1 + (d - Finsupp.single 1 1)) (c * d 1) := by
        rw [pderiv_monomial,monomial_single_add]
        simp
      rw [he]
      refine (totalDegree_monomial_le _ _).trans ?_
      change (Finsupp.single 0 1 + (d - Finsupp.single 1 1)).sum (fun _ n => n) ≤
        d.sum (fun _ n => n)
      rw [pair_weight,pair_weight]
      simp only [Finsupp.add_apply,Finsupp.tsub_apply,Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
        Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)]
      omega
  conv_lhs => rw [p.as_sum]
  simp only [map_sum,Finset.mul_sum]
  exact totalDegree_finsetSum_le fun d hd => (hm d (p.coeff d)).trans (le_totalDegree hd)

theorem correction_as_unit_row (p : PairRing (R := R)) :
    rowCorrection p = rightZero (X 0 * pderiv 1 p) := by
  simp [rowCorrection,row,rightZero,sub]

theorem degree_rowCorrection (p : PairRing (R := R)) :
    (rowCorrection p).totalDegree ≤ p.totalDegree := by
  rw [correction_as_unit_row]
  refine (degree_linear_substitution (fun i : Fin 2 => if i = 0 then
    (X 0 : LineRing (R := R)) else 0) ?_ _).trans (degree_shift_derivative p)
  intro i
  split_ifs
  · exact degree_variable_le _
  · simp

theorem degree_coboundary (g : LineRing (R := R)) :
    (coboundary g).totalDegree ≤ g.totalDegree := by
  have hx := degree_variable_le (R := R) (0 : Fin 2)
  have hy := degree_variable_le (R := R) (1 : Fin 2)
  have hxy : (X 0 + X 1 : PairRing (R := R)).totalDegree ≤ 1 :=
    (totalDegree_add _ _).trans (max_le hx hy)
  exact (totalDegree_sub _ _).trans (max_le
    ((totalDegree_sub _ _).trans (max_le (degree_line_le _ hxy g) (degree_line_le _ hx g)))
    (degree_line_le _ hy g))

/-- Evaluation at the two zero coordinates, with the entire coefficient map. -/
theorem sub_zero_coefficient (q : PairRing (R := R)) :
    sub (0 : PairRing (R := R)) 0 q = C (q.coeff 0) := by
  unfold sub
  simp only [ite_self]
  rw [aeval_zero']
  rfl

/-- The scalar is the xy coefficient of the polynomial. -/
theorem rowScalar_coefficient (p : PairRing (R := R)) :
    rowScalar p = C (p.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)) := by
  have hx : pderiv 0 (row p) = sub (X 0 : LineRing (R := R)) 0 (pderiv 0 (pderiv 1 p)) := by
    simp [row,rightZero,pderiv_sub,pderiv_X,Pi.single_apply]
  unfold rowScalar
  rw [hx,map_sub]
  simp only [line,aeval_X,map_zero]
  rw [sub_zero_coefficient]
  simp [coeff_pderiv]

theorem degree_rowWitt (p : PairRing (R := R)) :
    (rowScalar p * X 0 * X 1).totalDegree ≤ p.totalDegree := by
  rw [rowScalar_coefficient]
  have he : (C (p.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)) * X 0 * X 1 :
      PairRing (R := R)) = monomial (Finsupp.single 0 1 + Finsupp.single 1 1)
        (p.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)) := by
    rw [monomial_add_single]
    simp [C_mul_X_eq_monomial]
  rw [he]
  by_cases hz : p.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) = 0
  · simp [hz]
  · exact (totalDegree_monomial_le _ _).trans (le_totalDegree (MvPolynomial.mem_support_iff.mpr hz))

/-- The whole correction has degree at most that of the polynomial. -/
theorem degree_rowResidual (p : PairRing (R := R)) :
    (rowResidual p).totalDegree ≤ p.totalDegree :=
  (totalDegree_sub _ _).trans (max_le
    ((totalDegree_sub _ _).trans (max_le le_rfl ((degree_coboundary _).trans (degree_rowCorrection p))))
    (degree_rowWitt p))

/-- Strict decrease uses the positive-degree gate,even when the residual is zero. -/
theorem degree_halved_residual_lt (h2 : (2 : R) = 0) (p : PairRing (R := R))
    (hc : defect p = 0) (hs : swap p = p) (hpos : 0 < p.totalDegree) :
    (PolynomialEvenDescent.contract (rowResidual p)).totalDegree < p.totalDegree := by
  have he := PolynomialEvenDescent.degree_contract h2 _ (residual_partials h2 p hc hs)
  have hb := degree_rowResidual p
  omega

/-- Normalized degree-zero inputs are ACTUALLY zero;no nonzero/degree assumption is hidden. -/
theorem normalized_degree_zero (p : PairRing (R := R)) (hr : rightZero p = 0)
    (hd : p.totalDegree = 0) : p = 0 := by
  have he := totalDegree_eq_zero_iff_eq_C.mp hd
  have hz := congrArg rightZero he
  rw [hr] at hz
  have h := congrArg constantCoeff hz
  simp [rightZero,sub] at h
  rw [he,h.symm]
  simp

/-- The constructed q carries a strict degree drop. -/
theorem smaller_after_row_removal (h2 : (2 : R) = 0) (p : PairRing (R := R))
    (hc : defect p = 0) (hs : swap p = p) (hl : leftZero p = 0)
    (hr : rightZero p = 0) (hpos : 0 < p.totalDegree) :
    ∃ q : PairRing (R := R),
      p = coboundary (rowCorrection p) + rowScalar p * X 0 * X 1 + expand 2 q ∧
      defect q = 0 ∧ swap q = q ∧ leftZero q = 0 ∧ rightZero q = 0 ∧
      q.totalDegree < p.totalDegree := by
  let r := rowResidual p
  have hp : ∀ i, pderiv i r = 0 := residual_partials h2 p hc hs
  refine ⟨PolynomialEvenDescent.contract r,?_,defect_contract h2 r hp (residual_defect p hc),
    swap_contract h2 r hp (residual_swap p hs),
    leftZero_contract h2 r hp (residual_leftZero p hl),
    rightZero_contract h2 r hp (residual_rightZero p hr),degree_halved_residual_lt h2 p hc hs hpos⟩
  rw [PolynomialEvenDescent.expand_contract h2 r hp]
  dsimp [r,rowResidual]
  ring
end LocalDensityMass.PolynomialCocycleHalving
