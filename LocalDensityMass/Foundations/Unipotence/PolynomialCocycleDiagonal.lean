import LocalDensityMass.Foundations.Unipotence.PolynomialCocycleDegree

/-! The diagonal detects the removed xy coefficient. No reducedness,
field or diagonal-cancellation certificate is used. -/
noncomputable section
open MvPolynomial Finsupp
namespace LocalDensityMass.PolynomialCocycleHalving
universe u
variable {R : Type u} [CommRing R]

theorem pair_monomial (d : Fin 2 →₀ ℕ) (c : R) :
    (monomial d c : PairRing (R := R)) = C c * X 0 ^ d 0 * X 1 ^ d 1 := by
  calc
    _ = monomial (Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1)) c :=
      congrArg (fun e => monomial e c) (pair_exponents d)
    _ = _ := by rw [monomial_add_single,← C_mul_X_pow_eq_monomial]

theorem rightZero_monomial (d : Fin 2 →₀ ℕ) (c : R) :
    rightZero (monomial d c) = if d 1 = 0 then monomial (Finsupp.single 0 (d 0)) c else 0 := by
  rw [pair_monomial]
  simp only [rightZero,map_mul,map_pow]
  by_cases h : d 1 = 0 <;> simp [rightZero,sub,h,C_mul_X_pow_eq_monomial]

theorem leftZero_monomial (d : Fin 2 →₀ ℕ) (c : R) :
    leftZero (monomial d c) = if d 0 = 0 then monomial (Finsupp.single 0 (d 1)) c else 0 := by
  rw [pair_monomial]
  simp only [leftZero,map_mul,map_pow]
  by_cases h : d 0 = 0 <;> simp [leftZero,sub,h,C_mul_X_pow_eq_monomial]

theorem diagonal_monomial (d : Fin 2 →₀ ℕ) (c : R) :
    diagonal (monomial d c) = monomial (Finsupp.single 0 (d 0 + d 1)) c := by
  rw [pair_monomial]
  simp only [diagonal,sub,map_mul,map_pow,aeval_C,aeval_X,ite_self]
  rw [mul_assoc,← pow_add,algebraMap_eq,C_mul_X_pow_eq_monomial]

theorem single_exponent_eq {σ : Type*} (i : σ) (m n : ℕ) :
    Finsupp.single i m = Finsupp.single i n ↔ m = n := by
  constructor
  · intro h
    have he := congrArg (fun e : σ →₀ ℕ => e i) h
    simpa using he
  · rintro rfl
    rfl

theorem rightZero_coefficient (p : PairRing (R := R)) (n : ℕ) :
    (rightZero p).coeff (Finsupp.single 0 n) = p.coeff (Finsupp.single 0 n) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => simpa only [rightZero,map_add,AddMonoidAlgebra.coeff_add,Finsupp.add_apply] using congrArg₂ (·+·) hp hq
  | monomial d c =>
    rw [rightZero_monomial]
    by_cases hd : d 1 = 0
    · have he : d = Finsupp.single 0 (d 0) := by
        ext i
        fin_cases i <;> simp [hd]
      rw [if_pos hd,he]
      simp [coeff_monomial,single_exponent_eq]
    · have he : d ≠ Finsupp.single 0 n := by
        intro h
        have h' := congrArg (fun e : Fin 2 →₀ ℕ => e 1) h
        simp at h'
        exact hd h'
      simp [hd,coeff_monomial,he]

theorem leftZero_coefficient (p : PairRing (R := R)) (n : ℕ) :
    (leftZero p).coeff (Finsupp.single 0 n) = p.coeff (Finsupp.single 1 n) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => simpa only [leftZero,map_add,AddMonoidAlgebra.coeff_add,Finsupp.add_apply] using congrArg₂ (·+·) hp hq
  | monomial d c =>
    rw [leftZero_monomial]
    by_cases hd : d 0 = 0
    · have he : d = Finsupp.single 1 (d 1) := by
        ext i
        fin_cases i <;> simp [hd]
      rw [if_pos hd,he]
      simp [coeff_monomial,single_exponent_eq]
    · have he : d ≠ Finsupp.single 1 n := by
        intro h
        have h' := congrArg (fun e : Fin 2 →₀ ℕ => e 0) h
        simp at h'
        exact hd h'
      simp [hd,coeff_monomial,he]

/-- Only the three total-degree-two monomials contribute to t². -/
theorem diagonal_coefficient_two (p : PairRing (R := R)) :
    (diagonal p).coeff (Finsupp.single 0 2) = p.coeff (Finsupp.single 0 2) +
      p.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) + p.coeff (Finsupp.single 1 2) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
    simp only [diagonal,map_add,AddMonoidAlgebra.coeff_add,Finsupp.add_apply] at *
    linear_combination hp + hq
  | monomial d c =>
    rw [diagonal_monomial]
    have h01 : (Finsupp.single 0 2 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 + Finsupp.single 1 1 := by
      intro he
      have he' := congrArg (fun e : Fin 2 →₀ ℕ => e 1) he
      norm_num at he'
    have h02 : (Finsupp.single 0 2 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 2 := by
      intro he
      have he' := congrArg (fun e : Fin 2 →₀ ℕ => e 0) he
      norm_num at he'
    have h12 : (Finsupp.single 0 1 + Finsupp.single 1 1 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 2 := by
      intro he
      have he' := congrArg (fun e : Fin 2 →₀ ℕ => e 0) he
      norm_num at he'
    by_cases h : d 0 + d 1 = 2
    · have hc : d 0 = 2 ∧ d 1 = 0 ∨ d 0 = 1 ∧ d 1 = 1 ∨ d 0 = 0 ∧ d 1 = 2 := by omega
      rcases hc with ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩
      all_goals rw [pair_exponents d]
      all_goals simp [ha,hb,coeff_monomial,single_exponent_eq,h01,h02,h12,Ne.symm h01,Ne.symm h02,Ne.symm h12]
    · have h0 : d ≠ Finsupp.single 0 2 := by
        intro he
        subst d
        simp at h
      have h1 : d ≠ Finsupp.single 0 1 + Finsupp.single 1 1 := by
        intro he
        subst d
        simp at h
      have h2 : d ≠ Finsupp.single 1 2 := by
        intro he
        subst d
        simp at h
      simp [coeff_monomial,← Finsupp.single_add,single_exponent_eq,h,h0,h1,h2]

/-- Both normalization equations and the diagonal kill the scalar. -/
theorem rowScalar_zero_of_diagonal (p : PairRing (R := R))
    (hl : leftZero p = 0) (hr : rightZero p = 0) (hd : diagonal p = 0) : rowScalar p = 0 := by
  have hx := congrArg (fun q : LineRing (R := R) => q.coeff (Finsupp.single 0 2)) hr
  have hy := congrArg (fun q : LineRing (R := R) => q.coeff (Finsupp.single 0 2)) hl
  have hz := congrArg (fun q : LineRing (R := R) => q.coeff (Finsupp.single 0 2)) hd
  rw [rightZero_coefficient] at hx
  rw [leftZero_coefficient] at hy
  rw [diagonal_coefficient_two] at hz
  simp only [AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply] at hx hy hz
  have ha : p.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) = 0 := by
    simpa only [hx,hy,zero_add,add_zero] using hz
  rw [rowScalar_coefficient,ha,map_zero]

/-- The correction has zero diagonal at2=0,including nilpotent coefficients. -/
theorem correction_diagonal (h2 : (2 : R) = 0) (p : PairRing (R := R)) :
    diagonal (coboundary (rowCorrection p)) = 0 := by
  simp only [diagonal,sub_coboundary]
  have hz : (X 0 + X 0 : LineRing (R := R)) = 0 := by
    have he := two_zero (τ := Fin 1) h2
    linear_combination (X 0 : LineRing (R := R)) * he
  rw [hz,correction_at_zero]
  have he := two_zero (τ := Fin 1) h2
  linear_combination -(line (X 0 : LineRing (R := R)) (rowCorrection p)) * he

theorem residual_diagonal (h2 : (2 : R) = 0) (p : PairRing (R := R))
    (hl : leftZero p = 0) (hr : rightZero p = 0) (hd : diagonal p = 0) :
    diagonal (rowResidual p) = 0 := by
  have ha := rowScalar_zero_of_diagonal p hl hr hd
  simp only [rowResidual,ha,zero_mul,sub_zero,diagonal,_root_.map_sub]
  change diagonal p - diagonal (coboundary (rowCorrection p)) = 0
  rw [hd,correction_diagonal h2,sub_self]

/-- The zero-diagonal cocycle has ONE smaller zero-diagonal cocycle,
without a supplied zero row,scalar,partial or degree certificate. -/
theorem smaller_zero_diagonal (h2 : (2 : R) = 0) (p : PairRing (R := R))
    (hc : defect p = 0) (hs : swap p = p) (hl : leftZero p = 0)
    (hr : rightZero p = 0) (hd : diagonal p = 0) (hpos : 0 < p.totalDegree) :
    ∃ q : PairRing (R := R), p = coboundary (rowCorrection p) + expand 2 q ∧
      defect q = 0 ∧ swap q = q ∧ leftZero q = 0 ∧ rightZero q = 0 ∧ diagonal q = 0 ∧
      q.totalDegree < p.totalDegree := by
  let r := rowResidual p
  have hp : ∀ i, pderiv i r = 0 := residual_partials h2 p hc hs
  refine ⟨PolynomialEvenDescent.contract r,?_,defect_contract h2 r hp (residual_defect p hc),
    swap_contract h2 r hp (residual_swap p hs),
    leftZero_contract h2 r hp (residual_leftZero p hl),
    rightZero_contract h2 r hp (residual_rightZero p hr),
    diagonal_contract h2 r hp (residual_diagonal h2 p hl hr hd),
    degree_halved_residual_lt h2 p hc hs hpos⟩
  rw [PolynomialEvenDescent.expand_contract h2 r hp]
  have ha := rowScalar_zero_of_diagonal p hl hr hd
  dsimp [r,rowResidual]
  rw [ha]
  ring
end LocalDensityMass.PolynomialCocycleHalving
