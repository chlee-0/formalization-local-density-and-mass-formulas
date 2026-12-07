import LocalDensityMass.MassFormula.GanYuGramFibres
import LocalDensityMass.MassFormula.GanYuOddLocalFactor
import LocalDensityMass.LocalDensity.Odd.WeightedGramScalarFibres
import LocalDensityMass.Geometry.Smoothening.OrthogonalTangentRank

/-! Decompose the literal polynomial solutions by their full bilinear Gram error. -/

noncomputable section

namespace LocalDensityMass.MassFormula

open Matrix
open scoped Matrix

section Receiver

variable {R : Type*} [CommRing R] {n : ℕ}

abbrev StrictUpperPair (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

/-- Gram errors allowed by the polynomial condition in the same coefficient ring. -/
def CoefficientDefect (R : Type*) [CommRing R] (n : ℕ) :=
  {D : Matrix (Fin n) (Fin n) R //
    D.IsSymm ∧ (∀ i, D i i = 0) ∧ (∀ i j, i < j → 2 * D i j = 0)}

private def symmetricFromStrictUpper (u : StrictUpperPair n → R) :
    Matrix (Fin n) (Fin n) R :=
  fun i j => if h : i < j then u ⟨(i, j), h⟩ else if h : j < i then u ⟨(j, i), h⟩ else 0

private theorem symmetricFromStrictUpper_isSymm (u : StrictUpperPair n → R) :
    (symmetricFromStrictUpper u).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  rcases lt_trichotomy i j with h | rfl | h
  · simp [symmetricFromStrictUpper, h, not_lt_of_ge h.le]
  · rfl
  · simp [symmetricFromStrictUpper, h, not_lt_of_ge h.le]

/-- The full symmetric defect is determined by the coefficients killed by two
at the strict upper pairs. -/
def coefficientDefectEquiv :
    CoefficientDefect R n ≃ (StrictUpperPair n → {x : R // 2 * x = 0}) where
  toFun d p := ⟨d.val p.val.1 p.val.2, d.property.2.2 _ _ p.property⟩
  invFun u := ⟨symmetricFromStrictUpper (fun p => (u p).val),
    symmetricFromStrictUpper_isSymm _, by simp [symmetricFromStrictUpper], fun i j h => by
      simpa [symmetricFromStrictUpper, h] using (u ⟨(i, j), h⟩).property⟩
  left_inv d := by
    apply Subtype.ext
    ext i j
    rcases lt_trichotomy i j with h | rfl | h
    · simp [symmetricFromStrictUpper, h]
    · simpa [symmetricFromStrictUpper] using (d.property.2.1 i).symm
    · have hd := congrArg (fun M : Matrix (Fin n) (Fin n) R => M i j) d.property.1.eq
      simpa [symmetricFromStrictUpper, h, not_lt_of_ge h.le] using hd
  right_inv u := by
    funext p
    apply Subtype.ext
    simp [symmetricFromStrictUpper, p.property]

private abbrev CoefficientSolutions (H : Matrix (Fin n) (Fin n) R) :=
  {X : Matrix (Fin n) (Fin n) R // ganYuColumnCoefficients H X = ganYuQuadraticCoefficients H}

private theorem coefficientCondition_iff_defect (H X : Matrix (Fin n) (Fin n) R) :
    ganYuColumnCoefficients H X = ganYuQuadraticCoefficients H ↔
      (∀ i, (Xᵀ * H * X - H) i i = 0) ∧
        (∀ i j, i < j → 2 * (Xᵀ * H * X - H) i j = 0) := by
  simp only [ganYuColumnCoefficients_eq_iff, Matrix.sub_apply, mul_sub, sub_eq_zero]

private def gramDefect (H : Matrix (Fin n) (Fin n) R) (hH : H.IsSymm)
    (X : CoefficientSolutions H) : CoefficientDefect R n :=
  ⟨X.valᵀ * H * X.val - H, by
    change (X.valᵀ * H * X.val - H)ᵀ = _
    simp [Matrix.transpose_sub, Matrix.transpose_mul, hH.eq, Matrix.mul_assoc],
    (coefficientCondition_iff_defect H X.val).mp X.property⟩

private def gramDefectFibreEquiv (H : Matrix (Fin n) (Fin n) R) (hH : H.IsSymm)
    (D : CoefficientDefect R n) :
    {X : CoefficientSolutions H // gramDefect H hH X = D} ≃
      {X : Matrix (Fin n) (Fin n) R // Xᵀ * H * X = H + D.val} where
  toFun X := ⟨X.val.val, by
    have h : X.val.valᵀ * H * X.val.val - H = D.val := congrArg Subtype.val X.property
    exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)⟩
  invFun Y := by
    have h : Y.valᵀ * H * Y.val - H = D.val := by rw [Y.property, add_comm, add_sub_cancel_right]
    exact ⟨⟨Y.val, (coefficientCondition_iff_defect H Y.val).mpr
      (h.symm ▸ D.property.2)⟩, Subtype.ext h⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The full coefficient count is the product of the defect count and
the raw Gram count, when all allowed targets are congruent to the Gram. -/
theorem coefficientSolutions_card [Finite R] (H : Matrix (Fin n) (Fin n) R)
    (hH : H.IsSymm)
    (hU : ∀ D : CoefficientDefect R n, ∃ U : (Matrix (Fin n) (Fin n) R)ˣ,
      U.valᵀ * H * U.val = H + D.val) :
    Nat.card (CoefficientSolutions H) =
      Nat.card (CoefficientDefect R n) *
        Nat.card {X : Matrix (Fin n) (Fin n) R // Xᵀ * H * X = H} := by
  classical
  letI : Finite (CoefficientDefect R n) := by unfold CoefficientDefect; infer_instance
  letI := Fintype.ofFinite (CoefficientDefect R n)
  let f := gramDefect H hH
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma]
  have hcard (D : CoefficientDefect R n) :
      Nat.card {X : CoefficientSolutions H // f X = D} =
        Nat.card {X : Matrix (Fin n) (Fin n) R // Xᵀ * H * X = H} := by
    obtain ⟨U, h⟩ := hU D
    exact Nat.card_congr ((gramDefectFibreEquiv H hH D).trans (gramFibreEquiv H _ U h).symm)
  rw [Nat.card_eq_fintype_card (α := CoefficientDefect R n)]
  simp only [hcard, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id]

end Receiver

section DVR

open LocalDensity.Odd
open scoped BigOperators

variable {A F : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [Finite (IsLocalRing.ResidueField A)] [Field F] [Algebra A F] [IsFractionRing A F]
  {n : ℕ}

private theorem strictUpperPair_card (n : ℕ) :
    Fintype.card (StrictUpperPair n) = n * (n - 1) / 2 := by
  let e : StrictUpperPair n ≃ OrthogonalTangentRank.UpperIndex n :=
    { toFun := fun p => ⟨p.val.2, ⟨p.val.1.val, p.property⟩⟩
      invFun := fun p => ⟨(⟨p.2.val, p.2.isLt.trans p.1.isLt⟩, p.1), p.2.isLt⟩
      left_inv := by rintro ⟨⟨i, j⟩, h⟩; rfl
      right_inv := by rintro ⟨j, i⟩; rfl }
  rw [Fintype.card_congr e, OrthogonalTangentRank.upperIndex_card]

omit [IsDomain A] [IsDiscreteValuationRing A] [Finite (IsLocalRing.ResidueField A)] in
private theorem two_mul_eq_zero_iff (π : A) (k e : ℕ) (v : Aˣ)
    (hv : (2 : A) = (v : A) * π ^ e) (x : CongruenceRing π k) :
    2 * x = 0 ↔ (algebraMap A (CongruenceRing π k) π) ^ e * x = 0 := by
  let q := Ideal.Quotient.mk (Ideal.span {π ^ k})
  have h : (2 : CongruenceRing π k) = q (v : A) * (q π) ^ e := by
    simpa only [map_ofNat, map_mul, map_pow] using congrArg q hv
  change 2 * x = 0 ↔ (q π) ^ e * x = 0
  rw [h, mul_assoc]
  constructor
  · intro hx
    exact (v.isUnit.map q).mul_left_cancel (hx.trans (mul_zero _).symm)
  · intro hx
    rw [hx, mul_zero]

private theorem defect_has_integral_lift (π : A) (hπ : Irreducible π)
    (k e : ℕ) (he : e ≤ k) (v : Aˣ) (hv : (2 : A) = (v : A) * π ^ e)
    (D : CoefficientDefect (CongruenceRing π k) n) :
    let q := Ideal.Quotient.mk (Ideal.span {π ^ k})
    ∃ S : Matrix (Fin n) (Fin n) A, S.IsSymm ∧
      D.val = q (π ^ (k - e)) • q.mapMatrix S := by
  let q := Ideal.Quotient.mk (Ideal.span {π ^ k})
  have h (p : StrictUpperPair n) :
      ∃ a : A, D.val p.val.1 p.val.2 = q (π ^ (k - e)) * q a := by
    have hD := (two_mul_eq_zero_iff π k e v hv _).mp (D.property.2.2 _ _ p.property)
    obtain ⟨z, hz⟩ := (congruenceRing_pow_mul_eq_zero_iff hπ.ne_zero he _).mp hD
    obtain ⟨a, ha⟩ : ∃ a : A, q a = z := Ideal.Quotient.mk_surjective z
    exact ⟨a, by rw [ha, map_pow]; exact hz⟩
  choose a ha using h
  refine ⟨symmetricFromStrictUpper a, symmetricFromStrictUpper_isSymm a, ?_⟩
  ext i j
  change D.val i j = q (π ^ (k - e)) * q (symmetricFromStrictUpper a i j)
  rcases lt_trichotomy i j with hij | rfl | hji
  · simpa [symmetricFromStrictUpper, hij] using ha ⟨(i, j), hij⟩
  · simp [symmetricFromStrictUpper, D.property.2.1]
  · have hs := congrArg (fun M : Matrix (Fin n) (Fin n) (CongruenceRing π k) => M i j)
        D.property.1.eq
    change D.val j i = D.val i j at hs
    rw [← hs]
    simpa [symmetricFromStrictUpper, hji, not_lt_of_ge hji.le] using ha ⟨(j, i), hji⟩

/-- At sufficiently deep precision the literal polynomial count is the
bilinear Gram count times the number of strict-upper two-torsion parameters. -/
theorem ganYuCoefficientCount_eq_dyadic_factor (L : BasedLattice A F n) (π : A)
    (hπ : Irreducible π) (k e s : ℕ) (u v : Aˣ)
    (hu : 2 * L.gram.det = (u : A) * π ^ s) (hv : (2 : A) = (v : A) * π ^ e)
    (hk : 2 * (s + e) ≤ k) :
    ganYuCoefficientCount π L.gram k =
      LocalDensityMass.Hanke.DVR.q A ^ (e * (n * (n - 1) / 2)) *
        LocalDensity.congruenceCount π L.gram k := by
  classical
  let R := CongruenceRing π k
  let q := Ideal.Quotient.mk (Ideal.span {π ^ k})
  let G := q.mapMatrix L.gram
  let : Finite R := LocalDensityMass.Hanke.DVR.finite_quot_pow π hπ k
  have he : e ≤ k := by omega
  have hU (D : CoefficientDefect R n) : ∃ U : (Matrix (Fin n) (Fin n) R)ˣ,
      U.valᵀ * G * U.val = G + D.val := by
    obtain ⟨S, hS, hD⟩ := defect_has_integral_lift π hπ k e he v hv D
    have hm : k ≤ 2 * (k - e - s) := by omega
    obtain ⟨U, hU⟩ := exists_gramTargetUnit L π k (k - e - s) s hm u hu S hS
    refine ⟨U, ?_⟩
    rw [show k - e - s + s = k - e by omega] at hU
    rw [hD]
    exact hU
  have hS : G.IsSymm := L.gram_symmetric.map q
  have hcard := coefficientSolutions_card G hS hU
  rw [show ganYuCoefficientCount π L.gram k = Nat.card (CoefficientSolutions G) from rfl, hcard]
  have hann : Nat.card {x : R // 2 * x = 0} = LocalDensityMass.Hanke.DVR.q A ^ e := by
    let eTwo : {x : R // 2 * x = 0} ≃
        {x : R // (algebraMap A R π) ^ e * x = 0} :=
      Equiv.subtypeEquiv (Equiv.refl R) fun x => two_mul_eq_zero_iff π k e v hv x
    rw [Nat.card_congr eTwo]
    exact congruenceRing_powAnnihilator_card hπ he
  rw [Nat.card_congr (coefficientDefectEquiv (R := R) (n := n)), Nat.card_fun,
    hann, ← pow_mul, Nat.card_eq_fintype_card (α := StrictUpperPair n), strictUpperPair_card]
  rfl

end DVR

end LocalDensityMass.MassFormula
