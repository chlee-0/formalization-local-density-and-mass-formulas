import QuadFormsKB.LocalDensity.FormDensity
import LocalDensityMass.MassFormula.GanYuDyadicLocalFactor

/-! The QuadFormsKB local factors of the quadratic form attached to the
same symmetric bilinear lattice. -/

noncomputable section

open Filter Topology Matrix
open scoped Matrix

namespace LocalDensityMass.MassFormula

open QuadFormsKB (QuadForm)
open QuadFormsKB.LocalDensity.DVR (dvr_ofMatrix localDensityForm repCountForm siegelDensity)

section Coefficients

variable {R : Type*} [CommRing R] {n : ℕ}

private theorem dvr_ofMatrix_coeff (H : Matrix (Fin n) (Fin n) R) (hH : H.IsSymm) :
    (dvr_ofMatrix H).coeff = ganYuQuadraticCoefficients H := by
  ext i j
  change (if i < j then H i j + H j i else if i = j then H i i else 0) = _
  rcases lt_trichotomy i j with h | rfl | h
  · have hs := congrArg (fun M : Matrix (Fin n) (Fin n) R => M i j) hH.eq
    change H j i = H i j at hs
    simp [ganYuQuadraticCoefficients, h, h.ne, hs, two_mul]
  · simp [ganYuQuadraticCoefficients]
  · simp [ganYuQuadraticCoefficients, h.ne', not_lt_of_ge h.le]

private theorem dvr_ofMatrix_map {S : Type*} [CommRing S] (f : R →+* S)
    (H : Matrix (Fin n) (Fin n) R) (hH : H.IsSymm) :
    (dvr_ofMatrix H).map f = dvr_ofMatrix (H.map f) := by
  ext i j
  change ((dvr_ofMatrix H).coeff.map f) i j = (dvr_ofMatrix (H.map f)).coeff i j
  rw [dvr_ofMatrix_coeff H hH, ganYuQuadraticCoefficients_map, dvr_ofMatrix_coeff _ (hH.map f)]

private theorem dvr_ofMatrix_compMat_coeff [IsDomain R] [IsDiscreteValuationRing R]
    (H X : Matrix (Fin n) (Fin n) R) (hH : H.IsSymm) :
    ((dvr_ofMatrix H).compMat X).coeff = ganYuColumnCoefficients H X := by
  have hess : (dvr_ofMatrix H).hessian = (2 : R) • H := by
    rw [QuadFormsKB.LocalDensity.DVR.dvr_hessian_ofMatrix, hH.eq, two_smul]
  ext i j
  rw [QuadForm.compMat_coeff, QuadFormsKB.LocalDensity.DVR.dvr_eval_ofMatrix, hess]
  rcases lt_trichotomy i j with h | rfl | h
  · simp [ganYuColumnCoefficients, h, h.le, h.ne]
  · simp [ganYuColumnCoefficients]
  · simp [ganYuColumnCoefficients, h.ne', not_le_of_gt h, not_lt_of_ge h.le]

end Coefficients

section Density

variable {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] {n : ℕ}

/-- The Hanke count equals the checked coefficient count on the
same quotient and the same matrix, including depth zero. -/
theorem repCountForm_eq_ganYuCoefficientCount (π : A)
    (H : Matrix (Fin n) (Fin n) A) (hH : H.IsSymm) (k : ℕ) :
    repCountForm (dvr_ofMatrix H) (dvr_ofMatrix H) π k = ganYuCoefficientCount π H k := by
  let f := Ideal.Quotient.mk (Ideal.span {π ^ k})
  let G := H.map f
  have hG : G.IsSymm := hH.map f
  unfold repCountForm ganYuCoefficientCount
  apply Nat.card_congr
  refine Equiv.subtypeEquiv (Equiv.refl _) (fun X => ?_)
  change ((dvr_ofMatrix H).map f).compMat X = (dvr_ofMatrix H).map f ↔
    ganYuColumnCoefficients G X = ganYuQuadraticCoefficients G
  -- Apply the DVR coefficient calculation upstairs, then map the same columns.
  choose y hy using fun i j : Fin n => Ideal.Quotient.mk_surjective
    (I := Ideal.span {π ^ k}) (X i j)
  let Y : Matrix (Fin n) (Fin n) A := Matrix.of y
  have hY : Y.map f = X := by
    ext i j
    exact hy i j
  have hcol : (ganYuColumnCoefficients H Y).map f =
      ganYuColumnCoefficients G (Y.map f) := by
    rw [ganYuColumnCoefficients_eq H Y, ganYuColumnCoefficients_eq G (Y.map f),
      ganYuQuadraticCoefficients_map]
    simp only [Matrix.map_mul, Matrix.transpose_map, G]
  have hsource : (((dvr_ofMatrix H).compMat Y).map f).coeff =
      (ganYuColumnCoefficients H Y).map f := by
    change ((dvr_ofMatrix H).compMat Y).coeff.map f = _
    rw [dvr_ofMatrix_compMat_coeff H Y hH]
  have htarget : ((dvr_ofMatrix H).map f).coeff = ganYuQuadraticCoefficients G := by
    rw [dvr_ofMatrix_map f H hH, dvr_ofMatrix_coeff G hG]
  rw [← hY, QuadForm.map_compMat, ← hcol, ← hsource, ← htarget]
  refine ⟨congrArg QuadForm.coeff, fun h => ?_⟩
  ext i j
  exact congrArg (fun M : Matrix (Fin n) (Fin n) (CongruenceRing π k) => M i j) h

-- The identity also appears as DVR.self_exp in Hanke's broader self-density module.
private theorem self_exponent (n : ℕ) : n * n - n * (n + 1) / 2 = n * (n - 1) / 2 := by
  have he := Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self n)
  have h : n * (n + 1) = n * (n - 1) + 2 * n ∧ n * n = n * (n - 1) + n := by
    cases n with
    | zero => simp
    | succ m => simp only [Nat.add_sub_cancel]; constructor <;> ring
  rw [h.1, h.2]
  omega

variable [Fintype (IsLocalRing.ResidueField A)]

private theorem siegelDensity_eq_of_tendsto (π : A)
    (H : Matrix (Fin n) (Fin n) A) (hH : H.IsSymm) {b : ℝ}
    (hlim : Tendsto (fun k : ℕ =>
      (1 / 2 : ℝ) * (Fintype.card (IsLocalRing.ResidueField A) : ℝ) ^
        (-((k * (n * (n - 1) / 2) : ℕ) : ℤ)) *
        (ganYuCoefficientCount π H k : ℝ)) atTop (𝓝 b)) :
    siegelDensity (dvr_ofMatrix H) (dvr_ofMatrix H) π = b := by
  have hseq : Tendsto (fun k : ℕ =>
      (repCountForm (dvr_ofMatrix H) (dvr_ofMatrix H) π k : ℝ) /
        (QuadFormsKB.LocalDensity.DVR.q A : ℝ) ^ (k * (n * n - n * (n + 1) / 2)))
      atTop (𝓝 (2 * b)) := by
    apply (hlim.const_mul 2).congr'
    apply Filter.Eventually.of_forall
    intro k
    dsimp only
    rw [repCountForm_eq_ganYuCoefficientCount π H hH,
      self_exponent, QuadFormsKB.LocalDensity.DVR.q, Nat.card_eq_fintype_card,
      _root_.zpow_neg, zpow_natCast]
    ring
  simp only [siegelDensity, ite_true, eq_self, localDensityForm, hseq.limUnder_eq]
  ring

variable {F : Type*} [Field F] [Algebra A F] [IsFractionRing A F]

/-- Hanke's half-normalized self-density equals the existing Gan–Yu value in
an odd local coefficient ring. -/
theorem siegelDensity_eq_ganYu_odd (L : BasedLattice A F n) (π : A)
    (hπ : Irreducible π) (htwo : IsUnit (2 : A)) :
    ∃ J : LocalDensity.Odd.JordanBasis L π,
      siegelDensity (dvr_ofMatrix L.gram) (dvr_ofMatrix L.gram) π = J.ganYuDensity := by
  obtain ⟨J, hJ⟩ := exists_tendsto_ganYuCoefficientCount L π hπ htwo
  exact ⟨J, siegelDensity_eq_of_tendsto π L.gram L.gram_symmetric hJ⟩

/-- The power of the residue cardinal converting the bilinear
Gram limit to the Hanke polynomial self-density. -/
theorem siegelDensity_eq_gram [CharZero A] (L : BasedLattice A F n) (π : A)
    (hπ : Irreducible π) {β : ℝ}
    (hβ : LocalDensity.HasLocalDensity π L.gram (IsLocalRing.ResidueField A) β) :
    siegelDensity (dvr_ofMatrix L.gram) (dvr_ofMatrix L.gram) π =
      (QuadFormsKB.LocalDensity.DVR.q A : ℝ) ^
        ((IsDiscreteValuationRing.addVal A (2 : A)).toNat * (n * (n - 1) / 2)) * β :=
  siegelDensity_eq_of_tendsto π L.gram L.gram_symmetric
    (tendsto_ganYuCoefficientCount_dyadic L π hπ hβ)

end Density

end LocalDensityMass.MassFormula
