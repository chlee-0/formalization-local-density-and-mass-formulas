import LocalDensityMass.LocalDensity.Odd.FiniteFieldAnisotropicRank
import LocalDensityMass.LocalDensity.Odd.MatrixSignedDiscriminant
import LocalDensityMass.LocalDensity.Odd.SplitWittIndex
import LocalDensityMass.LocalDensity.Odd.GanYuDensityFormula

open LocalDensityMass
open LocalDensityMass.ClassicalCriteria.FiniteQuadraticOrders (IsSplit)
open TauCeti
open scoped Classical

noncomputable section

namespace Matrix

universe u v

variable {K : Type (max u v)} {ι : Type v}
  [Field K] [Fintype K] [Fintype ι] [DecidableEq ι]

/-- In even dimension over a finite field of odd characteristic, a regular quadratic space
is split exactly when its signed determinant is a nonzero square. -/
theorem isSplit_toQuadraticForm'_iff_quadraticChar (hK : ringChar K ≠ 2)
    (S : Matrix ι ι K) (hS : S.IsSymm) (hd : S.det ≠ 0)
    (r : ℕ) (hr : Fintype.card ι = 2 * r) :
    IsSplit S.toQuadraticForm' ↔ quadraticChar K ((-1) ^ r * S.det) = 1 := by
  letI twoInvertible : Invertible (2 : K) := invertibleOfNonzero (Ring.two_ne_zero hK)
  have hQ := S.toQuadraticForm'_nondegenerate_of_det_ne_zero hS hd
  have hdim : Module.finrank K (ι → K) = 2 * r :=
    (Module.finrank_fintype_fun_eq_card K).trans hr
  have hclass : (formClass S.toQuadraticForm' hQ).rank = 2 * r :=
    (rank_formClass _ hQ).trans hdim
  rw [QuadraticForm.isSplit_iff_wittIndex_eq _ hQ r hdim,
    RegularFormClass.wittIndex_eq_iff_signedDiscr_eq_zero _ r hclass
      (RegularFormClass.anisotropic_anisotropicPart _).rank_le_two]
  exact S.signedDiscr_toQuadraticForm'_eq_zero_iff hS hd r hr hQ

/-- The character of the signed determinant is the split sign of the quadratic space. -/
theorem sign_toQuadraticForm'_eq_quadraticChar (hK : ringChar K ≠ 2)
    (S : Matrix ι ι K) (hS : S.IsSymm) (hd : S.det ≠ 0)
    (r : ℕ) (hr : Fintype.card ι = 2 * r) :
    ClassicalCriteria.FiniteQuadraticOrders.sign S.toQuadraticForm' =
      quadraticChar K ((-1) ^ r * S.det) := by
  classical
  have h := isSplit_toQuadraticForm'_iff_quadraticChar hK S hS hd r hr
  by_cases hs : IsSplit S.toQuadraticForm'
  · rw [ClassicalCriteria.FiniteQuadraticOrders.sign, if_pos hs, h.mp hs]
  · have hn : (-1 : K) ^ r * S.det ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hd
    rw [ClassicalCriteria.FiniteQuadraticOrders.sign, if_neg hs,
      (quadraticChar_eq_neg_one_iff_not_one hn).mpr (fun hc => hs (h.mpr hc))]

end Matrix

namespace LocalDensity.Odd.JordanBasis

open LocalDensityMass.Hanke.DVR (q)

variable {A F : Type*} [CommRing A] [IsDomain A] [Field F]
  [Algebra A F] [IsFractionRing A F] {n : ℕ}
  {L : BasedLattice A F n} {π : A} (J : JordanBasis L π)
  (K : Type*) [Field K] [Algebra A K]

/-- The quadratic form on a normalized Jordan block after reduction. -/
def residualQuadraticForm (i : J.ScaleIndex) : QuadraticForm K (J.ScaleFiber i → K) :=
  (J.normalizedGramOver K i).toQuadraticForm'

/-- The split sign of an even-rank residual Jordan block. -/
def residualSplitSign (i : J.ScaleIndex) : ℤ :=
  ClassicalCriteria.FiniteQuadraticOrders.sign (J.residualQuadraticForm K i)

private theorem normalizedGramOver_eq_diagonal_units (i : J.ScaleIndex) :
    J.normalizedGramOver K i = Matrix.diagonal (fun a => algebraMap A K (J.unit a.val : A)) := by
  exact Matrix.diagonal_map (map_zero (algebraMap A K))

/-- The split sign of the residual Jordan block equals the character of its signed determinant. -/
theorem residualSplitSign_eq_quadraticChar [Fintype K] (hK : ringChar K ≠ 2)
    (i : J.ScaleIndex) (he : J.ganYuBlockRank i % 2 = 0) :
    J.residualSplitSign K i =
      quadraticChar K ((-1) ^ (J.ganYuBlockRank i / 2) * (J.normalizedGramOver K i).det) := by
  have hS : (J.normalizedGramOver K i).IsSymm := by
    rw [J.normalizedGramOver_eq_diagonal_units K i]
    exact Matrix.isSymm_diagonal _
  have hd : (J.normalizedGramOver K i).det ≠ 0 := by
    rw [J.normalizedGramOver_eq_diagonal_units K i, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun a _ =>
      ((J.unit a.val).isUnit.map (algebraMap A K)).ne_zero
  have hr : Fintype.card (J.ScaleFiber i) = 2 * (J.ganYuBlockRank i / 2) := by
    change J.ganYuBlockRank i = _
    omega
  exact Matrix.sign_toQuadraticForm'_eq_quadraticChar hK _ hS hd _ hr

section

variable [IsDiscreteValuationRing A] [Fintype (IsLocalRing.ResidueField A)]

local notation "κ" => IsLocalRing.ResidueField A

/-- The even Euler factor in terms of the intrinsic split sign of the residual block. -/
theorem eulerBlock_eq_of_even (htwo : IsUnit (2 : A)) (i : J.ScaleIndex)
    (he : J.ganYuBlockRank i % 2 = 0) :
    J.ganYuEulerBlock i =
      (1 - (J.residualSplitSign κ i : ℝ) * (q A : ℝ) ^ (-((J.ganYuBlockRank i / 2 : ℕ) : ℤ))) *
        (pFactor (q A) (J.ganYuBlockRank i / 2 - 1) : ℝ) := by
  have hκ : ringChar κ ≠ 2 := by
    intro hc
    have hu : IsUnit (2 : κ) := by simpa only [map_ofNat] using htwo.map (algebraMap A κ)
    letI residueCharacteristic : CharP κ (ringChar κ) := ringChar.charP κ
    have hz := CharP.cast_eq_zero κ (ringChar κ)
    rw [hc] at hz
    exact hu.ne_zero hz
  simp only [ganYuEulerBlock, if_pos he, J.residualSplitSign_eq_quadraticChar κ hκ i he]

end

end LocalDensity.Odd.JordanBasis
