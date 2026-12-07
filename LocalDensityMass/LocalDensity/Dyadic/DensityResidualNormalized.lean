import LocalDensityMass.LocalDensity.Dyadic.DensityResidualOrders
import LocalDensityMass.Foundations.GroupSchemes.Formula
import Mathlib.Data.Rat.BigOperators

noncomputable section
open scoped BigOperators
namespace LocalDensityMass

-- Numeric normalization uses the existing P_a, not a new density model.
private theorem raw_orthogonal_product (q : ℝ) (hq : q ≠ 0) (r : ℕ) :
    (∏ j ∈ Finset.range r, (q^(2*(j+1))-1)) =
      q^(r*(r+1)) * ∏ j ∈ Finset.range r, (1-q^(-((2*(j+1):ℕ):ℤ))) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.prod_range_succ,Finset.prod_range_succ,ih]
    have hf : q^(2*(r+1))-1 =
        q^(2*(r+1))*(1-q^(-((2*(r+1):ℕ):ℤ))) := by
      rw [mul_sub,mul_one,zpow_neg,zpow_natCast,mul_inv_cancel₀ (pow_ne_zero _ hq)]
    rw [hf]
    have he : (r+1)*(r+1+1) = r*(r+1)+2*(r+1) := by ring
    rw [he,pow_add]
    ring

-- Even and odd exponent identities must keep positive-even/odd boundaries.
private theorem odd_choose_two (r : ℕ) : (2*r+1)*(2*r+1-1)/2 = r*r+r*(r+1) := by
  have h : (2*r+1)*(2*r+1-1) = 2*(r*r+r*(r+1)) := by
    simp only [Nat.add_sub_cancel]
    ring
  rw [h]
  omega

private theorem even_choose_two (r : ℕ) (hr : 0 < r) :
    (2*r)*(2*r-1)/2 = r*(r-1)+r+(r-1)*r := by
  have hpos : 0 < 2*r := by omega
  have hsub : 2*r-1 = r+(r-1) := by omega
  rw [hsub]
  have he : (2*r)*(r+(r-1)) = 2*(r*(r+(r-1))) := by ring
  rw [he]
  have hdiv : 2*(r*(r+(r-1)))/2 = r*(r+(r-1)) := by omega
  rw [hdiv]
  have h : r*(r-1)+r = r*r := by
    calc
      r*(r-1)+r = r*((r-1)+1) := by ring
      _ = r*r := by rw [Nat.sub_add_cancel (by omega : 1 ≤ r)]
  nlinarith
private theorem pFactor_real (q r : ℕ) : (pFactor q r : ℝ) =
    ∏ j ∈ Finset.range r, (1-(q:ℝ)^(-((2*(j+1):ℕ):ℤ))) := by
  simp only [pFactor,Rat.cast_prod,Rat.cast_sub,Rat.cast_one,Rat.cast_zpow,Rat.cast_natCast]

private theorem odd_order_normalize (q : ℝ) (hq : q ≠ 0) (r : ℕ) :
    q^(-(((2*r+1)*(2*r+1-1)/2:ℕ):ℤ))*
      (q^(r*r)*∏ j ∈ Finset.range r, (q^(2*(j+1))-1)) =
    ∏ j ∈ Finset.range r, (1-q^(-((2*(j+1):ℕ):ℤ))) := by
  rw [odd_choose_two,raw_orthogonal_product q hq]
  simp only [zpow_neg,zpow_natCast,pow_add]
  field_simp [hq]
  all_goals ring

private theorem even_order_normalize (q e : ℝ) (hq : q ≠ 0) (r : ℕ) (hr : 0 < r) :
    q^(-(((2*r)*(2*r-1)/2:ℕ):ℤ))*
      (2*q^(r*(r-1))*(q^r-e)*
        ∏ j ∈ Finset.range (r-1), (q^(2*(j+1))-1)) =
    2*(1-e*q^(-(r:ℤ)))*
      ∏ j ∈ Finset.range (r-1), (1-q^(-((2*(j+1):ℕ):ℤ))) := by
  rw [even_choose_two r hr,raw_orthogonal_product q hq]
  rw [Nat.sub_add_cancel (by omega : 1 ≤ r)]
  simp only [zpow_neg,zpow_natCast,pow_add]
  field_simp [hq]
  all_goals ring
namespace BasedLattice
open CategoryTheory AlgebraicGeometry
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- Intrinsic split/nonsplit sign. No Arf-trace assertion is added. -/
def densityResidualSplitSign (i : ℕ) : ℤ :=
  letI := L.residualModule D i
  ClassicalCriteria.FiniteQuadraticOrders.sign (L.residualQuadratic D i)

/-- The zero residual has one full H_i point. No the characteristic-two isometry order criterion is used. -/
theorem density_residualPoints_card_zero (i : ℕ) (hz : L.residualDimension D i = 0) :
    Nat.card (AffineEtaleReduction.affine (A := κ) κ ⟶
      Over.mk (L.residualReducedQuadraticProjection D i)) = 1 := by
  letI := L.residualModule D i
  letI : Subsingleton (L.Residual D i) := (L.residualDimension_zero_iff D i).mp hz
  letI : Subsingleton (L.residualOrthogonalGroup D i) := ⟨by
    intro e f
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    exact Subsingleton.elim _ _⟩
  rw [L.density_residualOrthogonalPoints_card D i]
  exact Nat.card_unique

/-- Same normalized odd factor,including dimension1. -/
theorem residualPoints_normalized_odd_of_quadraticOrders
    (quadraticOrders : ClassicalCriteria.FiniteQuadraticOrders.Criterion κ) (i : ℕ)
    (hodd : L.residualDimension D i % 2 = 1) :
    (Nat.card κ : ℝ)^(-((L.residualDimension D i*(L.residualDimension D i-1)/2:ℕ):ℤ))*
      (Nat.card (AffineEtaleReduction.affine (A := κ) κ ⟶
        Over.mk (L.residualReducedQuadraticProjection D i)) : ℝ) =
      (pFactor (Nat.card κ) (L.residualDimension D i/2) : ℝ) := by
  have hd : L.residualDimension D i = 2*(L.residualDimension D i/2)+1 := by omega
  have hc : (Nat.card (AffineEtaleReduction.affine (A := κ) κ ⟶
        Over.mk (L.residualReducedQuadraticProjection D i)) : ℝ) =
      (Nat.card κ : ℝ)^((L.residualDimension D i/2)^2)*
        ∏ j ∈ Finset.range (L.residualDimension D i/2), ((Nat.card κ : ℝ)^(2*(j+1))-1) := by
    exact_mod_cast L.residualPointsOrder_odd_of_quadraticOrders D quadraticOrders i hodd
  rw [hc,pFactor_real]
  conv_lhs => lhs; rw [hd]
  simpa only [pow_two] using
    (odd_order_normalize _ (by exact_mod_cast (Nat.card_pos (α := κ)).ne') (L.residualDimension D i/2))

/-- Same positive even factor with intrinsic split/nonsplit sign and one component2. -/
theorem residualPoints_normalized_even_of_quadraticOrders
    (quadraticOrders : ClassicalCriteria.FiniteQuadraticOrders.Criterion κ) (i : ℕ)
    (hi : i ∈ L.residualIndices D) (heven : L.residualDimension D i % 2 = 0) :
    (Nat.card κ : ℝ)^(-((L.residualDimension D i*(L.residualDimension D i-1)/2:ℕ):ℤ))*
      (Nat.card (AffineEtaleReduction.affine (A := κ) κ ⟶
        Over.mk (L.residualReducedQuadraticProjection D i)) : ℝ) =
      2*(1-(L.densityResidualSplitSign D i:ℝ)*
        (Nat.card κ : ℝ)^(-((L.residualDimension D i/2:ℕ):ℤ)))*
        (pFactor (Nat.card κ) (L.residualDimension D i/2-1):ℝ) := by
  letI := L.residualModule D i
  have hp := (L.mem_residualIndices_iff_dimension_pos D i).mp hi
  have hr : 0 < L.residualDimension D i/2 := by omega
  have hd : L.residualDimension D i = 2*(L.residualDimension D i/2) := by omega
  have hc : (Nat.card (AffineEtaleReduction.affine (A := κ) κ ⟶
        Over.mk (L.residualReducedQuadraticProjection D i)) : ℝ) =
      2*(Nat.card κ : ℝ)^((L.residualDimension D i/2)*(L.residualDimension D i/2-1))*
        ((Nat.card κ : ℝ)^(L.residualDimension D i/2)-
          (L.densityResidualSplitSign D i:ℝ))*
        ∏ j ∈ Finset.range (L.residualDimension D i/2-1), ((Nat.card κ : ℝ)^(2*(j+1))-1) := by
    exact_mod_cast L.residualPointsOrder_even_of_quadraticOrders D quadraticOrders i hi heven
  rw [hc,pFactor_real]
  conv_lhs => lhs; rw [hd]
  exact even_order_normalize _ _ (by exact_mod_cast (Nat.card_pos (α := κ)).ne') _ hr
end BasedLattice
end LocalDensityMass

namespace LocalDensityMass
/-- Public numeric normalization for the existing even orthogonal order and P_a.
This reuses the arithmetic proofs in this module. -/
theorem orthogonal_even_order_normalize_pFactor (q : ℕ) (e : ℝ)
    (hq : (q : ℝ) ≠ 0) (r : ℕ) (hr : 0 < r) :
    (q : ℝ)^(-(((2*r)*(2*r-1)/2:ℕ):ℤ))*
      (2*(q : ℝ)^(r*(r-1))*((q : ℝ)^r-e)*
        ∏ j ∈ Finset.range (r-1), ((q : ℝ)^(2*(j+1))-1)) =
      2*(1-e*(q : ℝ)^(-(r:ℤ)))*(pFactor q (r-1):ℝ) := by
  rw [pFactor_real]
  exact even_order_normalize _ _ hq r hr
end LocalDensityMass

namespace LocalDensityMass
/-- Public numeric normalization for the existing odd orthogonal order and P_a.
This reuses the arithmetic proofs in this module. -/
theorem orthogonal_odd_order_normalize_pFactor (q : ℕ)
    (hq : (q : ℝ) ≠ 0) (r : ℕ) :
    (q : ℝ)^(-(((2*r+1)*(2*r+1-1)/2:ℕ):ℤ))*
      ((q : ℝ)^(r*r)*∏ j ∈ Finset.range r, ((q : ℝ)^(2*(j+1))-1)) =
      (pFactor q r : ℝ) := by
  rw [pFactor_real]
  exact odd_order_normalize _ hq r
end LocalDensityMass
