import LocalDensityMass.LocalDensity.Dyadic.DensityPointFibers
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Weighted cylinder test sums on the whole Cho model. -/

noncomputable section

open scoped BigOperators

namespace LocalDensityMass.Manuscript.Section07

/-- Equal point-fibre multiplicities cancel the change in the cylinder weight. -/
theorem cylinderSum_div_pow_comp {P Q W : Type*} [Fintype P] [Fintype Q]
    [Field W] [CharZero W] (red : Q → P) (q d j r : ℕ) (hq : q ≠ 0) (h : j ≤ r)
    (hcard : ∀ p, Nat.card {x : Q // red x = p} = q ^ ((r - j) * d)) (test : P → W) :
    (∑ x, test (red x)) / (q : W) ^ (r * d) =
      (∑ p, test p) / (q : W) ^ (j * d) := by
  classical
  have hsum : (∑ x, test (red x)) = (q ^ ((r - j) * d) : ℕ) * (∑ p, test p) := by
    calc
      _ = ∑ p, ∑ _x : {x : Q // red x = p}, test p :=
        (Fintype.sum_fiberwise' red test).symm
      _ = ∑ p, (q ^ ((r - j) * d) : ℕ) * test p := by
        apply Finset.sum_congr rfl
        intro p _
        rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, hcard, nsmul_eq_mul]
      _ = _ := (Finset.mul_sum ..).symm
  have hqW : (q : W) ≠ 0 := Nat.cast_ne_zero.mpr hq
  have hpow : (r - j) * d + j * d = r * d := by
    rw [← Nat.add_mul, Nat.sub_add_cancel h]
  apply (div_eq_div_iff (pow_ne_zero _ hqW) (pow_ne_zero _ hqW)).2
  rw [hsum, Nat.cast_pow, ← hpow, pow_add]
  ac_rfl

end LocalDensityMass.Manuscript.Section07

namespace LocalDensityMass.BasedLattice

open LocalDensityMass.Manuscript.Section07

universe u

variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- The sum of a test on the level-`j` Cho points, weighted per
point by the cylinder mass, equals the sum after pullback to any finer
level. In particular this applies to indicator tests for individual points. -/
theorem density_Cylinder_sum_refine {W : Type*} [Field W] [CharZero W]
    (j r : ℕ) (hj : 0 < j) (h : j ≤ r)
    (test : (L.wholeRhoFibreRing D →ₐ[A] CongruenceRing D.uniformizer j) → W) :
    let P (k : ℕ) := L.wholeRhoFibreRing D →ₐ[A] CongruenceRing D.uniformizer k
    letI : Finite (P j) := L.density_Point_finite D j
    letI : Finite (P r) := L.density_Point_finite D r
    letI : Fintype (P j) := Fintype.ofFinite _
    letI : Fintype (P r) := Fintype.ofFinite _
    let q := (Nat.card κ : W)
    let d := n * (n - 1) / 2
    (∑ x : P r, test ((D.densityQuotientReductionLE j r h).comp x)) / q ^ (r * d) =
      (∑ p : P j, test p) / q ^ (j * d) := by
  intro P
  let : Finite (P j) := L.density_Point_finite D j
  let : Finite (P r) := L.density_Point_finite D r
  let : Fintype (P j) := Fintype.ofFinite _
  let : Fintype (P r) := Fintype.ofFinite _
  exact cylinderSum_div_pow_comp (fun x => (D.densityQuotientReductionLE j r h).comp x)
    (Nat.card κ) (n * (n - 1) / 2) j r (Nat.card_pos (α := κ)).ne' h
    (L.density_PointFiber_card D j r hj h) test

end LocalDensityMass.BasedLattice
