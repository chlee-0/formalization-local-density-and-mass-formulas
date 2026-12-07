import LocalDensityMass.Foundations.Unipotence.PolynomialCocycleCoboundary
import Mathlib.FieldTheory.Perfect

/-! Additive polynomial and whole cross-term coboundary for the finite
Witt family. Only the coefficient field is perfect. No receiving ring is. -/
noncomputable section
open MvPolynomial
namespace LocalDensityMass.PolynomialCocycleHalving
universe u v
def productCocycle {k : Type u} [CommRing k] (A : LineRing (R := k)) : PairRing (R := k) :=
  line (X 0) A * line (X 1) A

variable {k : Type u} [Field k] [CharP k 2] [PerfectRing k 2]

def rootCharacter : List k → LineRing (R := k)
  | [] => 0
  | a :: as => C ((frobeniusEquiv k 2).symm a) * X 0 + expand 2 (rootCharacter as)

theorem rootCharacter_zero {τ : Type v} (as : List k) :
    line (0 : MvPolynomial τ k) (rootCharacter as) = 0 := by
  induction as with
  | nil => simp [rootCharacter]
  | cons a as ih =>
    simp only [rootCharacter,map_add,map_mul,line_expand,zero_pow (by decide : 2 ≠ 0)]
    rw [ih]
    simp [line]

theorem rootCharacter_add {τ : Type v} (as : List k) (x y : MvPolynomial τ k) :
    line (x+y) (rootCharacter as) = line x (rootCharacter as) + line y (rootCharacter as) := by
  induction as generalizing x y with
  | nil => simp [rootCharacter]
  | cons a as ih =>
    have he : (x+y)^2=x^2+y^2 := square_add (two_zero (CharP.ofNat_eq_zero k 2)) _ _
    simp only [rootCharacter,map_add,map_mul,line_expand]
    rw [he,ih]
    simp [line]
    ring

theorem diagonal_add (p q : PairRing (R := k)) : diagonal (p+q) = diagonal p + diagonal q :=
  map_add (sub (X 0) (X 0)) p q

theorem diagonal_sub (p q : PairRing (R := k)) : diagonal (p-q) = diagonal p - diagonal q :=
  _root_.map_sub (sub (X 0) (X 0)) p q

theorem diagonal_coboundary_zero (g : LineRing (R := k))
    (hg : line (0 : LineRing (R := k)) g = 0) : diagonal (coboundary g) = 0 := by
  simp only [diagonal,sub_coboundary]
  have he := two_zero (τ := Fin 1) (CharP.ofNat_eq_zero k 2)
  have hz : (X 0 + X 0 : LineRing (R := k)) = 0 := by
    linear_combination (X 0 : LineRing (R := k)) * he
  rw [hz,hg]
  linear_combination -(line (X 0 : LineRing (R := k)) g) * he

/-- Scalar inverse Frobenius roots recover the entire finite-family diagonal. -/
theorem rootCharacter_diagonal (as : List k) :
    diagonal (wittFamily as) = rootCharacter as ^ 2 := by
  induction as with
  | nil => simp [wittFamily,rootCharacter,diagonal]
  | cons a as ih =>
    have h2 := CharP.ofNat_eq_zero k 2
    have hs := square_add (two_zero (τ := Fin 1) h2)
      (C ((frobeniusEquiv k 2).symm a) * X 0) (expand 2 (rootCharacter as))
    rw [wittFamily,diagonal_add,diagonal_expand,ih,rootCharacter,hs]
    rw [mul_pow,← map_pow,frobeniusEquiv_symm_pow_p]
    simp [diagonal,sub,pow_two,mul_assoc]

theorem sub_productCocycle {τ : Type v} (x y : MvPolynomial τ k) (A : LineRing (R := k)) :
    sub x y (productCocycle A) = line x A * line y A := by
  simp only [productCocycle,map_mul,map_line]
  simp [sub]

theorem productCocycle_defect (as : List k) : defect (productCocycle (rootCharacter as)) = 0 := by
  simp only [defect,sub_productCocycle]
  rw [rootCharacter_add,rootCharacter_add]
  ring

theorem productCocycle_swap (A : LineRing (R := k)) : swap (productCocycle A) = productCocycle A := by
  change sub (X 1) (X 0) (productCocycle A) = _
  rw [sub_productCocycle]
  change line (X 1 : PairRing (R := k)) A * line (X 0) A = line (X 0) A * line (X 1) A
  exact mul_comm _ _

theorem productCocycle_leftZero (as : List k) : leftZero (productCocycle (rootCharacter as)) = 0 := by
  simp only [leftZero,sub_productCocycle,rootCharacter_zero,zero_mul]

theorem productCocycle_rightZero (as : List k) : rightZero (productCocycle (rootCharacter as)) = 0 := by
  simp only [rightZero,sub_productCocycle,rootCharacter_zero,mul_zero]

theorem productCocycle_diagonal (A : LineRing (R := k)) : diagonal (productCocycle A) = A^2 := by
  simp only [diagonal,sub_productCocycle,line_identity,pow_two]

theorem defect_sub (p q : PairRing (R := k)) : defect (p-q) = defect p - defect q := by
  simp only [defect,_root_.map_sub]
  ring

/-- Constructs both the additive polynomial and the whole correction.
No received roots/additive polynomial/coboundary/classification/split certificate. -/
theorem exists_witt_pullback_coordinates (f : PairRing (R := k))
    (hc : defect f = 0) (hs : swap f = f) (hl : leftZero f = 0) (hr : rightZero f = 0) :
    ∃ A B : LineRing (R := k),
      line (X 0 + X 1 : PairRing (R := k)) A = line (X 0) A + line (X 1) A ∧
      line (0 : LineRing (R := k)) A = 0 ∧ line (0 : LineRing (R := k)) B = 0 ∧
      f = coboundary B + productCocycle A := by
  have h2 := CharP.ofNat_eq_zero k 2
  obtain ⟨g,as,hf,hg0⟩ := exists_finite_witt_decomposition h2 f hc hs hl hr
  let A := rootCharacter as
  have hd : diagonal f = A^2 := by
    rw [hf,diagonal_add,diagonal_coboundary_zero g hg0,rootCharacter_diagonal,zero_add]
  let q := f-productCocycle A
  have hqc : defect q = 0 := by
    dsimp [q,A]
    rw [defect_sub,hc,productCocycle_defect,sub_self]
  have hqs : swap q = q := by
    change sub (X 1) (X 0) (f-productCocycle A) = _
    rw [_root_.map_sub]
    change swap f - swap (productCocycle A) = _
    rw [hs,productCocycle_swap]
  have hql : leftZero q = 0 := by
    change sub 0 (X 0) (f-productCocycle A) = 0
    rw [_root_.map_sub]
    change leftZero f - leftZero (productCocycle A) = 0
    rw [hl,productCocycle_leftZero,sub_self]
  have hqr : rightZero q = 0 := by
    change sub (X 0) 0 (f-productCocycle A) = 0
    rw [_root_.map_sub]
    change rightZero f - rightZero (productCocycle A) = 0
    rw [hr,productCocycle_rightZero,sub_self]
  have hqd : diagonal q = 0 := by
    dsimp [q]
    rw [diagonal_sub,hd,productCocycle_diagonal,sub_self]
  obtain ⟨B,hB,hB0⟩ := exists_normalized_coboundary h2 q hqc hqs hql hqr hqd
  refine ⟨A,B,rootCharacter_add as _ _,rootCharacter_zero as,hB0,?_⟩
  dsimp [q] at hB
  linear_combination -hB
end LocalDensityMass.PolynomialCocycleHalving
