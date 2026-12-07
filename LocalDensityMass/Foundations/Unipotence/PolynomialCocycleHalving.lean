import LocalDensityMass.Foundations.FlatDescent.PolynomialEvenDescent
import Mathlib.Tactic.Ring

/-! A genuine whole-polynomial decreasing step for the characteristic-two
symmetric cocycle calculation in Milne15.26. The removal of the nonzero
partial-derivative part is a separate obligation;it is not assumed solved. -/
noncomputable section
open MvPolynomial
namespace LocalDensityMass.PolynomialCocycleHalving
universe u v
variable {R : Type u} [CommRing R]
abbrev PairRing := MvPolynomial (Fin 2) R
abbrev TripleRing := MvPolynomial (Fin 3) R
abbrev LineRing := MvPolynomial (Fin 1) R

def sub {τ : Type v} (x y : MvPolynomial τ R) : PairRing (R := R) →ₐ[R] MvPolynomial τ R :=
  aeval fun i : Fin 2 => if i = 0 then x else y

def defect (p : PairRing (R := R)) : TripleRing (R := R) :=
  sub (X 1) (X 2) p - sub (X 0 + X 1) (X 2) p +
    sub (X 0) (X 1 + X 2) p - sub (X 0) (X 1) p

def swap (p : PairRing (R := R)) : PairRing (R := R) := sub (X 1) (X 0) p

def leftZero (p : PairRing (R := R)) : LineRing (R := R) := sub 0 (X 0) p

def rightZero (p : PairRing (R := R)) : LineRing (R := R) := sub (X 0) 0 p

def diagonal (p : PairRing (R := R)) : LineRing (R := R) := sub (X 0) (X 0) p

/-- Coefficient equation in any polynomial ring,including the zero ring. -/
theorem two_zero (h2 : (2 : R) = 0) {τ : Type v} :
    (2 : MvPolynomial τ R) = 0 := by
  have h := congrArg (C (σ := τ)) h2
  simpa only [map_ofNat,map_zero] using h

theorem square_add (h2 : (2 : R) = 0) (x y : R) : (x+y)^2 = x^2+y^2 := by
  calc
    (x+y)^2=x^2+y^2+2*x*y := by ring
    _ = x^2+y^2 := by rw [h2,zero_mul,zero_mul,add_zero]

theorem sub_expand {τ : Type v} (x y : MvPolynomial τ R) (p : PairRing (R := R)) :
    sub x y (expand 2 p) = sub (x^2) (y^2) p := by
  unfold sub
  rw [aeval_expand]
  apply AlgHom.congr_fun
  apply MvPolynomial.algHom_ext
  intro i
  by_cases h : i = 0 <;> simp [h]

theorem expand_sub {τ : Type v} (x y : MvPolynomial τ R) (p : PairRing (R := R)) :
    expand 2 (sub x y p) = sub (expand 2 x) (expand 2 y) p := by
  change expand 2 (bind₁ (fun i : Fin 2 => if i = 0 then x else y) p) = _
  rw [expand_bind₁]
  apply AlgHom.congr_fun
  apply MvPolynomial.algHom_ext
  intro i
  by_cases h : i = 0 <;> simp [sub,h]

/-- The entire three-variable cocycle defect commutes with exponent doubling. -/
theorem defect_expand (h2 : (2 : R) = 0) (p : PairRing (R := R)) :
    defect (expand 2 p) = expand 2 (defect p) := by
  have hs (x y : TripleRing (R := R)) : (x+y)^2=x^2+y^2 := square_add (two_zero h2) x y
  simp only [defect,map_sub,map_add,sub_expand,expand_sub,expand_X,hs]

theorem swap_expand (p : PairRing (R := R)) :
    swap (expand 2 p) = expand 2 (swap p) := by
  simp only [swap,sub_expand,expand_sub,expand_X]

theorem leftZero_expand (p : PairRing (R := R)) :
    leftZero (expand 2 p) = expand 2 (leftZero p) := by
  simp only [leftZero,sub_expand,expand_sub,map_zero,zero_pow (by decide : 2 ≠ 0),expand_X]

theorem rightZero_expand (p : PairRing (R := R)) :
    rightZero (expand 2 p) = expand 2 (rightZero p) := by
  simp only [rightZero,sub_expand,expand_sub,map_zero,zero_pow (by decide : 2 ≠ 0),expand_X]

theorem diagonal_expand (p : PairRing (R := R)) :
    diagonal (expand 2 p) = expand 2 (diagonal p) := by
  simp only [diagonal,sub_expand,expand_sub,expand_X]

/-- The cocycle identity descends by injectivity of coefficient-preserving
variable squaring. No Frobenius injectivity or reducedness is used. -/
theorem defect_contract (h2 : (2 : R) = 0) (p : PairRing (R := R))
    (hp : ∀ i, pderiv i p = 0) (hc : defect p = 0) :
    defect (PolynomialEvenDescent.contract p) = 0 := by
  apply expand_injective (by decide : 0 < 2)
  rw [← defect_expand h2,PolynomialEvenDescent.expand_contract h2 p hp,hc,map_zero]

theorem swap_contract (h2 : (2 : R) = 0) (p : PairRing (R := R))
    (hp : ∀ i, pderiv i p = 0) (hc : swap p = p) :
    swap (PolynomialEvenDescent.contract p) = PolynomialEvenDescent.contract p := by
  apply expand_injective (by decide : 0 < 2)
  rw [← swap_expand,PolynomialEvenDescent.expand_contract h2 p hp,hc]

theorem leftZero_contract (h2 : (2 : R) = 0) (p : PairRing (R := R))
    (hp : ∀ i, pderiv i p = 0) (hc : leftZero p = 0) :
    leftZero (PolynomialEvenDescent.contract p) = 0 := by
  apply expand_injective (by decide : 0 < 2)
  rw [← leftZero_expand,PolynomialEvenDescent.expand_contract h2 p hp,hc,map_zero]

theorem rightZero_contract (h2 : (2 : R) = 0) (p : PairRing (R := R))
    (hp : ∀ i, pderiv i p = 0) (hc : rightZero p = 0) :
    rightZero (PolynomialEvenDescent.contract p) = 0 := by
  apply expand_injective (by decide : 0 < 2)
  rw [← rightZero_expand,PolynomialEvenDescent.expand_contract h2 p hp,hc,map_zero]

theorem diagonal_contract (h2 : (2 : R) = 0) (p : PairRing (R := R))
    (hp : ∀ i, pderiv i p = 0) (hc : diagonal p = 0) :
    diagonal (PolynomialEvenDescent.contract p) = 0 := by
  apply expand_injective (by decide : 0 < 2)
  rw [← diagonal_expand,PolynomialEvenDescent.expand_contract h2 p hp,hc,map_zero]

/-- ONE smaller symmetric normalized cocycle with its whole inverse equation,
zero diagonal and strict degree drop. Partial-zero is the explicit recursion gate. -/
theorem smaller (h2 : (2 : R) = 0) (p : PairRing (R := R))
    (hp : ∀ i, pderiv i p = 0) (hc : defect p = 0) (hs : swap p = p)
    (hl : leftZero p = 0) (hr : rightZero p = 0) (hd : diagonal p = 0)
    (hpos : 0 < p.totalDegree) :
    ∃ q : PairRing (R := R), expand 2 q = p ∧ defect q = 0 ∧ swap q = q ∧
      leftZero q = 0 ∧ rightZero q = 0 ∧ diagonal q = 0 ∧ q.totalDegree < p.totalDegree := by
  refine ⟨PolynomialEvenDescent.contract p,PolynomialEvenDescent.expand_contract h2 p hp,
    defect_contract h2 p hp hc,swap_contract h2 p hp hs,leftZero_contract h2 p hp hl,
    rightZero_contract h2 p hp hr,diagonal_contract h2 p hp hd,
    PolynomialEvenDescent.degree_contract_lt h2 p hp hpos⟩
end LocalDensityMass.PolynomialCocycleHalving
