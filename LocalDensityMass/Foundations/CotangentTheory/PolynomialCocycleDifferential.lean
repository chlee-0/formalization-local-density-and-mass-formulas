import LocalDensityMass.Foundations.Unipotence.PolynomialCocycleHalving
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-! Exact whole derivative recovery for polynomial cocycles.No integration,
classification,source pushout or primitive-generation result is assumed. -/
noncomputable section
open MvPolynomial
namespace LocalDensityMass.PolynomialCocycleHalving
universe u v w
variable {R : Type u} [CommRing R]

/-- The literal two-variable chain rule under an arbitrary polynomial substitution. -/
theorem pderiv_sub {τ : Type v} (j : τ) (x y : MvPolynomial τ R)
    (p : PairRing (R := R)) :
    pderiv j (sub x y p) = sub x y (pderiv 0 p) * pderiv j x +
      sub x y (pderiv 1 p) * pderiv j y := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c => simp [sub]
  | add p q hp hq => simp only [map_add,hp,hq,add_mul]; ring
  | mul_X p i hp =>
    fin_cases i <;>
      simp [sub,pderiv_mul,pderiv_X,Pi.single_apply] at * <;>
      rw [hp] <;> ring

/-- Whole substitution naturality,used before any variable specialization. -/
theorem map_sub {τ : Type v} {ν : Type w} (f : MvPolynomial τ R →ₐ[R] MvPolynomial ν R)
    (x y : MvPolynomial τ R) (p : PairRing (R := R)) :
    f (sub x y p) = sub (f x) (f y) p := by
  have he : f.comp (sub x y) = sub (f x) (f y) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [sub]
  exact AlgHom.congr_fun he p

theorem sub_identity (p : PairRing (R := R)) : sub (X 0) (X 1) p = p := by
  have he : (sub (X 0) (X 1) : PairRing (R := R) →ₐ[R] PairRing (R := R)) = AlgHom.id R _ := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [sub]
  exact AlgHom.congr_fun he p

/-- Specialization z=0 in the full three-variable coefficient algebra. -/
def thirdZero : TripleRing (R := R) →ₐ[R] PairRing (R := R) :=
  aeval fun i : Fin 3 => if i = 0 then X 0 else if i = 1 then X 1 else 0

/-- The entire y-partial is recovered from the linear-y coefficient row.
No field points or received derivative identity are used. -/
theorem partial_from_row (p : PairRing (R := R)) (hc : defect p = 0) :
    pderiv 1 p = sub (X 0 + X 1) 0 (pderiv 1 p) - sub (X 1) 0 (pderiv 1 p) := by
  have h := congrArg (fun q : TripleRing (R := R) => thirdZero (pderiv 2 q)) hc
  simp only [defect,_root_.map_sub,map_add,pderiv_sub,pderiv_X,Pi.single_apply] at h
  simp [thirdZero,map_sub,sub_identity] at h
  linear_combination h

/-- A zero linear row makes the whole y-partial vanish. -/
theorem partial_zero_of_row (p : PairRing (R := R)) (hc : defect p = 0)
    (hr : rightZero (pderiv 1 p) = 0) : pderiv 1 p = 0 := by
  have hf (x : PairRing (R := R)) : sub x 0 (pderiv 1 p) = 0 := by
    let f : LineRing (R := R) →ₐ[R] PairRing (R := R) := aeval fun _ => x
    have h := congrArg f hr
    change f (sub (X 0 : LineRing (R := R)) 0 (pderiv 1 p)) = 0 at h
    rw [map_sub] at h
    simpa [f] using h
  rw [partial_from_row p hc,hf,hf,sub_self]

/-- Symmetry recovers the other partial, without any characteristic premise. -/
theorem partials_zero_of_row (p : PairRing (R := R)) (hc : defect p = 0)
    (hs : swap p = p) (hr : rightZero (pderiv 1 p) = 0) : ∀ i, pderiv i p = 0 := by
  have hy := partial_zero_of_row p hc hr
  have hx := congrArg (pderiv (R := R) 0) hs
  simp only [swap,pderiv_sub,pderiv_X,Pi.single_apply] at hx
  simp [hy] at hx
  intro i
  fin_cases i
  · exact hx.symm
  · exact hy

/-- The cocycle's zero linear row, not supplied zero partials,gives
ONE strictly smaller symmetric normalized cocycle with full inverse and diagonal. -/
theorem smaller_of_row (h2 : (2 : R) = 0) (p : PairRing (R := R))
    (hc : defect p = 0) (hs : swap p = p) (hl : leftZero p = 0)
    (hr : rightZero p = 0) (hd : diagonal p = 0)
    (hrow : rightZero (pderiv 1 p) = 0) (hpos : 0 < p.totalDegree) :
    ∃ q : PairRing (R := R), expand 2 q = p ∧ defect q = 0 ∧ swap q = q ∧
      leftZero q = 0 ∧ rightZero q = 0 ∧ diagonal q = 0 ∧ q.totalDegree < p.totalDegree :=
  smaller h2 p (partials_zero_of_row p hc hs hrow) hc hs hl hr hd hpos
end LocalDensityMass.PolynomialCocycleHalving
