import LocalDensityMass.Foundations.Unipotence.PolynomialWittPullback

/-! Whole polynomial evaluation on arbitrary receiving coefficient algebras. -/
noncomputable section
open MvPolynomial
namespace LocalDensityMass.PolynomialCocycleHalving
universe u v w
variable {k : Type u} [CommRing k]
variable {T : Type v} [CommRing T] [Algebra k T]

def value (A : LineRing (R := k)) (t : T) : T := aeval (fun _ : Fin 1 => t) A

def pairValue (f : PairRing (R := k)) (x y : T) : T :=
  aeval (fun i : Fin 2 => if i = 0 then x else y) f

theorem value_line {σ : Type w} (φ : MvPolynomial σ k →ₐ[k] T)
    (x : MvPolynomial σ k) (A : LineRing (R := k)) :
    φ (line x A) = value A (φ x) := by
  have he : φ.comp (line x) = aeval (fun _ : Fin 1 => φ x) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [line]
  exact AlgHom.congr_fun he A

theorem pairValue_sub {σ : Type w} (φ : MvPolynomial σ k →ₐ[k] T)
    (x y : MvPolynomial σ k) (f : PairRing (R := k)) :
    φ (sub x y f) = pairValue f (φ x) (φ y) := by
  have he : φ.comp (sub x y) = aeval (fun i : Fin 2 => if i = 0 then φ x else φ y) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [sub]
  exact AlgHom.congr_fun he f

theorem value_zero (A : LineRing (R := k)) (hA : line (0 : LineRing (R := k)) A = 0) :
    value A (0 : T) = 0 := by
  let φ : LineRing (R := k) →ₐ[k] T := aeval fun _ : Fin 1 => 0
  have h := congrArg φ hA
  rw [value_line] at h
  simpa using h

theorem value_add (A : LineRing (R := k))
    (hA : line (X 0 + X 1 : PairRing (R := k)) A = line (X 0) A + line (X 1) A)
    (x y : T) : value A (x+y) = value A x + value A y := by
  let φ : PairRing (R := k) →ₐ[k] T := aeval fun i : Fin 2 => if i = 0 then x else y
  have h := congrArg φ hA
  simp only [map_add,value_line] at h
  simpa [φ] using h

theorem pairValue_coboundary (B : LineRing (R := k)) (x y : T) :
    pairValue (coboundary B) x y = value B (x+y)-value B x-value B y := by
  change (aeval (fun i : Fin 2 => if i = 0 then x else y)) (coboundary B) = _
  simp only [coboundary,_root_.map_sub,value_line]
  simp

theorem pairValue_product (A : LineRing (R := k)) (x y : T) :
    pairValue (productCocycle A) x y = value A x * value A y := by
  change (aeval (fun i : Fin 2 => if i = 0 then x else y)) (productCocycle A) = _
  simp only [productCocycle,map_mul,value_line]
  simp

theorem pairValue_cocycle (f : PairRing (R := k)) (hc : defect f = 0) (x y z : T) :
    pairValue f y z - pairValue f (x+y) z + pairValue f x (y+z)-pairValue f x y = 0 := by
  let φ : TripleRing (R := k) →ₐ[k] T := aeval fun i : Fin 3 => if i = 0 then x else if i = 1 then y else z
  have h := congrArg φ hc
  simp only [defect,_root_.map_sub,map_add,pairValue_sub] at h
  simpa [φ] using h

theorem pairValue_left (f : PairRing (R := k)) (hl : leftZero f = 0) (y : T) :
    pairValue f 0 y = 0 := by
  let φ : LineRing (R := k) →ₐ[k] T := aeval fun _ : Fin 1 => y
  have h := congrArg φ hl
  change φ (sub 0 (X 0) f) = 0 at h
  rw [pairValue_sub] at h
  simpa [φ] using h

theorem pairValue_right (f : PairRing (R := k)) (hr : rightZero f = 0) (x : T) :
    pairValue f x 0 = 0 := by
  let φ : LineRing (R := k) →ₐ[k] T := aeval fun _ : Fin 1 => x
  have h := congrArg φ hr
  change φ (sub (X 0) 0 f) = 0 at h
  rw [pairValue_sub] at h
  simpa [φ] using h

theorem pairValue_swap (f : PairRing (R := k)) (hs : swap f = f) (x y : T) :
    pairValue f x y = pairValue f y x := by
  let φ : PairRing (R := k) →ₐ[k] T := aeval fun i : Fin 2 => if i = 0 then x else y
  have h := congrArg φ hs
  change φ (sub (X 1) (X 0) f) = _ at h
  rw [pairValue_sub] at h
  simpa [φ,pairValue] using h.symm

theorem value_natural {S : Type w} [CommRing S] [Algebra k S]
    (φ : T →ₐ[k] S) (A : LineRing (R := k)) (x : T) : φ (value A x) = value A (φ x) := by
  have he : φ.comp (aeval (fun _ : Fin 1 => x)) = aeval (fun _ : Fin 1 => φ x) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp
  exact AlgHom.congr_fun he A

theorem pairValue_natural {S : Type w} [CommRing S] [Algebra k S]
    (φ : T →ₐ[k] S) (f : PairRing (R := k)) (x y : T) :
    φ (pairValue f x y) = pairValue f (φ x) (φ y) := by
  have he : φ.comp (aeval (fun i : Fin 2 => if i = 0 then x else y)) =
      aeval (fun i : Fin 2 => if i = 0 then φ x else φ y) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp
  exact AlgHom.congr_fun he f
end LocalDensityMass.PolynomialCocycleHalving
