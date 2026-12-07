import TauCeti.Algebra.AlgebraicGroup.Dynamic.Representability
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Opposite

/-! # Coefficients of universal conjugation (background for Milne 17.61(a))

For a cocharacter `l` of an affine group `G = Spec H` over a commutative ring `R`, write
`c = Cocharacter.conjugationAlgHom l : H → H[T;T⁻¹]` and `c_n(h)` for the `n`-th coefficient.
The coefficient identities are:
* `coeff_conjugationAlgHom_coeff`: `c(c_n(h)) = c_n(h) Tⁿ` (coefficients are weight vectors);
* `mapValue_laurentEval_one_conjugate`: evaluating generic conjugation at `T = 1` gives back the
  point, hence `∑ₙ c_n(h) = h`;
* `counit_coeff_conjugationAlgHom`: `ε(c_n(h)) = ε(h)` for `n = 0` and `0` otherwise;
* `coeff_conjugationAlgHom_oppositeCocharacter`: the coefficients for the opposite cocharacter
  are `c_{-n}`.

Uses the public API of `TauCeti.Cocharacter` for universal and generic conjugation.
-/

open WithConv TauCeti

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761

universe u v w

variable {R : Type u} {H : Type v} [CommRing R] [CommRing H] [_root_.HopfAlgebra R H]
variable {A : Type w} [CommRing A] [Algebra R A]

/-- **The cocycle identity on coefficients.** -/
theorem coeff_coeff_conjugate_conjugate (l : H →ₐc[R] LaurentPolynomial R)
    (g : WithConv (H →ₐ[R] A)) (h : H) (m n : ℤ) :
    (((Cocharacter.conjugate (LaurentPolynomial A) l
        (Cocharacter.conjugate A l g)).ofConv h).coeff n).coeff m =
      if m = n then ((Cocharacter.conjugate A l g).ofConv h).coeff n else 0 :=
  TauCeti.Cocharacter.coeff_coeff_conjugate_conjugate (l := l) g h m n

/-- **The coefficients of universal conjugation are weight vectors**: `c(c_n(h)) = c_n(h) Tⁿ`. -/
theorem coeff_conjugationAlgHom_coeff (l : H →ₐc[R] LaurentPolynomial R) (h : H) (m n : ℤ) :
    (Cocharacter.conjugationAlgHom l ((Cocharacter.conjugationAlgHom l h).coeff n)).coeff m =
      if m = n then (Cocharacter.conjugationAlgHom l h).coeff n else 0 :=
  TauCeti.Cocharacter.coeff_conjugationAlgHom_coeff l h m n

/-- **Evaluation at `T = 1`**: generic conjugation specializes to the point. -/
theorem mapValue_laurentEval_one_conjugate (l : H →ₐc[R] LaurentPolynomial R)
    (g : WithConv (H →ₐ[R] A)) :
    AlgHom.mapValue ((laurentEval (R := A) (1 : Aˣ)).restrictScalars R)
      (Cocharacter.conjugate A l g) = g :=
  TauCeti.Cocharacter.mapValue_laurentEval_one_conjugate (l := l) g

/-- `laurentEval 1` sends every Laurent monomial to `1`. -/
theorem laurentEval_one_T (n : ℤ) :
    laurentEval (R := A) (1 : Aˣ) (LaurentPolynomial.T n) = 1 := by
  rw [laurentEval_T, one_zpow, Units.val_one]

/-- `laurentEval 1` applied to `c(h)` gives back `h`. -/
theorem laurentEval_one_conjugationAlgHom (l : H →ₐc[R] LaurentPolynomial R) (h : H) :
    laurentEval (R := H) (1 : Hˣ) (Cocharacter.conjugationAlgHom l h) = h := by
  have h1 := congrArg (fun p : WithConv (H →ₐ[R] H) => p.ofConv h)
    (mapValue_laurentEval_one_conjugate l (toConv (AlgHom.id R H)))
  simp only [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply, AlgHom.id_apply] at h1
  exact h1

/-- **Counit of the coefficients**: `ε(c_n(h))` is `ε(h)` for `n = 0` and `0` otherwise. -/
theorem counit_coeff_conjugationAlgHom (l : H →ₐc[R] LaurentPolynomial R) (h : H) (n : ℤ) :
    Coalgebra.counit (R := R) ((Cocharacter.conjugationAlgHom l h).coeff n) =
      if n = 0 then Coalgebra.counit (R := R) h else 0 := by
  have hc := Cocharacter.coeff_conjugate l (1 : WithConv (H →ₐ[R] R)) h n
  rw [map_one] at hc
  change (algebraMap R (LaurentPolynomial R) (Coalgebra.counit (R := R) h)).coeff n =
    algebraMap R R (Coalgebra.counit (R := R) ((Cocharacter.conjugationAlgHom l h).coeff n))
    at hc
  rw [Algebra.algebraMap_self, RingHom.id_apply, ← LaurentPolynomial.C_eq_algebraMap] at hc
  rw [← hc]
  change (Finsupp.single 0 (Coalgebra.counit (R := R) h)) n = _
  rw [Finsupp.single_apply]
  by_cases hn : n = 0
  · subst hn; simp
  · simp [hn, Ne.symm hn]

/-- **Opposite cocharacter**: its universal-conjugation coefficients are `c_{-n}`. -/
theorem coeff_conjugationAlgHom_oppositeCocharacter (l : H →ₐc[R] LaurentPolynomial R) (h : H)
    (n : ℤ) :
    (Cocharacter.conjugationAlgHom l.oppositeCocharacter h).coeff n =
      (Cocharacter.conjugationAlgHom l h).coeff (-n) := by
  unfold Cocharacter.conjugationAlgHom
  rw [Cocharacter.conjugate_oppositeCocharacter, AlgHom.mapValue_apply, ofConv_toConv,
    AlgHom.comp_apply]
  exact LaurentPolynomial.invert_apply _ n


end LocalDensityMass.Foundations.ReductiveGroups.Milne1761
