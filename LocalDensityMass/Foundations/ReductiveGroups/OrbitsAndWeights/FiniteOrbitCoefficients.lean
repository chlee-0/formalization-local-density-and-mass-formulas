import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.HopfAlgebra.Convolution
import Mathlib.Tactic.Group

import LocalDensityMass.Foundations.ReductiveGroups.CentresAndRadicals.ConjugationCoaction
import TauCeti.Algebra.AlgebraicGroup.Hopf.Translation
import LocalDensityMass.Foundations.ReductiveGroups.OrbitsAndWeights.WholeStabilizerInvariance

/-! # O4b: coefficients of functions on the finite conjugation orbit

For the point subgroup S and rational point z, use the orbit
E = {s*z*s^-1 | s in S}. Its finiteness is explicit (O3 supplies it in the intended application).
The functions f_w(g) = a(g*w*g^-1) are algebra maps on the same Hopf algebra.
Right translation by d in S permutes these functions by w -> d*w*d^-1. This is PROVED
from the universal convolution, with no reducedness or caller permutation premise.
The indexed monic root polynomial preserves all multiplicities. Every coefficient
is rationally right invariant. At S = D(k), placed O4a gives powers of those same
coefficients invariant under the same whole D on all value algebras.

This unit does not prove the finite-orbit premise, or descend to the O1 projective orbit.
Properness, constancy, H3/H5 and the multiplicative-type criterion for the center remain open. Generic function and polynomial lemmas
have no characteristic assumption. Only the final O4a application needs closed k of char 2.
-/

noncomputable section
open WithConv Polynomial
open scoped BigOperators

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.FiniteOrbitCoefficients

universe u v

/-- A monic polynomial indexed by the family, retaining repeated values. -/
def rootPolynomial {R J : Type*} [CommRing R] [Fintype J] (f : J → R) : R[X] :=
  ∏ j, (X - C (f j))

/-- Permuting the indices fixes the whole root polynomial. -/
theorem rootPolynomial_map_eq {R J : Type*} [CommRing R] [Fintype J]
    (f : J → R) (phi : R →+* R) (e : J ≃ J) (he : ∀ j, phi (f j) = f (e j)) :
    Polynomial.map phi (rootPolynomial f) = rootPolynomial f := by
  unfold rootPolynomial
  rw [Polynomial.map_prod]
  simpa only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, he] using
    e.prod_comp (fun j ↦ (X - C (f j)))

/-- Each coefficient is fixed, including when two family members coincide. -/
theorem rootPolynomial_coeff_fixed {R J : Type*} [CommRing R] [Fintype J]
    (f : J → R) (phi : R →+* R) (e : J ≃ J) (he : ∀ j, phi (f j) = f (e j)) (n : ℕ) :
    phi ((rootPolynomial f).coeff n) = (rootPolynomial f).coeff n := by
  simpa only [Polynomial.coeff_map] using
    congrArg (fun p : R[X] ↦ p.coeff n) (rootPolynomial_map_eq f phi e he)

/-- The conjugation orbit under a subgroup, with no quotient or reduced replacement. -/
def conjugationOrbit {P : Type*} [Group P] (S : Subgroup P) (z : P) : Set P :=
  Set.range (fun s : S ↦ (s : P) * z * (s : P)⁻¹)

/-- Conjugation by a subgroup point permutes this same orbit. -/
def orbitConjugationEquiv {P : Type*} [Group P] (S : Subgroup P) (z : P) (d : S) :
    conjugationOrbit S z ≃ conjugationOrbit S z where
  toFun w := ⟨(d : P) * w.val * (d : P)⁻¹, by
    obtain ⟨s, hs⟩ := w.property
    refine ⟨d * s, ?_⟩
    change ((d : P) * (s : P)) * z * ((d : P) * (s : P))⁻¹ = _
    rw [← hs]
    group⟩
  invFun w := ⟨(d : P)⁻¹ * w.val * (d : P), by
    obtain ⟨s, hs⟩ := w.property
    refine ⟨d⁻¹ * s, ?_⟩
    change ((d : P)⁻¹ * (s : P)) * z * ((d : P)⁻¹ * (s : P))⁻¹ = _
    rw [← hs]
    group⟩
  left_inv w := by apply Subtype.ext; change (d : P)⁻¹ * ((d : P) * _ * (d : P)⁻¹) * (d : P) = _; group
  right_inv w := by apply Subtype.ext; change (d : P) * ((d : P)⁻¹ * _ * (d : P)) * (d : P)⁻¹ = _; group

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

/-- Pullback of conjugation by the variable group point on a fixed rational point w. -/
def conjugationFunction (w : WithConv (H →ₐ[k] k)) : H →ₐ[k] H :=
  (toConv (AlgHom.id k H) * postComp (Algebra.ofId k H) w *
    (toConv (AlgHom.id k H))⁻¹).ofConv

/-- Evaluation recovers the group-theoretic conjugation of the fixed point. -/
theorem eval_conjugationFunction (g w : WithConv (H →ₐ[k] k)) (a : H) :
    g.ofConv (conjugationFunction w a) = (g * w * g⁻¹).ofConv a := by
  have hw : postComp g.ofConv (postComp (Algebra.ofId k H) w) = w := by
    apply WithConv.ofConv_injective
    ext x
    change g.ofConv (algebraMap k H (w.ofConv x)) = w.ofConv x
    exact g.ofConv.commutes _
  have he : postComp g.ofConv (toConv (conjugationFunction w)) = g * w * g⁻¹ := by
    change postComp g.ofConv
      (toConv (AlgHom.id k H) * postComp (Algebra.ofId k H) w *
        (toConv (AlgHom.id k H))⁻¹) = _
    rw [map_mul, map_mul, map_inv, hw]
    rfl
  exact congrArg (fun f : WithConv (H →ₐ[k] k) ↦ f.ofConv a) he

/-- Right translation permutes the conjugation functions in the correct direction. -/
theorem rightTranslation_conjugationFunction (d w : WithConv (H →ₐ[k] k)) :
    (TauCeti.HopfAlgebra.rightTranslationAlgHom d).comp (conjugationFunction w) =
      conjugationFunction (d * w * d⁻¹) := by
  apply WithConv.toConv_injective
  change postComp (TauCeti.HopfAlgebra.rightTranslationAlgHom d)
      (toConv (AlgHom.id k H) * postComp (Algebra.ofId k H) w *
        (toConv (AlgHom.id k H))⁻¹) =
    toConv (AlgHom.id k H) * postComp (Algebra.ofId k H) (d * w * d⁻¹) *
      (toConv (AlgHom.id k H))⁻¹
  rw [map_mul, map_mul, map_inv]
  have hu : postComp (TauCeti.HopfAlgebra.rightTranslationAlgHom d)
      (toConv (AlgHom.id k H)) =
      toConv (AlgHom.id k H) * postComp (Algebra.ofId k H) d := rfl
  have hw : postComp (TauCeti.HopfAlgebra.rightTranslationAlgHom d)
      (postComp (Algebra.ofId k H) w) = postComp (Algebra.ofId k H) w := by
    simp only [postComp_apply, ← AlgHom.comp_assoc, Algebra.comp_ofId]
  rw [hu, hw, map_mul, map_mul, map_inv]
  group

/-- Polynomial of the functions indexed by the finite orbit. -/
def orbitPolynomial (S : Subgroup (WithConv (H →ₐ[k] k))) (z : WithConv (H →ₐ[k] k))
    (hfin : (conjugationOrbit S z).Finite) (a : H) : H[X] :=
  letI := hfin.fintype
  rootPolynomial (fun w : conjugationOrbit S z ↦ conjugationFunction w.val a)

/-- The polynomial is monic, with each orbit point retained as an index. -/
theorem orbitPolynomial_monic (S : Subgroup (WithConv (H →ₐ[k] k))) (z : WithConv (H →ₐ[k] k))
    (hfin : (conjugationOrbit S z).Finite) (a : H) : (orbitPolynomial S z hfin a).Monic := by
  letI := hfin.fintype
  exact Polynomial.monic_prod_X_sub_C (fun w : conjugationOrbit S z ↦ conjugationFunction w.val a) _

/-- Every function in the orbit family is a root. -/
theorem orbitPolynomial_eval_eq_zero (S : Subgroup (WithConv (H →ₐ[k] k)))
    (z : WithConv (H →ₐ[k] k)) (hfin : (conjugationOrbit S z).Finite) (a : H)
    (w : conjugationOrbit S z) :
    (orbitPolynomial S z hfin a).eval (conjugationFunction w.val a) = 0 := by
  letI := hfin.fintype
  change (∏ t : conjugationOrbit S z, (X - C (conjugationFunction t.val a))).eval
    (conjugationFunction w.val a) = 0
  rw [Polynomial.eval_prod]
  apply Finset.prod_eq_zero (Finset.mem_univ w)
  simp

/-- Each coefficient is fixed by right translation by every point of S. -/
theorem orbitCoefficient_rightTranslation_fixed (S : Subgroup (WithConv (H →ₐ[k] k)))
    (z : WithConv (H →ₐ[k] k)) (hfin : (conjugationOrbit S z).Finite) (a : H) (m : ℕ) (d : S) :
    TauCeti.HopfAlgebra.rightTranslationAlgHom d.val ((orbitPolynomial S z hfin a).coeff m) =
      (orbitPolynomial S z hfin a).coeff m := by
  letI := hfin.fintype
  apply rootPolynomial_coeff_fixed
    (fun w : conjugationOrbit S z ↦ conjugationFunction w.val a)
    (TauCeti.HopfAlgebra.rightTranslationAlgHom d.val).toRingHom (orbitConjugationEquiv S z d)
  intro w
  exact congrArg (fun f : H →ₐ[k] H ↦ f a) (rightTranslation_conjugationFunction d.val w.val)

/-- Rational right invariance of the coefficients is derived from the functions. -/
theorem orbitCoefficient_rational_rightInvariant (S : Subgroup (WithConv (H →ₐ[k] k)))
    (z : WithConv (H →ₐ[k] k)) (hfin : (conjugationOrbit S z).Finite) (a : H) (m : ℕ)
    (g d : WithConv (H →ₐ[k] k)) (hd : d ∈ S) :
    (g * d).ofConv ((orbitPolynomial S z hfin a).coeff m) =
      g.ofConv ((orbitPolynomial S z hfin a).coeff m) := by
  have he := congrArg (fun f : WithConv (H →ₐ[k] k) ↦
      f.ofConv ((orbitPolynomial S z hfin a).coeff m))
    (TauCeti.HopfAlgebra.toConv_comp_rightTranslationAlgHom g d)
  simpa only [ofConv_toConv, AlgHom.comp_apply,
    orbitCoefficient_rightTranslation_fixed S z hfin a m ⟨d, hd⟩] using he.symm

open TauCeti

/-- A power of each orbit-polynomial coefficient is right invariant under the
same whole stabilizer over every value algebra. The finite-orbit premise is supplied by O3. -/
theorem orbitCoefficient_exists_eventually_whole_rightInvariant [IsAlgClosed k] [CharP k 2]
    (G : FiniteTypeCommHopfAlgCat.{u, u} k) (D : HopfIdeal k G)
    (z : WithConv (G →ₐ[k] k))
    (hfin : (conjugationOrbit
      (CommHopfAlgCat.quotientPointsSubgroup G.obj D (CommAlgCat.of k k)) z).Finite)
    (a : G) (m : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (A : Type v) [CommRing A] [Algebra k A]
      (g d : WithConv (G →ₐ[k] A)),
      d ∈ CommHopfAlgCat.quotientPointsSubgroup G.obj D (CommAlgCat.of k A) →
        (g * d).ofConv
            ((orbitPolynomial (CommHopfAlgCat.quotientPointsSubgroup G.obj D (CommAlgCat.of k k))
              z hfin a).coeff m ^ (2 ^ n)) =
          g.ofConv
            ((orbitPolynomial (CommHopfAlgCat.quotientPointsSubgroup G.obj D (CommAlgCat.of k k))
              z hfin a).coeff m ^ (2 ^ n)) := by
  apply WholeStabilizerInvariance.exists_eventually_whole_rightInvariant G D
    ((orbitPolynomial (CommHopfAlgCat.quotientPointsSubgroup G.obj D (CommAlgCat.of k k))
      z hfin a).coeff m)
  intro g d hd
  exact orbitCoefficient_rational_rightInvariant _ z hfin a m g d hd

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.FiniteOrbitCoefficients
