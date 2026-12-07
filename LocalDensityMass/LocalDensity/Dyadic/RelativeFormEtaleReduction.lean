import LocalDensityMass.Invariants.CompleteEtaleResidueLift

noncomputable section

namespace LocalDensityMass.Manuscript.Section08

open Section07

universe u

section Etale

variable {O P B : Type u} [CommRing O] [CommRing P] [CommRing B]
  [Algebra O P] [Algebra O B]

set_option maxHeartbeats 800000 in
/-- Two formally étale points at finite depth coincide if their coordinate
values coincide and their first reductions agree. -/
theorem choFinal_etale_reduction_eq (i : P →ₐ[O] B)
    (he : letI := i.toAlgebra; Algebra.FormallyEtale P B)
    (f g : B →ₐ[O] O) (I : Ideal O) (s : ℕ)
    (h₁ : (Ideal.Quotient.mkₐ O (I ^ 1)).comp f =
      (Ideal.Quotient.mkₐ O (I ^ 1)).comp g)
    (hP : (Ideal.Quotient.mkₐ O (I ^ (s + 1))).comp (f.comp i) =
      (Ideal.Quotient.mkₐ O (I ^ (s + 1))).comp (g.comp i)) :
    (Ideal.Quotient.mkₐ O (I ^ (s + 1))).comp f =
      (Ideal.Quotient.mkₐ O (I ^ (s + 1))).comp g := by
  letI : Algebra P B := i.toAlgebra
  letI : Algebra P O := (f.comp i).toAlgebra
  letI : Algebra.FormallyEtale P B := he
  have hcoord (l : ℕ) (hl : l ≤ s + 1) :
      (Ideal.Quotient.mkₐ O (I ^ l)).comp (f.comp i) =
      (Ideal.Quotient.mkₐ O (I ^ l)).comp (g.comp i) := by
    have h := congrArg (fun t => (Ideal.Quotient.factorₐ O (Ideal.pow_le_pow_right hl)).comp t) hP
    exact h
  let F (l : ℕ) : B →ₐ[P] O ⧸ I ^ l :=
    { ((Ideal.Quotient.mkₐ O (I ^ l)).comp f).toRingHom with commutes' := fun _ => rfl }
  let G' (l : ℕ) (hl : l ≤ s + 1) : B →ₐ[P] O ⧸ I ^ l :=
    { ((Ideal.Quotient.mkₐ O (I ^ l)).comp g).toRingHom with
      commutes' := fun t => (AlgHom.congr_fun (hcoord l hl) t).symm }
  have h (l : ℕ) (hl : l + 1 ≤ s + 1) : F (l + 1) = G' (l + 1) hl := by
    induction l with
    | zero => exact AlgHom.ext fun b => AlgHom.congr_fun h₁ b
    | succ l ih =>
      apply (etalePowerSuccessor_bijective (R := P) (B := B) I (l + 1) (Nat.succ_pos l)).injective
      exact AlgHom.ext fun b => AlgHom.congr_fun (ih (by omega)) b
  exact AlgHom.ext fun b => AlgHom.congr_fun (h s le_rfl) b

end Etale


section Principal

variable {O P B : Type u} [CommRing O] [CommRing P] [CommRing B]
  [Algebra O P] [Algebra O B]

/-- Formal étale uniqueness in the principal-ideal congruence rings. -/
theorem choFinal_etale_span_reduction_eq (i : P →ₐ[O] B)
    (he : letI := i.toAlgebra; Algebra.FormallyEtale P B)
    (f g : B →ₐ[O] O) (q : O) (s : ℕ)
    (h₁ : (Ideal.Quotient.mkₐ O (Ideal.span {q ^ 1})).comp f =
      (Ideal.Quotient.mkₐ O (Ideal.span {q ^ 1})).comp g)
    (hP : ((Ideal.Quotient.mkₐ O (Ideal.span {q ^ (s + 1)})).comp f).comp i =
      ((Ideal.Quotient.mkₐ O (Ideal.span {q ^ (s + 1)})).comp g).comp i) :
    (Ideal.Quotient.mkₐ O (Ideal.span {q ^ (s + 1)})).comp f =
      (Ideal.Quotient.mkₐ O (Ideal.span {q ^ (s + 1)})).comp g := by
  have hp (j : ℕ) : Ideal.span {q ^ j} = (Ideal.span {q}) ^ j := by
    rw [Ideal.span_singleton_pow]
  let redEq (J : Ideal O) : Prop :=
    (Ideal.Quotient.mkₐ O J).comp f = (Ideal.Quotient.mkₐ O J).comp g
  let coordEq (J : Ideal O) : Prop :=
    (Ideal.Quotient.mkₐ O J).comp (f.comp i) =
      (Ideal.Quotient.mkₐ O J).comp (g.comp i)
  have hfirst : redEq ((Ideal.span {q}) ^ 1) :=
    Eq.mp (congrArg redEq (hp 1)) h₁
  have hcoord : coordEq (Ideal.span {q ^ (s + 1)}) := by
    simpa only [coordEq, AlgHom.comp_assoc] using hP
  have hcoord' : coordEq ((Ideal.span {q}) ^ (s + 1)) :=
    Eq.mp (congrArg coordEq (hp (s + 1))) hcoord
  have hr : redEq ((Ideal.span {q}) ^ (s + 1)) :=
    choFinal_etale_reduction_eq i he f g (Ideal.span {q}) s hfirst hcoord'
  exact Eq.mpr (congrArg redEq (hp (s + 1))) hr

end Principal

end LocalDensityMass.Manuscript.Section08
