import Mathlib.RingTheory.AdicCompletion.RingHom
import Mathlib.RingTheory.Etale.Basic
import Mathlib.Algebra.MvPolynomial.Eval

/-! The algebraic lifting step for prescribed étale coordinates on a residue tube. -/
noncomputable section

namespace LocalDensityMass.Manuscript.Section07

universe u

section IdealPowers

variable {R B S : Type u} [CommRing R] [CommRing B] [CommRing S]
  [Algebra R B] [Algebra R S] (J : Ideal S)

private abbrev powerReduction {m n : ℕ} (h : m ≤ n) : S ⧸ J ^ n →ₐ[R] S ⧸ J ^ m :=
  Ideal.Quotient.factorₐ R (Ideal.pow_le_pow_right h)

private theorem powerReduction_comp {l m n : ℕ} (h₁ : l ≤ m) (h₂ : m ≤ n) :
    (powerReduction (R := R) J h₁).comp (powerReduction J h₂) =
      powerReduction J (h₁.trans h₂) := by
  ext x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rfl

private theorem powerReduction_mk {m n : ℕ} (h : m ≤ n) :
    (powerReduction J h).comp (Ideal.Quotient.mkₐ R (J ^ n)) =
      Ideal.Quotient.mkₐ R (J ^ m) := by
  ext x
  rfl

variable [Algebra.FormallyEtale R B]

/-- Formal étaleness gives a unique lift through each positive successor quotient. -/
theorem etalePowerSuccessor_bijective (n : ℕ) (hn : 0 < n) :
    Function.Bijective (fun f : B →ₐ[R] S ⧸ J ^ (n + 1) =>
      (Ideal.Quotient.factorₐ R (Ideal.pow_le_pow_right (Nat.le_succ n))).comp f :
        (B →ₐ[R] S ⧸ J ^ (n + 1)) → B →ₐ[R] S ⧸ J ^ n) := by
  let q : S ⧸ J ^ (n + 1) →ₐ[R] S ⧸ J ^ n := powerReduction J (Nat.le_succ n)
  have hq : Function.Surjective q := by
    intro x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨Ideal.Quotient.mk _ a, rfl⟩
  let K := RingHom.ker q
  have hK : K ^ 2 = ⊥ := by
    change RingHom.ker (Ideal.Quotient.factor (Ideal.pow_le_pow_right
      (I := J) (Nat.le_succ n))) ^ 2 = ⊥
    rw [Ideal.Quotient.factor_ker, ← Ideal.map_pow, Ideal.map_eq_bot_iff_le_ker,
      Ideal.mk_ker, ← pow_mul]
    exact Ideal.pow_le_pow_right (by omega)
  let e := Ideal.quotientKerAlgEquivOfSurjective hq
  have he : e.toAlgHom.comp (Ideal.Quotient.mkₐ R K) = q := by
    ext x
    exact Ideal.quotientKerAlgEquivOfSurjective_mk hq x
  change Function.Bijective (fun f : B →ₐ[R] S ⧸ J ^ (n + 1) => q.comp f)
  rw [← he]
  simpa only [Function.comp_def, AlgHom.comp_assoc, AlgEquiv.arrowCongr_apply,
    AlgEquiv.refl_symm, AlgEquiv.refl_toAlgHom, AlgHom.comp_id] using
    ((AlgEquiv.refl : B ≃ₐ[R] B).arrowCongr e).bijective.comp
      (Algebra.FormallyEtale.comp_bijective R B K hK)

private theorem etalePowerToFirst_bijective (n : ℕ) :
    Function.Bijective (fun f : B →ₐ[R] S ⧸ J ^ (n + 1) =>
      (powerReduction J (Nat.succ_le_succ (Nat.zero_le n))).comp f :
        (B →ₐ[R] S ⧸ J ^ (n + 1)) → B →ₐ[R] S ⧸ J ^ 1) := by
  induction n with
  | zero =>
    convert Function.bijective_id using 1
    funext f
    ext x
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (f x)
    change powerReduction (R := R) J (le_refl 1) (f x) = f x
    rw [← ha]
    rfl
  | succ n ih =>
    simpa only [Function.comp_def, ← AlgHom.comp_assoc, Ideal.Quotient.factorₐ_comp] using
      ih.comp (etalePowerSuccessor_bijective (R := R) (B := B) J (n + 1) (by omega))

variable [IsAdicComplete J S]

/-- Completion identifies formally étale points with the points at the first
ideal-power quotient, for a fixed algebra structure on the receiving ring. -/
theorem completeEtaleReduction_bijective :
    Function.Bijective ((Ideal.Quotient.mkₐ R (J ^ 1)).comp :
      (B →ₐ[R] S) → B →ₐ[R] S ⧸ J ^ 1) := by
  classical
  constructor
  · intro x y h
    apply IsAdicComplete.algHom_ext J
    intro n
    cases n with
    | zero =>
      let : Subsingleton (S ⧸ J ^ 0) := by rw [pow_zero, Ideal.one_eq_top]; infer_instance
      ext a
      exact Subsingleton.elim _ _
    | succ n =>
      apply (etalePowerToFirst_bijective (R := R) (B := B) J n).injective
      simpa only [← AlgHom.comp_assoc, powerReduction_mk] using h
  · intro z
    let f : (n : ℕ) → B →ₐ[R] S ⧸ J ^ n
      | 0 => (powerReduction J (Nat.zero_le 1)).comp z
      | n + 1 => (Equiv.ofBijective _ (etalePowerToFirst_bijective J n)).symm z
    have hf (n : ℕ) :
        (powerReduction J (Nat.succ_le_succ (Nat.zero_le n))).comp (f (n+1)) = z :=
      (Equiv.ofBijective _ (etalePowerToFirst_bijective J n)).apply_symm_apply z
    have compat {m n : ℕ} (hle : m ≤ n) : (powerReduction J hle).comp (f n) = f m := by
      cases m with
      | zero =>
        let : Subsingleton (S ⧸ J ^ 0) := by rw [pow_zero, Ideal.one_eq_top]; infer_instance
        ext a
        exact Subsingleton.elim _ _
      | succ m =>
        cases n with
        | zero => omega
        | succ n =>
          apply (etalePowerToFirst_bijective (R := R) (B := B) J m).injective
          change (powerReduction J (Nat.succ_le_succ (Nat.zero_le m))).comp
            ((powerReduction J hle).comp (f (n + 1))) =
            (powerReduction J (Nat.succ_le_succ (Nat.zero_le m))).comp (f (m + 1))
          rw [← AlgHom.comp_assoc, powerReduction_comp, hf, hf]
    refine ⟨IsAdicComplete.liftAlgHom J f (fun hle => compat hle), ?_⟩
    refine (IsAdicComplete.mkₐ_comp_liftAlgHom J f (fun hle => compat hle) 1).trans ?_
    simpa only [powerReduction, Ideal.Quotient.factorₐ_refl, AlgHom.id_comp] using hf 0

end IdealPowers

section Chart

variable {A P B : Type u} [CommRing A] [CommRing P] [CommRing B]
  [Algebra A P] [Algebra A B] (J : Ideal A) [IsAdicComplete J A]

/-- A point of an affine étale chart lifts uniquely with prescribed integral
coordinates whenever the values agree on the first ideal-power quotient. -/
theorem existsUnique_etaleChartLift (i : P →ₐ[A] B) (values : P →ₐ[A] A)
    (z : B →ₐ[A] A ⧸ J ^ 1)
    (hz : (Ideal.Quotient.mkₐ A (J ^ 1)).comp values = z.comp i)
    (he : letI : Algebra P B := i.toAlgebra; Algebra.FormallyEtale P B) :
    ∃! x : B →ₐ[A] A, x.comp i = values ∧
      (Ideal.Quotient.mkₐ A (J ^ 1)).comp x = z := by
  let : Algebra P B := i.toAlgebra
  let : Algebra P A := values.toAlgebra
  let : IsScalarTower A P B := IsScalarTower.of_algHom i
  let : IsScalarTower A P A := IsScalarTower.of_algHom values
  let : Algebra.FormallyEtale P B := he
  let z' : B →ₐ[P] A ⧸ J ^ 1 :=
    { z.toRingHom with commutes' := fun t => (AlgHom.congr_fun hz t).symm }
  have hb := completeEtaleReduction_bijective (R := P) (B := B) J
  obtain ⟨x', hx'⟩ := hb.surjective z'
  let x := x'.restrictScalars A
  refine ⟨x, ⟨?_, ?_⟩, ?_⟩
  · ext t
    exact x'.commutes t
  · ext b
    exact AlgHom.congr_fun hx' b
  · intro y hy
    let y' : B →ₐ[P] A :=
      { y.toRingHom with commutes' := fun t => AlgHom.congr_fun hy.1 t }
    have h : (Ideal.Quotient.mkₐ P (J ^ 1)).comp y' = z' := by
      ext b
      exact AlgHom.congr_fun hy.2 b
    have hxy : y' = x' := hb.injective (h.trans hx'.symm)
    ext b
    exact AlgHom.congr_fun hxy b

/-- Apply the lifting step to a tuple of polynomial coordinates. -/
theorem existsUnique_etaleCoordinateLift {ι : Type u} (i : MvPolynomial ι A →ₐ[A] B)
    (v : ι → A) (z : B →ₐ[A] A ⧸ J ^ 1)
    (hz : ∀ j, Ideal.Quotient.mk (J ^ 1) (v j) = z (i (MvPolynomial.X j)))
    (he : letI : Algebra (MvPolynomial ι A) B := i.toAlgebra
          Algebra.FormallyEtale (MvPolynomial ι A) B) :
    ∃! x : B →ₐ[A] A, (∀ j, x (i (MvPolynomial.X j)) = v j) ∧
      (Ideal.Quotient.mkₐ A (J ^ 1)).comp x = z := by
  let values : MvPolynomial ι A →ₐ[A] A := MvPolynomial.aeval v
  have hc : (Ideal.Quotient.mkₐ A (J ^ 1)).comp values = z.comp i := by
    apply MvPolynomial.algHom_ext
    intro j
    simpa only [AlgHom.comp_apply, MvPolynomial.aeval_X, values,
      Ideal.Quotient.mkₐ_eq_mk] using hz j
  have h (x : B →ₐ[A] A) : x.comp i = values ↔ ∀ j, x (i (MvPolynomial.X j)) = v j := by
    constructor
    · intro hx j
      simpa only [AlgHom.comp_apply, MvPolynomial.aeval_X, values] using
        AlgHom.congr_fun hx (MvPolynomial.X j)
    · intro hx
      apply MvPolynomial.algHom_ext
      intro j
      simpa only [AlgHom.comp_apply, MvPolynomial.aeval_X, values] using hx j
  simpa only [h] using existsUnique_etaleChartLift J i values z hc he

/-- Evaluation on the coordinate functions identifies the entire integral
residue tube with the tuple of coordinate residue classes. -/
def etaleResidueCoordinatesEquiv {ι : Type u} (i : MvPolynomial ι A →ₐ[A] B)
    (z : B →ₐ[A] A ⧸ J ^ 1)
    (he : letI : Algebra (MvPolynomial ι A) B := i.toAlgebra
          Algebra.FormallyEtale (MvPolynomial ι A) B) :
    {x : B →ₐ[A] A // (Ideal.Quotient.mkₐ A (J ^ 1)).comp x = z} ≃
    {v : ι → A // ∀ j, Ideal.Quotient.mk (J ^ 1) (v j) = z (i (MvPolynomial.X j))} := by
  let eval (x : {x : B →ₐ[A] A // (Ideal.Quotient.mkₐ A (J ^ 1)).comp x = z}) :
      {v : ι → A // ∀ j, Ideal.Quotient.mk (J ^ 1) (v j) = z (i (MvPolynomial.X j))} :=
    ⟨fun j => x.val (i (MvPolynomial.X j)),
      fun j => AlgHom.congr_fun x.property (i (MvPolynomial.X j))⟩
  refine Equiv.ofBijective eval ⟨?_, ?_⟩
  · intro x y h
    obtain ⟨w, _, hw⟩ := existsUnique_etaleCoordinateLift J i (eval x).val z (eval x).property he
    apply Subtype.ext
    refine (hw x.val ⟨fun _ => rfl, x.property⟩).trans (hw y.val ⟨?_, y.property⟩).symm
    intro j
    exact congrFun (congrArg Subtype.val h).symm j
  · intro v
    obtain ⟨x, hx, _⟩ := existsUnique_etaleCoordinateLift J i v.val z v.property he
    exact ⟨⟨x, hx.2⟩, Subtype.ext (funext hx.1)⟩

end Chart

end LocalDensityMass.Manuscript.Section07
