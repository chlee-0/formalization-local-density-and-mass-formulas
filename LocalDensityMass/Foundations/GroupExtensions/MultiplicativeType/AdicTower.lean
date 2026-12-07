import Mathlib.RingTheory.AdicCompletion.RingHom

/-! The positive powers in Conrad's tower (A_n = A/𝔪^{n+1}).
The adjacent-family formulation gives the same compatibility as all transition maps. -/

noncomputable section

namespace LocalDensityMass.Foundations.ConradB35

variable {A : Type*} [CommRing A] (J : Ideal A)

/-- Level zero corresponds to the first power of the ideal. -/
abbrev Level (n : ℕ) := A ⧸ J ^ (n + 1)

def projection (n : ℕ) : A →ₐ[A] Level J n :=
  Ideal.Quotient.mkₐ A _

def transition (n : ℕ) : Level J (n + 1) →ₐ[A] Level J n :=
  Ideal.Quotient.factorₐ A (Ideal.pow_le_pow_right (Nat.le_succ (n + 1)))

@[simp]
theorem transition_projection (n : ℕ) (a : A) :
    transition J n (projection J (n + 1) a) = projection J n a := rfl

/-- A dependent sequence compatible with every adjacent transition. -/
def Compatible {X : ℕ → Type*} (step : ∀ n, X (n + 1) → X n) :=
  {x : ∀ n, X n // ∀ n, step n (x (n + 1)) = x n}

/-- Compatible scalar values in the positive-power quotient tower. -/
abbrev ScalarFamily := Compatible (X := Level J) (fun n z => transition J n z)

private theorem factor_eq_of_compatible (x : ScalarFamily J)
    {a b : ℕ} (hab : a ≤ b) :
    Ideal.Quotient.factorₐ A (Ideal.pow_le_pow_right (Nat.succ_le_succ hab)) (x.val b) =
      x.val a := by
  induction b, hab using Nat.le_induction with
  | base =>
    rw [Ideal.Quotient.factorₐ_refl, AlgHom.id_apply]
  | succ b hab ih =>
    rw [show Ideal.Quotient.factorₐ A
        (Ideal.pow_le_pow_right (Nat.succ_le_succ (Nat.le_succ_of_le hab))) =
        (Ideal.Quotient.factorₐ A (Ideal.pow_le_pow_right (Nat.succ_le_succ hab))).comp
          (transition J b) from (Ideal.Quotient.factorₐ_comp A _ _).symm]
    rw [AlgHom.comp_apply]
    have hx : transition J b (x.val (b + 1)) = x.val b := x.property b
    rw [hx, ih]

theorem eq_of_projection_eq [IsAdicComplete J A] {a b : A}
    (h : ∀ n, projection J n a = projection J n b) : a = b := by
  have he := IsHausdorff.StrictMono.funext' J
    (show StrictMono (fun n : ℕ => n + 1) from fun _ _ hlt => Nat.succ_lt_succ hlt)
    (f := fun _ : Unit => a) (g := fun _ : Unit => b) (fun n _ => h n)
  exact congrFun he ()

private theorem exists_scalar_limit [IsAdicComplete J A] (x : ScalarFamily J) :
    ∃ z : A, ∀ n, projection J n z = x.val n := by
  have surj (n : ℕ) : Function.Surjective (projection J n) := Ideal.Quotient.mk_surjective
  choose y hy using fun n => surj n (x.val n)
  have hcauchy : ∀ {a b}, a ≤ b → y a ≡ y b [SMOD (J ^ a • ⊤ : Submodule A A)] := by
    intro a b hab
    have h : projection J a (y a) = projection J a (y b) := by
      calc
        projection J a (y a) = x.val a := hy a
        _ = Ideal.Quotient.factorₐ A (Ideal.pow_le_pow_right (Nat.succ_le_succ hab))
            (x.val b) := (factor_eq_of_compatible J x hab).symm
        _ = projection J a (y b) := by rw [← hy b] <;> rfl
    change Ideal.Quotient.mk (J ^ (a + 1)) (y a) =
      Ideal.Quotient.mk (J ^ (a + 1)) (y b) at h
    have hs : y a ≡ y b [SMOD (J ^ (a + 1) • ⊤ : Submodule A A)] := by
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
      exact Ideal.Quotient.eq.mp h
    exact hs.mono (Submodule.pow_smul_top_le J A (Nat.le_succ a))
  obtain ⟨z, hz⟩ := IsPrecomplete.prec (inferInstance : IsPrecomplete J A) hcauchy
  refine ⟨z, fun n => ?_⟩
  have hs : Ideal.Quotient.mk (J ^ (n + 1)) (y (n + 1)) =
      Ideal.Quotient.mk (J ^ (n + 1)) z := by
    have h := hz (n + 1)
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at h
    exact Ideal.Quotient.eq.mpr h
  change projection J n (y (n + 1)) = projection J n z at hs
  calc
    projection J n z = projection J n (y (n + 1)) := hs.symm
    _ = transition J n (projection J (n + 1) (y (n + 1))) :=
      (transition_projection J n _).symm
    _ = transition J n (x.val (n + 1)) := congrArg (transition J n) (hy (n + 1))
    _ = x.val n := x.property n

def scalarLimit [IsAdicComplete J A] (x : ScalarFamily J) : A :=
  (exists_scalar_limit J x).choose

@[simp]
theorem projection_scalarLimit [IsAdicComplete J A] (x : ScalarFamily J) (n : ℕ) :
    projection J n (scalarLimit J x) = x.val n :=
  (exists_scalar_limit J x).choose_spec n

end LocalDensityMass.Foundations.ConradB35
