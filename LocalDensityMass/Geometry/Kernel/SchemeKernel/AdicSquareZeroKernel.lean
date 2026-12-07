import LocalDensityMass.Foundations.FiniteGroups.SquareZeroCyclicLift

/-! Positive adic successor reduction kernels are square-zero and killed
by2 when2 is in the old ideal. Entire quotient scalars/kernels are retained. -/
noncomputable section
universe u
namespace LocalDensityMass.AdicSquareZeroKernel
variable {O : Type u} [CommRing O] (J : Ideal O) (m : ℕ)

def transition : O ⧸ J ^ (m + 1) →+* O ⧸ J ^ m :=
  Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ m))

def stepIdeal : Ideal (O ⧸ J ^ (m + 1)) := (J ^ m).map (Ideal.Quotient.mk (J ^ (m + 1)))

/-- The whole transition ring kernel is the mapped old power. -/
theorem kernel_eq : RingHom.ker (transition J m) = stepIdeal J m := by
  ext a
  obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective a
  change Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ m))
    (Ideal.Quotient.mk (J ^ (m + 1)) r) = 0 ↔ _
  rw [Ideal.Quotient.factor_mk,Ideal.Quotient.eq_zero_iff_mem]
  change r ∈ J ^ m ↔ r ∈ (stepIdeal J m).comap (Ideal.Quotient.mk (J ^ (m + 1)))
  rw [stepIdeal,Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective]
  change r ∈ J ^ m ↔ r ∈ J ^ m ⊔ RingHom.ker (Ideal.Quotient.mk (J ^ (m + 1)))
  rw [Ideal.mk_ker,sup_eq_left.mpr (Ideal.pow_le_pow_right (Nat.le_succ m))]

/-- Positive successive adic kernels have genuine square zero. The m=0
transition is deliberately excluded from this square-zero assertion. -/
theorem square_zero (hm : 1 ≤ m) : (stepIdeal J m) ^ 2 = ⊥ := by
  rw [stepIdeal,← Ideal.map_pow,← pow_mul]
  apply (Ideal.map_eq_bot_iff_le_ker _).mpr
  rw [Ideal.mk_ker]
  exact Ideal.pow_le_pow_right (by omega)

/-- Actual2 in the old ideal annihilates every coefficient of the step kernel. -/
theorem two_annihilates (h2 : (2 : O) ∈ J) :
    ∀ a ∈ stepIdeal J m, (2 : O ⧸ J ^ (m + 1)) * a = 0 := by
  intro a ha
  obtain ⟨r,hr,rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp ha
  rw [← map_ofNat (Ideal.Quotient.mk (J ^ (m + 1))),← map_mul]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  have h := Ideal.mul_mem_mul h2 hr
  simpa only [← pow_succ'] using h

/-- Full receiving quotient coefficients transition by the literal old quotient. -/
theorem transition_mk (r : O) : transition J m (Ideal.Quotient.mk (J ^ (m + 1)) r) =
    Ideal.Quotient.mk (J ^ m) r := Ideal.Quotient.factor_mk _ _

theorem transition_surjective : Function.Surjective (transition J m) :=
  Ideal.Quotient.factor_surjective _
/-- The successor map with the base-algebra scalars retained. -/
def transitionAlgebra {A : Type u} [CommRing A] [Algebra A O] :
    O ⧸ J ^ (m + 1) →ₐ[A] O ⧸ J ^ m :=
  Ideal.Quotient.factorₐ A (Ideal.pow_le_pow_right (Nat.le_succ m))

/-- The true algebra and ring transitions have the same entire old map. -/
theorem transitionAlgebra_toRingHom {A : Type u} [CommRing A] [Algebra A O] :
    (transitionAlgebra (A := A) J m).toRingHom = transition J m := rfl
end LocalDensityMass.AdicSquareZeroKernel
