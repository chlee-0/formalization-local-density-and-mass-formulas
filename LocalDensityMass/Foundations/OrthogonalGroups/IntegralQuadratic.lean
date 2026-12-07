import LocalDensityMass.Lattice.LocalLattice

/-! The integral quadratic polynomial `Q/(2π^i)` on the submodule B_i.
The chosen quotient is specified by an equation and is unique by cancellation.
-/

noncomputable section
namespace LocalDensityMass.BasedLattice

variable {A F : Type*} [CommRing A] [IsDomain A] [CharZero A]
    [Field F] [Algebra A F] [IsFractionRing A F] {n : ℕ}
variable (L : LocalDensityMass.BasedLattice A F n) (π : A) (i : ℕ)

def integralQValue (x : L.normLattice π i) : A := Classical.choose x.property.2

omit [CharZero A] in
theorem integralQValue_spec (x : L.normLattice π i) :
    (2 * π ^ i) * L.integralQValue π i x = L.Q x :=
  (Classical.choose_spec x.property.2).symm

theorem integralQValue_smul (hπ : π ≠ 0) (a : A) (x : L.normLattice π i) :
    L.integralQValue π i (a • x) = (a * a) * L.integralQValue π i x := by
  have ht : (2 : A) ≠ 0 := by exact_mod_cast (by decide : (2 : ℕ) ≠ 0)
  apply mul_left_cancel₀ (mul_ne_zero ht (pow_ne_zero i hπ))
  rw [L.integralQValue_spec]
  change L.Q (a • (x : Fin n → A)) = (2 * π ^ i) * ((a * a) * L.integralQValue π i x)
  rw [QuadraticMap.map_smul]
  simp only [smul_eq_mul]
  rw [← L.integralQValue_spec π i x]
  ring

/-- The integral polar is exactly the unique quotient of h by π^i. -/
theorem integralQValue_polar_spec (x y : L.normLattice π i) :
    π ^ i * QuadraticMap.polar (L.integralQValue π i) x y = L.h x y := by
  have ht : (2 : A) ≠ 0 := by exact_mod_cast (by decide : (2 : ℕ) ≠ 0)
  apply mul_left_cancel₀ ht
  have hpolar := L.Q_polar x y
  dsimp [QuadraticMap.polar] at hpolar
  calc
    2 * (π ^ i * QuadraticMap.polar (L.integralQValue π i) x y) =
        (2 * π ^ i) * L.integralQValue π i (x + y) -
          (2 * π ^ i) * L.integralQValue π i x -
          (2 * π ^ i) * L.integralQValue π i y := by
            dsimp [QuadraticMap.polar]
            ring
    _ = L.Q ((x : Fin n → A) + y) - L.Q x - L.Q y := by
      rw [L.integralQValue_spec, L.integralQValue_spec, L.integralQValue_spec]
      rfl
    _ = 2 * L.h x y := hpolar

def integralQuadratic (hπ : π ≠ 0) : QuadraticForm A (L.normLattice π i) :=
  QuadraticMap.ofPolar (L.integralQValue π i)
    (by intro a x; exact L.integralQValue_smul π i hπ a x)
    (by
      intro x z y
      apply mul_left_cancel₀ (pow_ne_zero i hπ)
      rw [mul_add, L.integralQValue_polar_spec π i,
        L.integralQValue_polar_spec π i, L.integralQValue_polar_spec π i]
      simp)
    (by
      intro a x y
      apply mul_left_cancel₀ (pow_ne_zero i hπ)
      change π ^ i * QuadraticMap.polar (L.integralQValue π i) (a • x) y =
        π ^ i * (a * QuadraticMap.polar (L.integralQValue π i) x y)
      rw [L.integralQValue_polar_spec π i]
      rw [mul_left_comm, L.integralQValue_polar_spec π i]
      simp)

@[simp] theorem integralQuadratic_apply (hπ : π ≠ 0) (x : L.normLattice π i) :
    L.integralQuadratic π i hπ x = L.integralQValue π i x := rfl

theorem integralQuadratic_polar_spec (hπ : π ≠ 0) (x y : L.normLattice π i) :
    π ^ i * (L.integralQuadratic π i hπ).polarBilin x y = L.h x y :=
  L.integralQValue_polar_spec π i x y

theorem integralQuadratic_fraction (hπ : π ≠ 0) (x : L.normLattice π i) :
    algebraMap A F (L.integralQuadratic π i hπ x) = L.normalizedQ π i x := by
  have hd : (2 * π ^ i : A) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast (by decide : (2 : ℕ) ≠ 0)) (pow_ne_zero i hπ)
  have hdf : algebraMap A F (2 * π ^ i) ≠ 0 :=
    fun hz => hd ((IsFractionRing.injective A F) (by simpa using hz))
  rw [integralQuadratic_apply, normalizedQ, ← L.integralQValue_spec π i x]
  simpa only [map_mul, map_pow, map_ofNat] using
    (mul_div_cancel_left₀ (algebraMap A F (L.integralQValue π i x)) hdf).symm

end LocalDensityMass.BasedLattice
