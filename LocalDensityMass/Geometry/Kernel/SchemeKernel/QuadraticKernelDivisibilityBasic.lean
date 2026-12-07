import LocalDensityMass.Lattice.UnramifiedLatticeBasic
import LocalDensityMass.Geometry.Components.ReflectionAndDickson.IntegralReflection

/-! Exact quadratic AND polar kernel base change, via the integral
basis and its étale squared basis. No saturation or inverse two. -/
noncomputable section
open Module TensorProduct IsLocalRing
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- Both exact divisibility tests define Z_i, not the polar radical alone. -/
theorem quadraticKernel_mem_iff_divisibility (i : ℕ) (x : L.normLattice D.uniformizer i) :
    x ∈ L.quadraticKernel D i ↔
      (2 * D.uniformizer^(i+1)) ∣ L.Q x ∧
      ∀ y : L.normLattice D.uniformizer i, D.uniformizer^(i+1) ∣ L.h x y := by
  have hp (y : L.normLattice D.uniformizer i) :
      QuadraticMap.polar (L.reducedIntegralQuadratic D i) x y = 0 ↔
        D.uniformizer^(i+1) ∣ L.h x y := by
    let q := L.integralQuadratic D.uniformizer i D.uniformizer_irreducible.ne_zero
    have hk : D.reduction (q.polarBilin x y) = 0 ↔ D.uniformizer ∣ q.polarBilin x y := by
      change q.polarBilin x y ∈ RingHom.ker D.reduction ↔ _
      rw [D.reduction_kernel, Ideal.mem_span_singleton]
    have hval : QuadraticMap.polar (L.reducedIntegralQuadratic D i) x y =
        D.reduction (q.polarBilin x y) := by
      simp only [QuadraticMap.polar, reducedIntegralQuadratic_apply,
        QuadraticMap.polarBilin_apply_apply, ← map_sub]
      rfl
    rw [hval, hk, ← L.integralQuadratic_polar_spec D.uniformizer i D.uniformizer_irreducible.ne_zero x y,
      pow_succ]
    constructor
    · rintro ⟨a, ha⟩
      refine ⟨a, ?_⟩
      rw [ha]; ring
    · rintro ⟨a, ha⟩
      refine ⟨a, ?_⟩
      apply mul_left_cancel₀ (pow_ne_zero i D.uniformizer_irreducible.ne_zero)
      simpa only [mul_assoc] using ha
  change (L.reducedIntegralQuadratic D i x = 0 ∧
    ∀ y, QuadraticMap.polar (L.reducedIntegralQuadratic D i) x y = 0) ↔ _
  have hq := L.residualQuadratic_mk_eq_zero_iff_deep_norm D i x
  change L.reducedIntegralQuadratic D i x = 0 ↔ _ at hq
  exact and_congr hq (forall_congr' hp)

omit [IsDiscreteValuationRing A] [CharZero A] in
/-- Cross terms vanish modulo 2a whenever every pair is divisible by a. -/
theorem quadratic_sum_pairing_congruence {ι : Type*} (a : A) (s : Finset ι)
    (v : ι → Fin n → A) (hv : ∀ j ∈ s, ∀ k ∈ s, a ∣ L.h (v j) (v k)) :
    (2*a) ∣ L.Q (∑ j ∈ s, v j) - ∑ j ∈ s, L.Q (v j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Q, h]
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    have hd := ih (fun k hk l hl => hv k (Finset.mem_insert_of_mem hk) l (Finset.mem_insert_of_mem hl))
    have hp : a ∣ L.h (v j) (∑ k ∈ s, v k) := by
      rw [map_sum]
      apply Finset.dvd_sum
      intro k hk
      exact hv j (Finset.mem_insert_self j s) k (Finset.mem_insert_of_mem hk)
    have hc := mul_dvd_mul_left 2 hp
    have he := L.Q_polar (v j) (∑ k ∈ s, v k)
    convert dvd_add hd hc using 1
    dsimp only [QuadraticMap.polar] at he ⊢
    linear_combination he
end LocalDensityMass.BasedLattice

namespace LocalDensityMass
variable {A O ι : Type*} [CommRing A] [CommRing O] [Algebra A O] [Fintype ι]
/-- Literal basis coefficients detect divisibility in the whole integral algebra. -/
theorem basis_scalar_dvd_iff (b : Basis ι A O) (a : A) (x : O) :
    algebraMap A O a ∣ x ↔ ∀ j, a ∣ b.repr x j := by
  classical
  constructor
  · rintro ⟨y, rfl⟩ j
    refine ⟨b.repr y j, ?_⟩
    have h : algebraMap A O a * y = a • y := (Algebra.smul_def a y).symm
    rw [h, map_smul, Finsupp.smul_apply, smul_eq_mul]
  · intro h
    choose y hy using h
    refine ⟨∑ j, (y j) • b j, ?_⟩
    calc
      x = ∑ j, (b.repr x j) • b j := (b.sum_repr x).symm
      _ = algebraMap A O a * ∑ j, y j • b j := by
        simp only [hy, Algebra.smul_def, map_mul, Finset.mul_sum, mul_assoc]
end LocalDensityMass

namespace LocalDensityMass.BasedLattice
variable {A F κ O E : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2]
    [CommRing O] [IsDomain O] [Algebra A O]
    [Field E] [Algebra O E] [IsFractionRing O E] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ)
variable (hinj : Function.Injective (algebraMap A O))

/-- Every polar coefficient satisfies the whole deeper divisibility test. -/
theorem scalarCoefficient_kernel_pairing {ι : Type*} [Fintype ι]
    (b : Basis ι A O) (i : ℕ) (x : Fin n → O)
    (hx : ∀ y : L.normLattice D.uniformizer i,
      (algebraMap A O D.uniformizer)^(i+1) ∣
        (L.receivingLattice (E := E) hinj).h x (fun k => algebraMap A O (y.val k)))
    (j : ι) (y : L.normLattice D.uniformizer i) :
    D.uniformizer^(i+1) ∣ L.h (L.scalarCoefficient b x j) y := by
  rw [← L.scalarCoefficient_pairing (E := E) hinj b x y j]
  exact (basis_scalar_dvd_iff b (D.uniformizer^(i+1)) _).mp (by simpa only [map_pow] using hx y) j

end LocalDensityMass.BasedLattice
