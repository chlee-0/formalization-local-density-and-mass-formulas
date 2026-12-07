import LocalDensityMass.Geometry.Components.OddComponents.TwistDescendedPoints
import LocalDensityMass.Invariants.FiniteGaussSum
import Mathlib.FieldTheory.Finite.Trace

/-! The twist automorphism on B ⊗[A] κ is the q-Frobenius, as used in
`lem:auxiliary-plane-twist`.

"Choose τ ∈ A with Tr_{κ/F_2}(τ̄) = 1 ... The polynomial X^2 + X − τ has
irreducible reduction ... A^(2) = A[θ], θ^2 + θ = τ, is the ring of integers of the unramified
quadratic extension." Here κ is a finite field of characteristic 2, viewed as an A-algebra, B = A[θ]
and θ_κ = θ ⊗ 1 ∈ B ⊗[A] κ. With q = card κ:
* θ_κ^2 + θ_κ = τ̄ (`thetaResidue_sq`), every z is c + d θ_κ with c, d ∈ κ (`residue_decomp`), and
 θ_κ^(2^k) = θ_κ + Σ_{i<k} τ̄^(2^i) (`thetaResidue_pow_two_pow`).
* If Tr_{κ/F_2}(τ̄) = 1, then θ_κ^q = θ_κ + 1 (`thetaResidue_pow_card`), by the Mathlib trace formula
 Tr(t) = Σ_{i<[κ:F_2]} t^(2^i).
* Hence σ_κ = σ ⊗ id is the q-power Frobenius on B ⊗[A] κ: σ_κ(z) = z^q for every z
 (`twistSigmaT_eq_pow_card`).
* With the same trace condition every nonzero z is a unit (`twistResidue_isUnit`): z σ_κ(z) is the
 image of the norm c^2 + cd + τ̄ d^2, which is nonzero by `no_root_of_trace_one`.
Source instance: κ is an A-algebra through the same residue map D.reduction (`sourceTwistResidue_*`). -/
noncomputable section
open scoped TensorProduct
universe u
namespace LocalDensityMass.BasedLattice

section Residue
variable {A : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [CharZero A] (τ : A)
  (κ : Type u) [Field κ] [Fintype κ] [CharP κ 2] [Algebra A κ]

local instance : Algebra (ZMod 2) κ := ZMod.algebra κ 2

/-- θ_κ = θ ⊗ 1 in B ⊗[A] κ. -/
def thetaResidue : TwistRing τ ⊗[A] κ := theta τ ⊗ₜ[A] (1 : κ)

theorem twoResidue : (2 : TwistRing τ ⊗[A] κ) = 0 := by
  have h : (2 : TwistRing τ ⊗[A] κ) =
      (Algebra.TensorProduct.includeRight : κ →ₐ[A] TwistRing τ ⊗[A] κ) (2 : κ) := by
    rw [map_ofNat]
  rw [h, CharTwo.two_eq_zero, map_zero]

/-- θ_κ^2 + θ_κ = τ̄. -/
theorem thetaResidue_sq :
    thetaResidue τ κ ^ 2 + thetaResidue τ κ =
      (Algebra.TensorProduct.includeRight : κ →ₐ[A] TwistRing τ ⊗[A] κ) (algebraMap A κ τ) := by
  have h := congrArg (Algebra.TensorProduct.includeLeft : TwistRing τ →ₐ[A] TwistRing τ ⊗[A] κ)
    (theta_relation τ)
  rw [map_add, map_pow, AlgHom.commutes,
    ← AlgHom.commutes (Algebra.TensorProduct.includeRight : κ →ₐ[A] TwistRing τ ⊗[A] κ)] at h
  exact h

/-- Every z ∈ B ⊗[A] κ is c + d θ_κ. -/
theorem residue_decomp (z : TwistRing τ ⊗[A] κ) :
    (Algebra.TensorProduct.includeRight : κ →ₐ[A] TwistRing τ ⊗[A] κ) (twistCoordCT τ κ z) +
      (Algebra.TensorProduct.includeRight : κ →ₐ[A] TwistRing τ ⊗[A] κ) (twistCoordDT τ κ z) *
        thetaResidue τ κ = z := by
  rw [Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.includeRight_apply,
    thetaResidue, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  exact twistCoordsT_decomp τ κ z

/-- θ_κ^(2^k) = θ_κ + Σ_{i<k} τ̄^(2^i). -/
theorem thetaResidue_pow_two_pow (k : ℕ) :
    thetaResidue τ κ ^ (2 ^ k) = thetaResidue τ κ +
      (Algebra.TensorProduct.includeRight : κ →ₐ[A] TwistRing τ ⊗[A] κ)
        (∑ i ∈ Finset.range k, (algebraMap A κ τ) ^ (2 ^ i)) := by
  have h2 := twoResidue τ κ
  have hrel := thetaResidue_sq τ κ
  induction k with
  | zero => simp
  | succ k ih =>
    have hS : (∑ i ∈ Finset.range (k + 1), (algebraMap A κ τ) ^ (2 ^ i)) =
        (∑ i ∈ Finset.range k, (algebraMap A κ τ) ^ (2 ^ i)) ^ 2 + algebraMap A κ τ := by
      rw [Finset.sum_range_succ', sum_pow_char, pow_zero, pow_one]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [← pow_mul, ← pow_succ]
    rw [pow_succ, pow_mul, ih, hS, map_add, map_pow]
    linear_combination hrel + (thetaResidue τ κ *
      (Algebra.TensorProduct.includeRight : κ →ₐ[A] TwistRing τ ⊗[A] κ)
        (∑ i ∈ Finset.range k, (algebraMap A κ τ) ^ (2 ^ i)) - thetaResidue τ κ) * h2

theorem card_eq_two_pow_finrank : Fintype.card κ = 2 ^ Module.finrank (ZMod 2) κ := by
  rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := κ), ZMod.card]

/-- If Tr_{κ/F_2}(τ̄) = 1, then θ_κ^q = θ_κ + 1. -/
theorem thetaResidue_pow_card (hτ : Algebra.trace (ZMod 2) κ (algebraMap A κ τ) = 1) :
    thetaResidue τ κ ^ Fintype.card κ = thetaResidue τ κ + 1 := by
  have htr := FiniteField.algebraMap_trace_eq_sum_pow (ZMod 2) κ (algebraMap A κ τ)
  rw [hτ, map_one, Nat.card_zmod] at htr
  rw [card_eq_two_pow_finrank κ, thetaResidue_pow_two_pow, ← htr, map_one]

/-- **Frobenius.** If Tr_{κ/F_2}(τ̄) = 1, then σ_κ(z) = z^q on B ⊗[A] κ. -/
theorem twistSigmaT_eq_pow_card (hτ : Algebra.trace (ZMod 2) κ (algebraMap A κ τ) = 1)
    (z : TwistRing τ ⊗[A] κ) : twistSigmaT τ κ z = z ^ Fintype.card κ := by
  haveI : CharP (TwistRing τ ⊗[A] κ) 2 :=
    charP_of_injective_ringHom
      (f := (Algebra.TensorProduct.includeRight : κ →ₐ[A] TwistRing τ ⊗[A] κ).toRingHom)
      (includeRightT_injective τ κ) 2
  have hι (c : κ) : twistSigmaT τ κ
      ((Algebra.TensorProduct.includeRight : κ →ₐ[A] TwistRing τ ⊗[A] κ) c) =
        (Algebra.TensorProduct.includeRight : κ →ₐ[A] TwistRing τ ⊗[A] κ) c := by
    rw [Algebra.TensorProduct.includeRight_apply, twistSigmaT, Algebra.TensorProduct.map_tmul,
      map_one, AlgHom.id_apply]
  have hθ : twistSigmaT τ κ (thetaResidue τ κ) = thetaResidue τ κ + 1 := by
    have h : twistSigmaT τ κ (thetaResidue τ κ) = -1 - thetaResidue τ κ := by
      rw [thetaResidue, twistSigmaT, Algebra.TensorProduct.map_tmul, sigma_theta, AlgHom.id_apply,
        TensorProduct.sub_tmul, TensorProduct.neg_tmul, ← Algebra.TensorProduct.one_def]
    rw [h]
    linear_combination (-1 - thetaResidue τ κ) * twoResidue τ κ
  have hcard := card_eq_two_pow_finrank κ
  obtain ⟨c, d, hdec⟩ : ∃ c d : κ,
      (Algebra.TensorProduct.includeRight : κ →ₐ[A] TwistRing τ ⊗[A] κ) c +
        (Algebra.TensorProduct.includeRight : κ →ₐ[A] TwistRing τ ⊗[A] κ) d * thetaResidue τ κ = z :=
    ⟨_, _, residue_decomp τ κ z⟩
  subst hdec
  rw [map_add, map_mul, hι, hι, hθ, hcard, add_pow_char_pow, mul_pow,
    ← map_pow (Algebra.TensorProduct.includeRight : κ →ₐ[A] TwistRing τ ⊗[A] κ) c,
    ← map_pow (Algebra.TensorProduct.includeRight : κ →ₐ[A] TwistRing τ ⊗[A] κ) d, ← hcard,
    FiniteField.pow_card c, FiniteField.pow_card d, thetaResidue_pow_card τ κ hτ]

/-- z σ_κ(z) is the image of the norm c^2 + cd + τ̄ d^2. -/
theorem residue_mul_sigma (c d : κ) :
    ((Algebra.TensorProduct.includeRight : κ →ₐ[A] TwistRing τ ⊗[A] κ) c +
        (Algebra.TensorProduct.includeRight : κ →ₐ[A] TwistRing τ ⊗[A] κ) d * thetaResidue τ κ) *
      ((Algebra.TensorProduct.includeRight : κ →ₐ[A] TwistRing τ ⊗[A] κ) c +
        (Algebra.TensorProduct.includeRight : κ →ₐ[A] TwistRing τ ⊗[A] κ) d *
          (thetaResidue τ κ + 1)) =
      (Algebra.TensorProduct.includeRight : κ →ₐ[A] TwistRing τ ⊗[A] κ)
        (c ^ 2 + c * d + d ^ 2 * algebraMap A κ τ) := by
  rw [map_add, map_add, map_pow, map_mul, map_mul, map_pow]
  linear_combination
    ((Algebra.TensorProduct.includeRight : κ →ₐ[A] TwistRing τ ⊗[A] κ) d) ^ 2 * thetaResidue_sq τ κ +
    ((Algebra.TensorProduct.includeRight : κ →ₐ[A] TwistRing τ ⊗[A] κ) c *
      (Algebra.TensorProduct.includeRight : κ →ₐ[A] TwistRing τ ⊗[A] κ) d * thetaResidue τ κ) *
        twoResidue τ κ

/-- **Units.** If Tr_{κ/F_2}(τ̄) = 1, every nonzero element of B ⊗[A] κ is a unit. -/
theorem twistResidue_isUnit (hτ : Algebra.trace (ZMod 2) κ (algebraMap A κ τ) = 1)
    (z : TwistRing τ ⊗[A] κ) (hz : z ≠ 0) : IsUnit z := by
  obtain ⟨c, d, hdec⟩ : ∃ c d : κ,
      (Algebra.TensorProduct.includeRight : κ →ₐ[A] TwistRing τ ⊗[A] κ) c +
        (Algebra.TensorProduct.includeRight : κ →ₐ[A] TwistRing τ ⊗[A] κ) d * thetaResidue τ κ = z :=
    ⟨_, _, residue_decomp τ κ z⟩
  subst hdec
  have hN0 : c ^ 2 + c * d + d ^ 2 * algebraMap A κ τ ≠ 0 := by
    by_cases hd : d = 0
    · subst hd
      have hc : c ≠ 0 := by
        rintro rfl
        apply hz
        simp only [map_zero, zero_mul, add_zero]
      simpa using hc
    · have h1 := no_root_of_trace_one (algebraMap A κ τ) hτ (c / d)
      have h2 : c ^ 2 + c * d + d ^ 2 * algebraMap A κ τ =
          d ^ 2 * ((c / d) ^ 2 + c / d + algebraMap A κ τ) := by
        field_simp <;> ring
      rw [h2]
      exact mul_ne_zero (pow_ne_zero 2 hd) h1
  refine IsUnit.of_mul_eq_one
    (((Algebra.TensorProduct.includeRight : κ →ₐ[A] TwistRing τ ⊗[A] κ) c +
        (Algebra.TensorProduct.includeRight : κ →ₐ[A] TwistRing τ ⊗[A] κ) d *
          (thetaResidue τ κ + 1)) *
      (Algebra.TensorProduct.includeRight : κ →ₐ[A] TwistRing τ ⊗[A] κ)
        ((c ^ 2 + c * d + d ^ 2 * algebraMap A κ τ)⁻¹)) ?_
  rw [← mul_assoc, residue_mul_sigma, ← map_mul, mul_inv_cancel₀ hN0, map_one]

end Residue

section Source
variable {A κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [CharZero A]
    [Field κ] [Fintype κ] [CharP κ 2]
variable (D : DyadicBase A κ) (τ : A)

local instance : Algebra (ZMod 2) κ := ZMod.algebra κ 2

/-- With κ an A-algebra through the same residue map D.reduction and Tr(τ̄) = 1, the twist on
B ⊗[A] κ is the q-Frobenius. -/
theorem twistResidue_sigma_eq_pow_card
    (hτ : Algebra.trace (ZMod 2) κ (D.reduction τ) = 1) :
    letI := D.reduction.toAlgebra
    ∀ z : TwistRing τ ⊗[A] κ, twistSigmaT τ κ z = z ^ Fintype.card κ := by
  letI := D.reduction.toAlgebra
  exact twistSigmaT_eq_pow_card τ κ hτ

/-- With κ an A-algebra through the same residue map and Tr(τ̄) = 1, every nonzero element of
B ⊗[A] κ is a unit. -/
theorem twistResidue_isUnit_of_trace_eq_one
    (hτ : Algebra.trace (ZMod 2) κ (D.reduction τ) = 1) :
    letI := D.reduction.toAlgebra
    ∀ z : TwistRing τ ⊗[A] κ, z ≠ 0 → IsUnit z := by
  letI := D.reduction.toAlgebra
  exact twistResidue_isUnit τ κ hτ

end Source

end LocalDensityMass.BasedLattice
