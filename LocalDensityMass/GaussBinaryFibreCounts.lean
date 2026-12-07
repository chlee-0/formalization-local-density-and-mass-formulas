import LocalDensityMass.Invariants.GaussBinarySign
import LocalDensityMass.Lattice.HyperbolicZeroCount

/-! The binary Gauss signs from the fibre counts in the expanded manuscript. -/

noncomputable section
open scoped BigOperators
namespace LocalDensityMass.BasedLattice

variable {κ : Type*} [Field κ] [Fintype κ] [CharP κ 2]
local notation "q" => Nat.card κ

private theorem card_eq_zero_add_nonzero_mul (P : κ × κ → κ)
    (hP : ∀ s x y, P (s * x, s * y) = s ^ 2 * P (x, y)) :
    q * q = (q - 1) * Nat.card {v // P v = 1} + Nat.card {v // P v = 0} := by
  classical
  calc
    _ = Nat.card (κ × κ) := by rw [Nat.card_prod]
    _ = ∑ t : κ, Nat.card {v // P v = t} := by
      rw [← Nat.card_congr (Equiv.sigmaFiberEquiv P), Nat.card_sigma]
    _ = _ := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : κ))]
      rw [Finset.sum_congr rfl (fun t ht => by
        rw [← Nat.card_congr (binaryResidueFiberEquiv P hP t (Finset.ne_of_mem_erase ht))])]
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ (0 : κ)),
        Finset.card_univ, ← Nat.card_eq_fintype_card, Nat.cast_id]

/-- The zero and nonzero fibre counts of the split binary residue form. -/
theorem card_splitResidue_fibres :
    Nat.card {v : κ × κ // v.1 * v.2 = 0} = 2 * q - 1 ∧
      ∀ c : κ, c ≠ 0 → Nat.card {v : κ × κ // v.1 * v.2 = c} = q - 1 := by
  let H := QuadraticMap.linMulLin (LinearMap.fst κ κ κ) (LinearMap.snd κ κ κ)
  let E : {v : κ × κ // v.1 * v.2 = 0} ≃
      {z : Fin 1 → κ × κ // (QuadraticMap.pi (fun _ : Fin 1 => H)) z = 0} :=
    (LinearEquiv.funUnique (Fin 1) κ (κ × κ)).symm.toEquiv.subtypeEquiv (fun v => by
      simp [H, QuadraticMap.pi_apply, QuadraticMap.linMulLin_apply])
  let m := q - 1
  have hq : 1 < q := by simpa only [Nat.card_eq_fintype_card] using Fintype.one_lt_card (α := κ)
  have hm : m + 1 = q := by dsimp [m]; omega
  have hz : Nat.card {v : κ × κ // v.1 * v.2 = 0} = q + m := by
    rw [Nat.card_congr E]
    simpa [H, m] using hyperbolic_zero_card κ 1
  refine ⟨hz.trans (by dsimp [m]; omega), fun c hc => ?_⟩
  let P := fun v : κ × κ => v.1 * v.2
  have hP : ∀ s x y, P (s * x, s * y) = s ^ 2 * P (x, y) := fun s x y => by dsimp [P]; ring
  have htotal := card_eq_zero_add_nonzero_mul P hP
  change q * q = m * Nat.card {v : κ × κ // v.1 * v.2 = 1} +
    Nat.card {v : κ × κ // v.1 * v.2 = 0} at htotal
  rw [hz] at htotal
  have hfactor : q * q = m * m + (q + m) := by
    calc
      _ = (m + 1) * (m + 1) := congrArg (fun n : ℕ => n * n) hm.symm
      _ = m * m + ((m + 1) + m) := by ring
      _ = _ := by rw [hm]
  have hcard : Nat.card {v : κ × κ // v.1 * v.2 = 1} = m := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < m by dsimp [m]; omega)
    exact Nat.add_right_cancel (htotal.symm.trans hfactor)
  exact (Nat.card_congr (binaryResidueFiberEquiv P hP c hc)).symm.trans hcard

local instance gaussBinaryFibrePrimeField : Algebra (ZMod 2) κ := ZMod.algebra κ 2

/-- The zero and nonzero fibre counts of the nonsplit binary residue form. -/
theorem card_twistedResidue_fibres (t : κ) (ht : Algebra.trace (ZMod 2) κ t = 1) :
    Nat.card {v : κ × κ // v.1 * v.2 + t * (v.1 + v.2)^2 = 0} = 1 ∧
      ∀ c : κ, c ≠ 0 → Nat.card {v : κ × κ // v.1 * v.2 + t * (v.1 + v.2)^2 = c} = q + 1 := by
  let m := q - 1
  have hq : 1 < q := by simpa only [Nat.card_eq_fintype_card] using Fintype.one_lt_card (α := κ)
  have hm : m + 1 = q := by dsimp [m]; omega
  have hz := card_twistedResidue_zero t ht
  refine ⟨hz, fun c hc => ?_⟩
  let P := fun v : κ × κ => v.1 * v.2 + t * (v.1 + v.2)^2
  have hP : ∀ s x y, P (s * x, s * y) = s ^ 2 * P (x, y) := fun s x y => by dsimp [P]; ring
  have htotal := card_eq_zero_add_nonzero_mul P hP
  change q * q = m * Nat.card {v : κ × κ // v.1 * v.2 + t * (v.1 + v.2)^2 = 1} +
    Nat.card {v : κ × κ // v.1 * v.2 + t * (v.1 + v.2)^2 = 0} at htotal
  rw [hz] at htotal
  have hfactor : q * q = m * (q + 1) + 1 := by
    calc
      _ = (m + 1) * (m + 1) := congrArg (fun n : ℕ => n * n) hm.symm
      _ = m * ((m + 1) + 1) + 1 := by ring
      _ = _ := by rw [hm]
  have hcard : Nat.card {v : κ × κ // v.1 * v.2 + t * (v.1 + v.2)^2 = 1} = q + 1 := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < m by dsimp [m]; omega)
    exact Nat.add_right_cancel (htotal.symm.trans hfactor)
  exact (Nat.card_congr (binaryResidueFiberEquiv P hP c hc)).symm.trans hcard

variable {A F : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [CharZero A]
    [Field F] [Algebra A F] [IsFractionRing A F]
variable (D : DyadicBase A κ)
local notation "e" => D.ramificationIndex
local notation:max "R" m:arg => CongruenceRing D.uniformizer m

theorem gaussSum_hyperbolicPlane_via_fibres (j : ℕ) (χ : AddChar (R (e + j + 1)) ℂ)
    (hχ : IsSoclePrimitive D (e + j + 1) χ) :
    (hyperbolicPlane (F := F) D j).gaussSum D (e + j + 1) χ = (q : ℂ)⁻¹ := by
  have ⟨hz, hc⟩ := card_splitResidue_fibres (κ := κ)
  rw [gaussSum_hyperbolicPlane_eq_fiberDifference D j χ hχ, hz, hc 1 one_ne_zero]
  have hq : 1 ≤ q := Nat.card_pos
  have hn : (q : ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hq
  rw [Nat.cast_sub (show 1 ≤ 2 * q by omega), Nat.cast_sub hq]
  push_cast
  field_simp [hn]
  ring

theorem gaussSum_twistedPlane_via_fibres (j : ℕ) (τ : A)
    (hτ : Algebra.trace (ZMod 2) κ (D.reduction τ) = 1)
    (χ : AddChar (R (e + j + 1)) ℂ) (hχ : IsSoclePrimitive D (e + j + 1) χ) :
    (twistedPlane (F := F) D j τ).gaussSum D (e + j + 1) χ = -(q : ℂ)⁻¹ := by
  have ⟨hz, hc⟩ := card_twistedResidue_fibres (D.reduction τ) hτ
  rw [gaussSum_twistedPlane_eq_fiberDifference D j τ χ hχ, hz, hc 1 one_ne_zero]
  have hn : (q : ℂ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := κ)).ne'
  push_cast
  field_simp [hn]
  ring

end LocalDensityMass.BasedLattice
