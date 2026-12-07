import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.GramCongruenceBridge
import Mathlib.Order.Sym2
import Mathlib.Data.Sym.Card

/-! Stabilization of the Gram congruence counts and signed density sequence
in `eq:bilinear-density-definition`. The residue cardinal in Hanke's recurrence
is Fintype.card κ because D.reduction has kernel (π), the maximal ideal.
There are (n+1).choose 2 = n(n+1)/2 upper coordinates by Mathlib's
`Sym2.sortEquiv`, and n² is their count plus orthogonalDimension n.
Cancelling the positive power of q gives
congruenceCount (K+1) = q^orthogonalDimension · congruenceCount K
for every K ≥ 2d+1, with the same existential d as in Hanke’s recurrence. The signed density
sequence with its factor 1/2 is constant from 2d+1, and HasLocalDensity
holds at that finite-level value. -/
noncomputable section
namespace LocalDensityMass

/-- The upper Gram index has (n+1).choose 2 elements. -/
theorem gramUpperIndex_card (n : ℕ) :
    Fintype.card (BasedLattice.GramUpperIndex n) = (n + 1).choose 2 := by
  have h := Fintype.card_congr (Sym2.sortEquiv (α := Fin n))
  rw [Sym2.card, Fintype.card_fin] at h
  exact h.symm

/-- n·n is the upper count plus the orthogonal dimension n(n-1)/2. -/
theorem gram_index_split (n : ℕ) :
    n * n = (n + 1).choose 2 + orthogonalDimension n := by
  unfold orthogonalDimension
  rw [Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_comm (n + 1) n]
  have h1 := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have h2 := Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self n)
  rcases n with _ | m
  · simp
  · simp only [Nat.add_sub_cancel] at h2 ⊢
    nlinarith [h1, h2]

variable {A F κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2]

/-- Hanke's canonical residue cardinal is the same Fintype.card κ of the base. -/
theorem DyadicBase.hankeQ_eq_card (D : DyadicBase A κ) :
    LocalDensityMass.Hanke.DVR.q A = Fintype.card κ := by
  unfold LocalDensityMass.Hanke.DVR.q
  have hker : RingHom.ker D.reduction = IsLocalRing.maximalIdeal A := by
    rw [D.reduction_kernel, D.uniformizer_irreducible.maximalIdeal_eq]
  have e : IsLocalRing.ResidueField A ≃ κ :=
    ((Ideal.quotEquivOfEq hker.symm).trans
      (RingHom.quotientKerEquivOfSurjective D.reduction_surjective)).toEquiv
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]

variable (D : DyadicBase A κ) {n : ℕ} (L : BasedLattice A F n)

/-- The congruence counts stabilize: congruenceCount (K+1) =
q^orthogonalDimension · congruenceCount K at every K ≥ 2d+1. -/
theorem congruenceCount_eventually_succ :
    ∃ d : ℕ, ∀ K : ℕ, 2 * d + 1 ≤ K →
      congruenceCount D L (K + 1) =
        Fintype.card κ ^ orthogonalDimension n * congruenceCount D L K := by
  obtain ⟨d, hd⟩ := L.congruenceCount_recurrence D
  refine ⟨d, fun K hK => ?_⟩
  have h := hd K hK
  rw [D.hankeQ_eq_card, gramUpperIndex_card, Fintype.card_prod, Fintype.card_fin,
    gram_index_split n, pow_add] at h
  have hq : 0 < Fintype.card κ ^ (n + 1).choose 2 := pow_pos Fintype.card_pos _
  apply Nat.eq_of_mul_eq_mul_right hq
  rw [h]
  ring

/-- One count step leaves the signed unhalved density unchanged. -/
theorem unhalvedDensitySequence_succ_of_count (K : ℕ)
    (h : congruenceCount D L (K + 1) =
      Fintype.card κ ^ orthogonalDimension n * congruenceCount D L K) :
    unhalvedDensitySequence D L (K + 1) = unhalvedDensitySequence D L K := by
  have hq : (Fintype.card κ : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  have key : (Fintype.card κ : ℝ) ^ (-(((K : ℤ) + 1) * (orthogonalDimension n : ℤ))) *
      (Fintype.card κ : ℝ) ^ orthogonalDimension n =
        (Fintype.card κ : ℝ) ^ (-((K : ℤ) * (orthogonalDimension n : ℤ))) := by
    rw [← zpow_natCast (Fintype.card κ : ℝ) (orthogonalDimension n), ← zpow_add₀ hq]
    congr 1
    ring
  unfold unhalvedDensitySequence
  rw [h]
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
  rw [← mul_assoc, key]

/-- The signed density sequence, with the factor 1/2, is constant from 2d+1 on. -/
theorem densitySequence_eventually_const :
    ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r → densitySequence D L r = densitySequence D L r₀ := by
  obtain ⟨d, hd⟩ := congruenceCount_eventually_succ D L
  refine ⟨2 * d + 1, fun r hr => ?_⟩
  induction r, hr using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    rw [← ih]
    unfold densitySequence
    rw [unhalvedDensitySequence_succ_of_count D L k (hd k hk)]

/-- The local density exists and equals the same finite-level value. -/
theorem exists_hasLocalDensity_eq_densitySequence :
    ∃ r₀ : ℕ, HasLocalDensity D L (densitySequence D L r₀) := by
  obtain ⟨r₀, h⟩ := densitySequence_eventually_const D L
  refine ⟨r₀, ?_⟩
  unfold HasLocalDensity
  apply tendsto_const_nhds.congr'
  filter_upwards [Filter.eventually_ge_atTop r₀] with r hr
  exact (h r hr).symm

end LocalDensityMass
