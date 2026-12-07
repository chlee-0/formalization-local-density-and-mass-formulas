import LocalDensityMass.Foundations.GroupSchemes.SingularPartnerCount

/-! Count every normalized ordered pair by its nonzero first vector
and the whole affine fibre of its pairing functional. -/
noncomputable section
open scoped BigOperators
universe u v
namespace LocalDensityMass.Quadratic
variable {K : Type u} {W : Type v} [Field K] [CharP K 2]
  [AddCommGroup W] [Module K W]

private def normalizedPairsEquiv (B : LinearMap.BilinForm K W) :
    {p : W × W // B p.1 p.2 = 1} ≃
      Σ e : {v : W // v ≠ 0}, {f : W // B e.val f = 1} where
  toFun p := ⟨⟨p.val.1, by
      intro h
      have hz : (0 : K) = 1 := by
        simpa only [h, map_zero, LinearMap.zero_apply] using p.property
      exact zero_ne_one hz⟩, ⟨p.val.2, p.property⟩⟩
  invFun s := ⟨(s.1.val, s.2.val), s.2.property⟩
  left_inv p := by apply Subtype.ext; rfl
  right_inv s := by rcases s with ⟨⟨e,he⟩,⟨f,hf⟩⟩; rfl

/-- ALL normalized ordered pairs in the same finite alternating space.
The zero space contributes zero; no pair or basis is supplied by the caller. -/
theorem symplecticPair_card [Fintype K] [FiniteDimensional K W]
    (B : LinearMap.BilinForm K W) (hB : B.IsAlt) (hN : B.Nondegenerate) :
    Nat.card {p : W × W // B p.1 p.2 = 1} =
      (Nat.card K ^ Module.finrank K W - 1) *
        Nat.card K ^ (Module.finrank K W - 1) := by
  classical
  letI : Fintype W := Fintype.ofEquiv (Fin (Module.finrank K W) → K)
    (Module.finBasis K W).equivFun.toEquiv.symm
  have hnonzero : Nat.card {e : W // e ≠ 0} = Nat.card W - 1 := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
      Fintype.card_subtype_eq]
  calc
    _ = ∑ e : {v : W // v ≠ 0}, Nat.card {f : W // B e.val f = 1} := by
      rw [Nat.card_congr (normalizedPairsEquiv B), Nat.card_sigma]
    _ = ∑ _e : {v : W // v ≠ 0}, Nat.card K ^ (Module.finrank K W - 1) := by
      apply Finset.sum_congr rfl
      intro e _
      have hf : B e.val ≠ 0 := by
        intro h
        apply e.property
        apply hN.1 e.val
        intro w
        exact congrArg (fun f : Module.Dual K W => f w) h
      exact linearFunctional_fibre_one_card (B e.val) hf
    _ = Nat.card {e : W // e ≠ 0} * Nat.card K ^ (Module.finrank K W - 1) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Nat.card_eq_fintype_card, Nat.cast_id]
    _ = _ := by rw [hnonzero, Module.natCard_eq_pow_finrank (K := K)]

/-- Explicit positive-even-rank count used by the full-group recurrence. -/
theorem symplecticPair_card_of_finrank_eq_two_mul [Fintype K] [FiniteDimensional K W]
    (B : LinearMap.BilinForm K W) (hB : B.IsAlt) (hN : B.Nondegenerate)
    (r : ℕ) (hr : 0 < r) (hd : Module.finrank K W = 2*r) :
    Nat.card {p : W × W // B p.1 p.2 = 1} =
      (Nat.card K ^ (2*r) - 1) * Nat.card K ^ (2*r-1) := by
  rw [symplecticPair_card B hB hN, hd]

end LocalDensityMass.Quadratic
