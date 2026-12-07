import LocalDensityMass.Foundations.GroupSchemes.SingularPartnerCount
import LocalDensityMass.Lattice.HyperbolicZeroCount

/-! All ordered hyperbolic pairs in the same quadratic space. Counting is by
singular vectors and all partners, without an orbit or basis certificate. -/
noncomputable section
open scoped BigOperators
namespace LocalDensityMass
universe u v
variable {k : Type u} {V : Type v} [Field k] [AddCommGroup V] [Module k V]

private def hyperbolicPairsEquiv (Q : QuadraticForm k V) :
    {p : V × V // Q p.1 = 0 ∧ Q p.2 = 0 ∧ Q.polarBilin p.1 p.2 = 1} ≃
      Σ s : {v : V // Q v = 0 ∧ v ≠ 0},
        {w : V // Q w = 0 ∧ Q.polarBilin s.val w = 1} where
  toFun p := ⟨⟨p.val.1, p.property.1, by
      intro h
      have hz : (0 : k) = 1 := by
        simpa only [h, map_zero, LinearMap.zero_apply] using p.property.2.2
      exact zero_ne_one hz⟩, ⟨p.val.2, p.property.2⟩⟩
  invFun s := ⟨(s.1.val, s.2.val), s.1.property.1, s.2.property⟩
  left_inv p := by apply Subtype.ext; rfl
  right_inv s := by rcases s with ⟨⟨v,hv⟩,⟨w,hw⟩⟩; rfl

/-- ALL ordered singular pairs with full polar pairing one, over any finite
field. The first vector is internally nonzero; zero-dimensional and anisotropic
spaces contribute zero rather than a fictitious orbit. -/
theorem nondegenerate_hyperbolicPair_card [Fintype k] [FiniteDimensional k V]
    (Q : QuadraticForm k V) (hB : Q.polarBilin.Nondegenerate) :
    Nat.card {p : V × V // Q p.1 = 0 ∧ Q p.2 = 0 ∧ Q.polarBilin p.1 p.2 = 1} =
      Nat.card {v : V // Q v = 0 ∧ v ≠ 0} * Nat.card k ^ (Module.finrank k V - 2) := by
  classical
  letI : Fintype V := Fintype.ofEquiv (Fin (Module.finrank k V) → k)
    (Module.finBasis k V).equivFun.toEquiv.symm
  rw [Nat.card_congr (hyperbolicPairsEquiv Q), Nat.card_sigma]
  calc
    _ = ∑ _s : {v : V // Q v = 0 ∧ v ≠ 0},
        Nat.card k ^ (Module.finrank k V - 2) := by
      apply Finset.sum_congr rfl
      intro s _
      exact nondegenerate_singularPartner_card Q hB s.val s.property.2 s.property.1
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Nat.card_eq_fintype_card, Nat.cast_id]

namespace BasedLattice
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- The same even residual form: all ordered hyperbolic pairs,
without requiring splitness or a regularity/count certificate. -/
theorem density_residualEven_hyperbolicPair_card (i : ℕ)
    (heven : L.residualDimension D i % 2 = 0) :
    Nat.card {p : L.Residual D i × L.Residual D i //
      L.residualQuadratic D i p.1 = 0 ∧ L.residualQuadratic D i p.2 = 0 ∧
      letI := L.residualModule D i
      (L.residualQuadratic D i).polarBilin p.1 p.2 = 1} =
      Nat.card {v : L.Residual D i // L.residualQuadratic D i v = 0 ∧ v ≠ 0} *
        Nat.card κ ^ (L.residualDimension D i - 2) := by
  classical
  letI := L.residualModule D i
  letI := L.residual_finiteDimensional D i
  letI : Fintype (L.Residual D i) := Fintype.ofEquiv
    (Fin (Module.finrank κ (L.Residual D i)) → κ)
    (Module.finBasis κ (L.Residual D i)).equivFun.toEquiv.symm
  rw [Nat.card_congr (hyperbolicPairsEquiv (L.residualQuadratic D i)), Nat.card_sigma]
  calc
    _ = ∑ _s : {v : L.Residual D i // L.residualQuadratic D i v = 0 ∧ v ≠ 0},
        Nat.card κ ^ (L.residualDimension D i - 2) := by
      apply Finset.sum_congr rfl
      intro s _
      exact L.density_residualEven_singularPartner_card D i heven
        s.val s.property.2 s.property.1
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Nat.card_eq_fintype_card, Nat.cast_id]

/-- Explicit all ordered-pair count on the same split even residual
quotient, including the zero residual, with IsSplit as the only new premise. -/
theorem density_residualSplit_hyperbolicPair_card (i : ℕ)
    (heven : L.residualDimension D i % 2 = 0)
    (hsplit : letI := L.residualModule D i
      ClassicalCriteria.FiniteQuadraticOrders.IsSplit (L.residualQuadratic D i)) :
    Nat.card {p : L.Residual D i × L.Residual D i //
      L.residualQuadratic D i p.1 = 0 ∧ L.residualQuadratic D i p.2 = 0 ∧
      letI := L.residualModule D i
      (L.residualQuadratic D i).polarBilin p.1 p.2 = 1} =
      (Nat.card κ ^ (L.residualDimension D i / 2) - 1) *
        (Nat.card κ ^ (L.residualDimension D i / 2 - 1) + 1) *
        Nat.card κ ^ (L.residualDimension D i - 2) := by
  rw [L.density_residualEven_hyperbolicPair_card D i heven,
    L.density_residualSplit_nonzeroZero_card D i heven hsplit]

end BasedLattice
end LocalDensityMass
