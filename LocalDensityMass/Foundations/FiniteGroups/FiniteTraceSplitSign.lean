import LocalDensityMass.Foundations.FiniteGroups.FiniteTraceSplitCriterion
import LocalDensityMass.LocalDensity.Dyadic.DensityResidualNormalized

/-!
The coordinate-free Gauss sum uses the integer split/nonsplit sign.
The even residual specialization keeps the same quadratic form and
existing density sign. No arbitrary-given-basis Arf identity is asserted.
-/
noncomputable section
open scoped BigOperators

namespace LocalDensityMass.FiniteTrace

universe u
variable {k V : Type u} [Field k] [Fintype k] [CharP k 2]
variable [AddCommGroup V] [Module k V] [FiniteDimensional k V]

/-- Every nonzero scalar gives the vector sum with the existing signed
integer split sign. The zero space is included. No split certificate is input. -/
theorem sum_quadratic_eq_splitSign (Q : QuadraticForm k V)
    (hB : Q.polarBilin.Nondegenerate) (r : ℕ)
    (hdim : Module.finrank k V = 2 * r) (t : k) (ht : t ≠ 0) :
    letI : Fintype V := Module.fintypeOfFintype (Module.finBasis k V)
    (∑ v : V, character k (t * Q v)) =
      (Nat.card k : ℂ) ^ r * (ClassicalCriteria.FiniteQuadraticOrders.sign Q : ℂ) := by
  classical
  letI : Fintype V := Module.fintypeOfFintype (Module.finBasis k V)
  by_cases hs : ClassicalCriteria.FiniteQuadraticOrders.IsSplit Q
  · simpa only [ClassicalCriteria.FiniteQuadraticOrders.sign, if_pos hs, Int.cast_one, mul_one]
      using sum_quadratic_of_isSplit Q hB r hdim hs t ht
  · obtain ⟨b, C, hC, hee, hff, hef, hQ, hS⟩ := sum_quadratic Q hB r hdim
    have hphase : character k (∑ i, Q (b (Sum.inr i)) * Q (b (Sum.inl i))) = 1 ∨
        character k (∑ i, Q (b (Sum.inr i)) * Q (b (Sum.inl i))) = -1 := by
      rw [character_apply]
      exact neg_one_pow_eq_or ℂ _
    have hm : character k (∑ i, Q (b (Sum.inr i)) * Q (b (Sum.inl i))) = -1 := by
      rcases hphase with hp | hm
      · have hsum : (∑ v : V, character k (Q v)) = (Nat.card k : ℂ) ^ r := by
          simpa only [one_mul, if_neg one_ne_zero, hp, mul_one] using hS (1 : k)
        exact (hs (isSplit_of_sum_quadratic r Q hB hdim hsum)).elim
      · exact hm
    simpa only [if_neg ht, hm, ClassicalCriteria.FiniteQuadraticOrders.sign, if_neg hs,
      Int.cast_neg, Int.cast_one] using hS t

end LocalDensityMass.FiniteTrace

namespace LocalDensityMass.BasedLattice

universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- The even residual Gauss sum equals q^r times its existing
split-defined density sign. Even dimension zero is included, without the characteristic-two isometry order criterion. -/
theorem density_residualEven_sum_eq_splitSign (i : ℕ)
    (heven : L.residualDimension D i % 2 = 0) (t : κ) (ht : t ≠ 0) :
    letI := L.residualModule D i
    letI := L.residual_finiteDimensional D i
    letI : Fintype (L.Residual D i) :=
      Module.fintypeOfFintype (Module.finBasis κ (L.Residual D i))
    (∑ v : L.Residual D i, FiniteTrace.character κ (t * L.residualQuadratic D i v)) =
      (Nat.card κ : ℂ) ^ (L.residualDimension D i / 2) *
        (L.densityResidualSplitSign D i : ℂ) := by
  letI := L.residualModule D i
  letI := L.residual_finiteDimensional D i
  letI : Fintype (L.Residual D i) :=
    Module.fintypeOfFintype (Module.finBasis κ (L.Residual D i))
  have hd : Module.finrank κ (L.Residual D i) = 2 * (L.residualDimension D i / 2) := by
    change L.residualDimension D i = 2 * (L.residualDimension D i / 2)
    omega
  have hp : Even (Module.finrank κ (L.Residual D i)) :=
    ⟨L.residualDimension D i / 2, by omega⟩
  have hk : LinearMap.ker (L.residualQuadratic D i).polarBilin = ⊥ :=
    Quadratic.polar_kernel_eq_bot_of_even (L.residualQuadratic D i)
      (L.residual_quadratic_radical_eq_bot D i) hp
  have hr : LinearMap.BilinForm.IsRefl (L.residualQuadratic D i).polarBilin :=
    fun x y h => (QuadraticMap.polar_comm (L.residualQuadratic D i) y x).trans h
  have hB : (L.residualQuadratic D i).polarBilin.Nondegenerate :=
    hr.nondegenerate_iff_separatingLeft.mpr
      (LinearMap.separatingLeft_iff_ker_eq_bot.mpr hk)
  exact FiniteTrace.sum_quadratic_eq_splitSign (L.residualQuadratic D i) hB _ hd t ht

end LocalDensityMass.BasedLattice
