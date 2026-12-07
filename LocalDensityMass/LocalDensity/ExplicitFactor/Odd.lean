import LocalDensityMass.LocalDensity.ExplicitFactor.Basic

noncomputable section

open LocalDensityMass

namespace LocalDensity

universe u

variable {A F : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Fintype (IsLocalRing.ResidueField A)]
  {n : ℕ} (L : BasedLattice A F n) (π : A) (hπ : Irreducible π)

/-- In odd residue characteristic the explicit factor agrees with the
finite-place density of the integral Gram. -/
theorem explicitFactor_eq_finitePlaceDensity_of_isUnit_two (htwo : IsUnit (2 : A)) :
    explicitFactor L π hπ = finitePlaceDensity L π hπ := by
  classical
  calc
    explicitFactor L π hπ = Odd.eulerValue L π hπ htwo := by
      rw [explicitFactor, dif_pos htwo]
    _ = finitePlaceDensity L π hπ := by
      unfold Odd.eulerValue
      exact (finitePlaceDensity_eq_ganYu L π hπ htwo
        (Odd.exists_hasLocalDensity_eq_ganYu L π hπ htwo).choose).symm

/-- Gan–Yu, Theorem 7.3: every Jordan basis gives the same explicit factor. -/
theorem explicitFactor_eq_ganYu (htwo : IsUnit (2 : A)) (J : Odd.JordanBasis L π) :
    explicitFactor L π hπ = J.ganYuDensity :=
  (explicitFactor_eq_finitePlaceDensity_of_isUnit_two L π hπ htwo).trans
    (finitePlaceDensity_eq_ganYu L π hπ htwo J)

end LocalDensity
