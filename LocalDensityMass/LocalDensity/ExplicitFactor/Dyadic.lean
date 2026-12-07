import LocalDensityMass.LocalDensity.ExplicitFactor.Basic

noncomputable section

open LocalDensityMass

namespace LocalDensity

universe u

variable {A F : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Fintype (IsLocalRing.ResidueField A)]
  {n : ℕ} (L : BasedLattice A F n) (π : A) (hπ : Irreducible π)

/-- In residue characteristic two the explicit factor is the Euler formula
of Theorem 8.1. -/
theorem explicitFactor_eq_dyadicEuler (htwo : ¬ IsUnit (2 : A)) :
    explicitFactor L π hπ = finitePlaceDyadicEulerValue L π hπ htwo := by
  classical
  rw [explicitFactor, dif_neg htwo]

end LocalDensity
