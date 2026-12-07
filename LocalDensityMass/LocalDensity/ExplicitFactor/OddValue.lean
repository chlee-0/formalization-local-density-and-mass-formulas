import LocalDensityMass.LocalDensity.Odd.GanYuDensityFormula

noncomputable section

open LocalDensityMass

namespace LocalDensity.Odd

universe u

variable {A F : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Fintype (IsLocalRing.ResidueField A)]
  {n : ℕ} (L : BasedLattice A F n) (π : A) (hπ : Irreducible π)

/-- The Euler factor from Gan–Yu, Theorem 7.3, evaluated using a Jordan
basis of the lattice in odd residue characteristic. -/
def eulerValue (htwo : IsUnit (2 : A)) : ℝ := by
  exact (exists_hasLocalDensity_eq_ganYu L π hπ htwo).choose.ganYuDensity

end LocalDensity.Odd
