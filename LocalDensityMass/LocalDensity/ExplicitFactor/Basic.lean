import LocalDensityMass.LocalDensity.Dyadic.FinitePlaceFormula
import LocalDensityMass.LocalDensity.ExplicitFactor.OddValue

noncomputable section

open LocalDensityMass

namespace LocalDensity

universe u

variable {A F : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Fintype (IsLocalRing.ResidueField A)]
  {n : ℕ} (L : BasedLattice A F n) (π : A) (hπ : Irreducible π)

/-- The explicit local factor of an integral bilinear lattice: Gan–Yu,
Theorem 7.3, in odd residue characteristic, and Cho–Lee–Lee, *A uniform
closed formula for local densities of dyadic quadratic lattices*,
Theorem 8.1, in dyadic residue characteristic. The odd formula uses a
Jordan basis. -/
def explicitFactor : ℝ := by
  exact @dite ℝ (IsUnit (2 : A)) (Classical.propDecidable _)
    (Odd.eulerValue L π hπ) (finitePlaceDyadicEulerValue L π hπ)

end LocalDensity
