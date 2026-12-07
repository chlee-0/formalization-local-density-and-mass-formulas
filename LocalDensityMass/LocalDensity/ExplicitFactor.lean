import LocalDensityMass.LocalDensity.ExplicitFactor.Odd
import LocalDensityMass.LocalDensity.ExplicitFactor.Dyadic

noncomputable section

open LocalDensityMass

namespace LocalDensity

universe u

variable {A F : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Fintype (IsLocalRing.ResidueField A)]
  {n : ℕ} (L : BasedLattice A F n) (π : A) (hπ : Irreducible π)

local notation "κ" => IsLocalRing.ResidueField A

/-- At a complete finite place the local density is given by the explicit
Euler factor in either residue characteristic. -/
theorem finitePlaceDensity_eq_explicitFactor
    [IsAdicComplete (IsLocalRing.maximalIdeal A) A] :
    finitePlaceDensity L π hπ = explicitFactor L π hπ := by
  classical
  by_cases htwo : IsUnit (2 : A)
  · exact (explicitFactor_eq_finitePlaceDensity_of_isUnit_two L π hπ htwo).symm
  · exact (finitePlaceDensity_eq_dyadicEuler L π hπ htwo).trans
      (explicitFactor_eq_dyadicEuler L π hπ htwo).symm

/-- The half-normalized Gram count (1.1) converges to the explicit factor
at every finite place of characteristic zero. Completeness is needed
only in residue characteristic two. -/
theorem hasLocalDensity_explicitFactor
    (hcomplete : ¬ IsUnit (2 : A) → IsAdicComplete (IsLocalRing.maximalIdeal A) A) :
    HasLocalDensity π L.gram κ (explicitFactor L π hπ) := by
  classical
  by_cases htwo : IsUnit (2 : A)
  · obtain ⟨J, hJ⟩ := Odd.exists_hasLocalDensity_eq_ganYu L π hπ htwo
    rw [explicitFactor_eq_ganYu L π hπ htwo J]
    exact hJ
  · letI := hcomplete htwo
    rw [← finitePlaceDensity_eq_explicitFactor L π hπ]
    exact hasLocalDensity_finitePlaceDensity L π hπ

end LocalDensity
