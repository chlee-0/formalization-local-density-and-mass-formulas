import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionIdentityCoordinates

/-! Convert a whole identity-coordinate equality before specializing
its left map to a large reduced-parameter receiving composite. -/
noncomputable section
open IsLocalRing
universe u
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (j : ℕ)

/-- An equality to the entire identity yields the same named identity. -/
theorem reflectionIdentityCoordinates_of_eq
    {T : Type u} [CommRing T] [Algebra κ T]
    (f : L.residualQuadraticRing D j →ₐ[κ] T)
    (h : letI := L.residualModule D j
      f = (QuadraticOrthogonal.represented (T := T) (L.residualQuadraticBasis D j)
        (L.residualQuadratic D j)).symm 1) :
    f = L.reflectionIdentityCoordinates D j T := by
  letI := L.residualModule D j
  exact h.trans (L.reflectionIdentityCoordinates_eq D j T).symm

end LocalDensityMass.BasedLattice
