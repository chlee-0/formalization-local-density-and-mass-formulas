import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionIdentityCoordinateNaturality

/-! A named entire identity-coordinate function. The transparent
identity to the old representation is retained before concrete tensor tests. -/
noncomputable section
open IsLocalRing
universe u
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (j : ℕ)

/-- The entire identity map in same full coordinate ring. -/
def reflectionIdentityCoordinates (T : Type u) [CommRing T] [Algebra κ T] :
    L.residualQuadraticRing D j →ₐ[κ] T := by
  letI := L.residualModule D j
  exact (QuadraticOrthogonal.represented (L.residualQuadraticBasis D j)
    (L.residualQuadratic D j)).symm 1

/-- The named function is the entire old coordinate map, not selected entries. -/
theorem reflectionIdentityCoordinates_eq (T : Type u) [CommRing T] [Algebra κ T] :
    letI := L.residualModule D j
    L.reflectionIdentityCoordinates D j T =
      (QuadraticOrthogonal.represented (T := T) (L.residualQuadraticBasis D j)
        (L.residualQuadratic D j)).symm 1 := by
  rfl

/-- The whole named identity function retains the receiving square. -/
theorem reflectionIdentityCoordinates_map
    {T U : Type u} [CommRing T] [Algebra κ T] [CommRing U] [Algebra κ U]
    (η : T →ₐ[κ] U) :
    η.comp (L.reflectionIdentityCoordinates D j T) =
      L.reflectionIdentityCoordinates D j U := by
  letI := L.residualModule D j
  exact L.reflectionIdentityCoordinates_natural D j η

end LocalDensityMass.BasedLattice
