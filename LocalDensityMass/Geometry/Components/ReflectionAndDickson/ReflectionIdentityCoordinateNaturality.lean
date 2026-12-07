import LocalDensityMass.Geometry.Residual.ResidualQuadraticTargetCoordinates

/-! Identity coordinates of same full quadratic target commute with
all receiving ring maps, including zero and nonreduced algebras. -/
noncomputable section
open IsLocalRing
open scoped TensorProduct
universe u
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (j : ℕ)

/-- The entire identity coordinate map is natural in the receiving ring. -/
theorem reflectionIdentityCoordinates_natural
    {T U : Type u} [CommRing T] [Algebra κ T] [CommRing U] [Algebra κ U]
    (η : T →ₐ[κ] U) :
    letI := L.residualModule D j
    η.comp ((QuadraticOrthogonal.represented (T := T) (L.residualQuadraticBasis D j)
      (L.residualQuadratic D j)).symm 1) =
        (QuadraticOrthogonal.represented (T := U) (L.residualQuadraticBasis D j)
          (L.residualQuadratic D j)).symm 1 := by
  letI := L.residualModule D j
  apply (QuadraticOrthogonal.represented (T := U) (L.residualQuadraticBasis D j)
    (L.residualQuadratic D j)).injective
  have hNat := QuadraticOrthogonal.represented_natural (T := T) (U := U)
    (L.residualQuadraticBasis D j) (L.residualQuadratic D j) η
    ((QuadraticOrthogonal.represented (T := T) (L.residualQuadraticBasis D j)
      (L.residualQuadratic D j)).symm 1)
  simpa only [Equiv.apply_symm_apply, map_one] using hNat

end LocalDensityMass.BasedLattice
