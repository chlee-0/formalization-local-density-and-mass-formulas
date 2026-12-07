import LocalDensityMass.Geometry.Residual.ResidualQuadraticPointsBasic
import LocalDensityMass.Foundations.OrthogonalGroups.QuadraticOrthogonalPointTransport

/-! Scalar words on the same residual point types. -/
noncomputable section
open IsLocalRing
namespace LocalDensityMass.BasedLattice
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (i : ℕ)
  (T U : Type u) [CommRing T] [Algebra κ T] [CommRing U] [Algebra κ U]

/-- Scalar map, inverse and product, with the same specified point types. -/
def residualQuadraticScalarLeftCenteredPoint (ρ : T →ₐ[κ] U)
    (p : letI := L.residualModule D i
      QuadraticOrthogonal.pointGroup (L.residualQuadraticBasis D i) (L.residualQuadratic D i) T)
    (q : letI := L.residualModule D i
      QuadraticOrthogonal.pointGroup (L.residualQuadraticBasis D i) (L.residualQuadratic D i) U) :
    letI := L.residualModule D i
    QuadraticOrthogonal.pointGroup (L.residualQuadraticBasis D i) (L.residualQuadratic D i) U := by
  letI := L.residualModule D i
  exact (QuadraticOrthogonal.pointMap (T := T) (U := U)
    (L.residualQuadraticBasis D i) (L.residualQuadratic D i) ρ p)⁻¹ * q

end LocalDensityMass.BasedLattice
