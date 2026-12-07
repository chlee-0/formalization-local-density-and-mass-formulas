import LocalDensityMass.Geometry.Residual.ResidualQuadraticCotangent
import LocalDensityMass.Geometry.Smoothening.QuadraticTangentRank
import LocalDensityMass.Foundations.OrthogonalGroups.EvenPolarNondegeneracyBasic

/-! Even residual full quadratic identity cotangent rank.
The polar nondegeneracy and all finiteness inputs are derived internally. -/
noncomputable section
open Module
open scoped TensorProduct
namespace LocalDensityMass.BasedLattice
universe u
variable {A F κ K : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] [Field K] [Algebra κ K] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- Even parity supplies polar nondegeneracy over every field extension. -/
theorem residualEvenQuadraticCotangent_finrank (i : ℕ) (he : Even (L.residualDimension D i)) :
    letI := L.residualQuadraticIdentityAlgebra D (K := K) i
    letI := L.residualQuadraticIdentityTower D (K := K) i
    Module.finrank K (K ⊗[L.residualQuadraticRing D i] Ω[L.residualQuadraticRing D i⁄κ]) =
      L.residualDimension D i * (L.residualDimension D i - 1) / 2 := by
  letI := L.residualModule D i
  exact QuadraticOrthogonal.identityCotangent_finrank (K := K) (L.residualQuadraticBasis D i)
    (L.residualQuadratic D i) (L.residualEvenPolar_nondegenerate D (K := K) i he)
end LocalDensityMass.BasedLattice
