import LocalDensityMass.Foundations.GroupSchemes.OddFixedGroup
import LocalDensityMass.Geometry.Smoothening.OddFixedDualNumberTangent

/-! Direct same odd fixed quotient identity cotangent dual, not the unrestricted full ring or a nilradical differential quotient. -/
noncomputable section
open Module
open scoped TensorProduct
namespace LocalDensityMass.BasedLattice
universe u
variable {A F κ K : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] [CommRing K] [Algebra κ K] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- Fixed quotient counit supplies the only coordinate-ring action. -/
def residualOddFixedIdentityAlgebra (i : ℕ) (ho : Odd (L.residualDimension D i)) : letI := L.residualModule D i
    Algebra (QuadraticOrthogonal.FixedRadicalRing (L.residualQuadraticBasis D i)
      (L.residualQuadratic D i) (L.residualOddRadicalVector D i ho)) K := by
  letI := L.residualModule D i
  exact QuadraticOrthogonal.fixedIdentityPointAlgebra (L.residualQuadraticBasis D i)
    (L.residualQuadratic D i) (L.residualOddRadicalVector D i ho) K

def residualOddFixedIdentityTower (i : ℕ) (ho : Odd (L.residualDimension D i)) :
    letI := L.residualModule D i
    letI := L.residualOddFixedIdentityAlgebra D (K := K) i ho
    IsScalarTower κ (QuadraticOrthogonal.FixedRadicalRing (L.residualQuadraticBasis D i)
      (L.residualQuadratic D i) (L.residualOddRadicalVector D i ho)) K := by
  letI := L.residualModule D i
  exact QuadraticOrthogonal.fixedIdentityPointTower (L.residualQuadraticBasis D i)
    (L.residualQuadratic D i) (L.residualOddRadicalVector D i ho) K

/-- Same fixed quotient and its relative identity Kähler fibre;
every quadratic derivative/diagonal condition AND exact N(r0)=0 on the receiving tensor module. -/
def residualOddFixedCotangentDualKernelEquiv (i : ℕ) (ho : Odd (L.residualDimension D i)) :
    letI := L.residualModule D i
    letI := L.residualOddFixedIdentityAlgebra D (K := K) i ho
    letI := L.residualOddFixedIdentityTower D (K := K) i ho
    ((K ⊗[QuadraticOrthogonal.FixedRadicalRing (L.residualQuadraticBasis D i)
      (L.residualQuadratic D i) (L.residualOddRadicalVector D i ho)] Ω[QuadraticOrthogonal.FixedRadicalRing (L.residualQuadraticBasis D i)
      (L.residualQuadratic D i) (L.residualOddRadicalVector D i ho)⁄κ]) →ₗ[K] K) ≃ₗ[K]
      QuadraticOrthogonal.fixedQuadraticDerivativeKernel (K := K) (L.residualQuadraticBasis D i)
        (L.residualQuadratic D i) (L.residualOddRadicalVector D i ho) := by
  letI := L.residualModule D i
  letI := L.residualOddFixedIdentityAlgebra D (K := K) i ho
  letI := L.residualOddFixedIdentityTower D (K := K) i ho
  exact QuadraticOrthogonal.fixedIdentityCotangentDualKernelEquiv (L.residualQuadraticBasis D i)
    (L.residualQuadratic D i) (L.residualOddRadicalVector D i ho)
end LocalDensityMass.BasedLattice
