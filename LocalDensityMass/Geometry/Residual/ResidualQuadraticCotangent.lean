import LocalDensityMass.Geometry.Residual.ResidualQuadraticTargetCoordinates
import LocalDensityMass.Geometry.Smoothening.QuadraticDualNumberTangent

/-! Direct same full residual quadratic identity cotangent dual. -/
noncomputable section
open Module
open scoped TensorProduct
namespace LocalDensityMass.BasedLattice
universe u
variable {A F κ K : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] [CommRing K] [Algebra κ K] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- Full residual counit supplies the only coordinate-ring action. -/
def residualQuadraticIdentityAlgebra (i : ℕ) : Algebra (L.residualQuadraticRing D i) K := by
  letI := L.residualModule D i
  exact QuadraticOrthogonal.identityPointAlgebra (L.residualQuadraticBasis D i)
    (L.residualQuadratic D i) K

def residualQuadraticIdentityTower (i : ℕ) :
    letI := L.residualQuadraticIdentityAlgebra D (K := K) i
    IsScalarTower κ (L.residualQuadraticRing D i) K := by
  letI := L.residualModule D i
  exact QuadraticOrthogonal.identityPointTower (L.residualQuadraticBasis D i)
    (L.residualQuadratic D i) K

/-- Same full ring and relative identity Kähler fibre; full quadratic
kernel, including diagonal conditions, on the receiving tensor module. -/
def residualQuadraticCotangentDualKernelEquiv (i : ℕ) :
    letI := L.residualModule D i
    letI := L.residualQuadraticIdentityAlgebra D (K := K) i
    letI := L.residualQuadraticIdentityTower D (K := K) i
    ((K ⊗[L.residualQuadraticRing D i] Ω[L.residualQuadraticRing D i⁄κ]) →ₗ[K] K) ≃ₗ[K]
      LinearMap.ker (QuadraticOrthogonal.identityQuadraticDerivativeLinear
        ((L.residualQuadraticBasis D i).baseChange K)
        (ScalarExtension.quadratic (T := K) (L.residualQuadratic D i))) := by
  letI := L.residualModule D i
  letI := L.residualQuadraticIdentityAlgebra D (K := K) i
  letI := L.residualQuadraticIdentityTower D (K := K) i
  exact QuadraticOrthogonal.identityCotangentDualKernelEquiv (L.residualQuadraticBasis D i)
    (L.residualQuadratic D i)
end LocalDensityMass.BasedLattice
