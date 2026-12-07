import LocalDensityMass.Geometry.Smoothening.OddFixedTangentRank
import LocalDensityMass.Geometry.Smoothening.OddFixedCotangent

/-! Same odd fixed quotient, counit and relative Omega; finite receiving
cotangent rank follows from radical vector, not a full odd tangent count. -/
noncomputable section
open Module
open scoped TensorProduct
namespace LocalDensityMass.BasedLattice
universe u
variable {A F κ K : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] [Field K] [Algebra κ K] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- Fixed quotient cotangent over every receiving field, with finite Omega. -/
theorem residualOddFixedCotangent_finrank (i : ℕ) (ho : Odd (L.residualDimension D i)) :
    letI := L.residualModule D i
    letI := L.residualOddFixedIdentityAlgebra D (K := K) i ho
    letI := L.residualOddFixedIdentityTower D (K := K) i ho
    Module.finrank K
      (K ⊗[QuadraticOrthogonal.FixedRadicalRing (L.residualQuadraticBasis D i)
        (L.residualQuadratic D i) (L.residualOddRadicalVector D i ho)]
        Ω[QuadraticOrthogonal.FixedRadicalRing (L.residualQuadraticBasis D i)
          (L.residualQuadratic D i) (L.residualOddRadicalVector D i ho)⁄κ]) =
      L.residualDimension D i * (L.residualDimension D i-1)/2 := by
  letI := L.residualModule D i
  letI := L.residualOddFixedIdentityAlgebra D (K := K) i ho
  letI := L.residualOddFixedIdentityTower D (K := K) i ho
  obtain ⟨hQr,hker⟩ := L.residualOddRadicalVector_properties D i ho
  exact QuadraticOrthogonal.fixedIdentityCotangent_finrank (L.residualQuadraticBasis D i)
    (L.residualQuadratic D i) (L.residualOddRadicalVector D i ho) hQr hker
end LocalDensityMass.BasedLattice
