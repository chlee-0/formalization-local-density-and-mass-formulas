import LocalDensityMass.Geometry.Residual.EvenResidualCorrection
import LocalDensityMass.Foundations.OrthogonalGroups.QuadraticOrthogonalDimension

/-! Direct numerical dimension of the even residual factor H_i.
The module/form/rings/full and reduced schemes are retained. -/
noncomputable section
open Module CategoryTheory AlgebraicGeometry
namespace LocalDensityMass.BasedLattice
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- The same identity-counit local ring has the even numerical dimension. -/
theorem residualEvenQuadraticIdentity_localKrullDim (i : ℕ)
    (he : Even (L.residualDimension D i)) :
    letI := L.residualModule D i
    ringKrullDim (RationalIdentity.PointRing (QuadraticOrthogonal.identityCoordinateMap
      (B := κ) (L.residualQuadraticBasis D i) (L.residualQuadratic D i))) =
      ((L.residualDimension D i * (L.residualDimension D i - 1) / 2 : ℕ) : WithBot ENat) := by
  letI := L.residualModule D i
  exact QuadraticOrthogonal.identityPoint_krullDim_of_polar_det_isUnit
    (L.residualQuadraticBasis D i) (L.residualQuadratic D i) (L.residualEvenPolar_det_isUnit D i he)

/-- Same full residual coordinate algebra; parity supplies the polar unit. -/
theorem residualEvenQuadraticRing_krullDim (i : ℕ) (he : Even (L.residualDimension D i)) :
    ringKrullDim (L.residualQuadraticRing D i) =
      ((L.residualDimension D i * (L.residualDimension D i - 1) / 2 : ℕ) : WithBot ENat) := by
  letI := L.residualModule D i
  exact QuadraticOrthogonal.krullDim_of_polar_det_isUnit (L.residualQuadraticBasis D i)
    (L.residualQuadratic D i) (L.residualEvenPolar_det_isUnit D i he)

/-- Same full residual Spec dimension. -/
theorem residualEvenQuadraticScheme_dimension (i : ℕ) (he : Even (L.residualDimension D i)) :
    topologicalKrullDim (L.residualQuadraticScheme D i) =
      ((L.residualDimension D i * (L.residualDimension D i - 1) / 2 : ℕ) : WithBot ENat) :=
  (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _).trans
    (L.residualEvenQuadraticRing_krullDim D i he)

/-- Same reduced H_i coordinate ring, retaining the nilradical quotient. -/
theorem residualEvenReducedQuadraticRing_krullDim (i : ℕ) (he : Even (L.residualDimension D i)) :
    ringKrullDim (L.residualReducedQuadraticRing D i) =
      ((L.residualDimension D i * (L.residualDimension D i - 1) / 2 : ℕ) : WithBot ENat) :=
  (AffineReductionTopology.nilradicalQuotient_krullDim (L.residualQuadraticRing D i)).trans
    (L.residualEvenQuadraticRing_krullDim D i he)

/-- Same reduced even H_i has dimension r(r-1)/2, including r=0. -/
theorem residualEvenReducedQuadraticScheme_dimension (i : ℕ)
    (he : Even (L.residualDimension D i)) :
    topologicalKrullDim (L.residualReducedQuadraticScheme D i) =
      ((L.residualDimension D i * (L.residualDimension D i - 1) / 2 : ℕ) : WithBot ENat) :=
  (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _).trans
    (L.residualEvenReducedQuadraticRing_krullDim D i he)
end LocalDensityMass.BasedLattice
