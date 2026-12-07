import LocalDensityMass.Foundations.OrthogonalGroups.OddFixedQuadraticDimension
import LocalDensityMass.Geometry.Smoothening.OddFixedCotangentRank
import LocalDensityMass.Geometry.Residual.EvenResidualDimension

/-! Same odd reduced H_i dimension, through fixed quotient and
dimension homeomorphism. Both parities retain the source rings. -/
noncomputable section
open Module AlgebraicGeometry
namespace LocalDensityMass.BasedLattice
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- Odd radical gives same fixed-quotient numerical dimension. -/
theorem residualOddFixedRing_krullDim (i : ℕ) (ho : Odd (L.residualDimension D i)) :
    letI := L.residualModule D i
    ringKrullDim (QuadraticOrthogonal.FixedRadicalRing (L.residualQuadraticBasis D i)
      (L.residualQuadratic D i) (L.residualOddRadicalVector D i ho)) =
      ((L.residualDimension D i*(L.residualDimension D i-1)/2 : ℕ) : WithBot ENat) := by
  letI := L.residualModule D i
  obtain ⟨hQr,hker⟩ := L.residualOddRadicalVector_properties D i ho
  exact QuadraticOrthogonal.fixedRing_krullDim (L.residualQuadraticBasis D i)
    (L.residualQuadratic D i) (L.residualOddRadicalVector D i ho) hQr hker

/-- Same odd reduced coordinate ring, not a supplied isogenous model. -/
theorem residualOddReducedQuadraticRing_krullDim (i : ℕ) (ho : Odd (L.residualDimension D i)) :
    ringKrullDim (L.residualReducedQuadraticRing D i) =
      ((L.residualDimension D i*(L.residualDimension D i-1)/2 : ℕ) : WithBot ENat) := by
  letI := L.residualModule D i
  exact (L.residualOddFixedRing_dimension D i ho).symm.trans
    (L.residualOddFixedRing_krullDim D i ho)

/-- Same odd H_i Spec dimension, including rank one. -/
theorem residualOddReducedQuadraticScheme_dimension (i : ℕ) (ho : Odd (L.residualDimension D i)) :
    topologicalKrullDim (L.residualReducedQuadraticScheme D i) =
      ((L.residualDimension D i*(L.residualDimension D i-1)/2 : ℕ) : WithBot ENat) :=
  (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _).trans
    (L.residualOddReducedQuadraticRing_krullDim D i ho)

/-- Both parity cases, including omitted/zero residual factors. -/
theorem residualReducedQuadraticRing_krullDim (i : ℕ) :
    ringKrullDim (L.residualReducedQuadraticRing D i) =
      ((L.residualDimension D i*(L.residualDimension D i-1)/2 : ℕ) : WithBot ENat) := by
  rcases Nat.even_or_odd (L.residualDimension D i) with he | ho
  · exact L.residualEvenReducedQuadraticRing_krullDim D i he
  · exact L.residualOddReducedQuadraticRing_krullDim D i ho

/-- Numerical dimension of every same reduced residual factor H_i. -/
theorem residualReducedQuadraticScheme_dimension (i : ℕ) :
    topologicalKrullDim (L.residualReducedQuadraticScheme D i) =
      ((L.residualDimension D i*(L.residualDimension D i-1)/2 : ℕ) : WithBot ENat) :=
  (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _).trans
    (L.residualReducedQuadraticRing_krullDim D i)
end LocalDensityMass.BasedLattice
