import LocalDensityMass.Foundations.OrthogonalGroups.OddRadicalStabilizerInclusion
import LocalDensityMass.Foundations.OrthogonalGroups.OddReducedRadical

/-! The odd residual space supplies its radical vector. Its fixed-vector quotient gets group/unit/finite-type interfaces internally. -/
noncomputable section
open Module CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace LocalDensityMass.BasedLattice
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)

attribute [local instance] Over.cartesianMonoidalCategory

/-- One vector from the odd residual radical, without normalization or extension. -/
def residualOddRadicalVector (i : ℕ) (ho : Odd (L.residualDimension D i)) : L.Residual D i := by
  letI := L.residualModule D i
  exact (L.exists_oddResidualPolarVector D i ho).choose

theorem residualOddRadicalVector_properties (i : ℕ) (ho : Odd (L.residualDimension D i)) :
    letI := L.residualModule D i
    L.residualQuadratic D i (L.residualOddRadicalVector D i ho) ≠ 0 ∧
      LinearMap.ker (L.residualQuadratic D i).polarBilin =
        Submodule.span κ {L.residualOddRadicalVector D i ho} := by
  letI := L.residualModule D i
  exact (L.exists_oddResidualPolarVector D i ho).choose_spec

/-- Fixed-vector coordinate scheme group, built from all algebra tests. -/
@[instance_reducible]
def residualOddFixedGroup (i : ℕ) (ho : Odd (L.residualDimension D i)) :
    letI := L.residualModule D i
    GrpObj (Over.mk (QuadraticOrthogonal.fixedProjection (L.residualQuadraticBasis D i)
      (L.residualQuadratic D i) (L.residualOddRadicalVector D i ho))) := by
  letI := L.residualModule D i
  exact QuadraticOrthogonal.fixedGroupObject (L.residualQuadraticBasis D i)
    (L.residualQuadratic D i) (L.residualOddRadicalVector D i ho)

/-- Finite type descends to the same fixed-vector quotient. -/
theorem residualOddFixedRing_finiteType (i : ℕ) (ho : Odd (L.residualDimension D i)) :
    letI := L.residualModule D i
    Algebra.FiniteType κ (QuadraticOrthogonal.FixedRadicalRing (L.residualQuadraticBasis D i)
      (L.residualQuadratic D i) (L.residualOddRadicalVector D i ho)) := by
  letI := L.residualModule D i
  exact QuadraticOrthogonal.fixedFiniteType (L.residualQuadraticBasis D i)
    (L.residualQuadratic D i) (L.residualOddRadicalVector D i ho)

/-- Closed scheme inclusion into the full residual quadratic Spec. -/
theorem residualOddFixedInclusion_closed (i : ℕ) (ho : Odd (L.residualDimension D i)) :
    letI := L.residualModule D i
    IsClosedImmersion (QuadraticOrthogonal.fixedInclusionOver (L.residualQuadraticBasis D i)
      (L.residualQuadratic D i) (L.residualOddRadicalVector D i ho)).left := by
  letI := L.residualModule D i
  exact QuadraticOrthogonal.fixedInclusion_closed (L.residualQuadraticBasis D i)
    (L.residualQuadratic D i) (L.residualOddRadicalVector D i ho)

/-- The same chosen vector retains the exact reduced-factor dimension comparison. -/
theorem residualOddFixedRing_dimension (i : ℕ) (ho : Odd (L.residualDimension D i)) :
    letI := L.residualModule D i
    ringKrullDim (QuadraticOrthogonal.FixedRadicalRing (L.residualQuadraticBasis D i)
      (L.residualQuadratic D i) (L.residualOddRadicalVector D i ho)) =
        ringKrullDim (L.residualReducedQuadraticRing D i) := by
  letI := L.residualModule D i
  obtain ⟨hQr,hker⟩ := L.residualOddRadicalVector_properties D i ho
  exact (QuadraticOrthogonal.fixedRadicalRing_krullDim_eq (L.residualQuadraticBasis D i)
    (L.residualQuadratic D i) (L.residualOddRadicalVector D i ho) hQr hker).trans
      (AffineReductionTopology.nilradicalQuotient_krullDim (L.residualQuadraticRing D i)).symm
/-- The named unit is the unit of the same-vector quotient group. -/
theorem residualOddFixedUnit_eq_one (i : ℕ) (ho : Odd (L.residualDimension D i))
    (X : Over (Spec (CommRingCat.of κ))) :
    letI := L.residualModule D i
    letI := L.residualOddFixedGroup D i ho
    QuadraticOrthogonal.fixedSchemeUnit (L.residualQuadraticBasis D i)
      (L.residualQuadratic D i) (L.residualOddRadicalVector D i ho) X =
      (1 : X ⟶ Over.mk (QuadraticOrthogonal.fixedProjection (L.residualQuadraticBasis D i)
        (L.residualQuadratic D i) (L.residualOddRadicalVector D i ho))) := rfl

/-- The fixed-quotient scheme unit retains its entire coordinate counit. -/
theorem residualOddFixedSchemeUnit_coordinates (i : ℕ) (ho : Odd (L.residualDimension D i))
    (X : Over (Spec (CommRingCat.of κ))) :
    letI := L.residualModule D i
    letI := L.residualOddFixedGroup D i ho
    NaiveOrthogonal.affineOverHomEquiv
      (QuadraticOrthogonal.FixedRadicalRing (L.residualQuadraticBasis D i)
        (L.residualQuadratic D i) (L.residualOddRadicalVector D i ho)) X
      (QuadraticOrthogonal.fixedSchemeUnit (L.residualQuadraticBasis D i)
        (L.residualQuadratic D i) (L.residualOddRadicalVector D i ho) X) =
      QuadraticOrthogonal.fixedIdentityCoordinateMap (L.residualQuadraticBasis D i)
        (L.residualQuadratic D i) (L.residualOddRadicalVector D i ho) := by
  letI := L.residualModule D i
  letI := L.residualOddFixedGroup D i ho
  exact QuadraticOrthogonal.fixedSchemeUnit_coordinates (L.residualQuadraticBasis D i)
    (L.residualQuadratic D i) (L.residualOddRadicalVector D i ho) X

end LocalDensityMass.BasedLattice
