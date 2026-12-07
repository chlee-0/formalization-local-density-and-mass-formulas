import LocalDensityMass.Geometry.Smoothening.OddFixedQuadraticSmooth
import LocalDensityMass.Foundations.GroupSchemes.OddFixedGroup

/-! Odd parity and radical zero give smoothness of the
same fixed-vector quotient, not the unrestricted full odd group. -/
noncomputable section
open Module
namespace LocalDensityMass.BasedLattice
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- Square-zero quadratic point lifts at same odd radical vector. -/
theorem residualOddFixedPoint_lift (i : ℕ) (ho : Odd (L.residualDimension D i))
    (B : Type u) [CommRing B] [Algebra κ B] (I : Ideal B) (hI : I^2=⊥) :
    letI := L.residualModule D i
    ∀ g : QuadraticOrthogonal.fixedPointGroup (L.residualQuadraticBasis D i)
      (L.residualQuadratic D i) (L.residualOddRadicalVector D i ho) (B ⧸ I),
    ∃ y : QuadraticOrthogonal.fixedPointGroup (L.residualQuadraticBasis D i)
      (L.residualQuadratic D i) (L.residualOddRadicalVector D i ho) B,
      QuadraticOrthogonal.fixedPointMap (L.residualQuadraticBasis D i)
        (L.residualQuadratic D i) (L.residualOddRadicalVector D i ho) (Ideal.Quotient.mkₐ κ I) y = g := by
  letI := L.residualModule D i
  intro g
  obtain ⟨hQr,hker⟩ := L.residualOddRadicalVector_properties D i ho
  exact QuadraticOrthogonal.exists_fixed_quadratic_lift_squareZero (L.residualQuadraticBasis D i)
    (L.residualQuadratic D i) (L.residualOddRadicalVector D i ho) hQr hker I hI g

/-- Smoothness of same fixed-radical coordinate quotient. -/
theorem residualOddFixedRing_smooth (i : ℕ) (ho : Odd (L.residualDimension D i)) :
    letI := L.residualModule D i
    Algebra.Smooth κ (QuadraticOrthogonal.FixedRadicalRing (L.residualQuadraticBasis D i)
      (L.residualQuadratic D i) (L.residualOddRadicalVector D i ho)) := by
  letI := L.residualModule D i
  obtain ⟨hQr,hker⟩ := L.residualOddRadicalVector_properties D i ho
  exact QuadraticOrthogonal.fixedRing_smooth (L.residualQuadraticBasis D i)
    (L.residualQuadratic D i) (L.residualOddRadicalVector D i ho) hQr hker

/-- Scheme Smooth is on the same quotient projection. -/
theorem residualOddFixedProjection_smooth (i : ℕ) (ho : Odd (L.residualDimension D i)) :
    letI := L.residualModule D i
    AlgebraicGeometry.Smooth (QuadraticOrthogonal.fixedProjection (L.residualQuadraticBasis D i)
      (L.residualQuadratic D i) (L.residualOddRadicalVector D i ho)) := by
  letI := L.residualModule D i
  apply (AlgebraicGeometry.HasRingHomProperty.Spec_iff (P := @AlgebraicGeometry.Smooth)).mpr
  exact RingHom.smooth_algebraMap.mpr (L.residualOddFixedRing_smooth D i ho)
end LocalDensityMass.BasedLattice
