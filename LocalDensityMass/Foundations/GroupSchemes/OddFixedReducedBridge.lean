import LocalDensityMass.Geometry.Smoothening.OddFixedSmooth
import LocalDensityMass.Geometry.Smoothening.SmoothFieldReduced
import LocalDensityMass.Foundations.AffineGeometry.Coordinates.ReducedCoordinatesBasic

/-! Whole-ideal comparison, without replacement by field points. -/
noncomputable section
open Module
namespace LocalDensityMass.BasedLattice
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- The same odd fixed-vector ideal equals the whole nilradical. -/
theorem residualOddFixedIdeal_eq_nilradical (i : ℕ) (ho : Odd (L.residualDimension D i)) :
    letI := L.residualModule D i
    QuadraticOrthogonal.fixedRadicalIdeal (L.residualQuadraticBasis D i)
      (L.residualQuadratic D i) (L.residualOddRadicalVector D i ho) =
        nilradical (L.residualQuadraticRing D i) := by
  letI := L.residualModule D i
  let b := L.residualQuadraticBasis D i
  let Q := L.residualQuadratic D i
  let r₀ := L.residualOddRadicalVector D i ho
  obtain ⟨hQr,hker⟩ := L.residualOddRadicalVector_properties D i ho
  apply le_antisymm
  · exact QuadraticOrthogonal.fixedRadicalIdeal_le_nilradical b Q r₀ hQr hker
  · letI : Algebra.Smooth κ (QuadraticOrthogonal.FixedRadicalRing b Q r₀) :=
      L.residualOddFixedRing_smooth D i ho
    letI : IsReduced (QuadraticOrthogonal.FixedRadicalRing b Q r₀) :=
      SmoothFieldReduced.reduced (K := κ)
    have h := ReducedCoordinates.nilradical_le_ker (QuadraticOrthogonal.fixedQuotient b Q r₀)
    intro x hx
    exact Ideal.Quotient.eq_zero_iff_mem.mp (h hx)

/-- Canonical quotient equivalence, with unnormalized radical vector. -/
def residualOddFixedReducedAlgEquiv (i : ℕ) (ho : Odd (L.residualDimension D i)) :
    letI := L.residualModule D i
    QuadraticOrthogonal.FixedRadicalRing (L.residualQuadraticBasis D i)
      (L.residualQuadratic D i) (L.residualOddRadicalVector D i ho) ≃ₐ[κ]
        L.residualReducedQuadraticRing D i := by
  letI := L.residualModule D i
  exact Ideal.quotientEquivAlgOfEq (A := QuadraticOrthogonal.Ring
      (L.residualQuadraticBasis D i) (L.residualQuadratic D i)) κ
    (I := QuadraticOrthogonal.fixedRadicalIdeal (L.residualQuadraticBasis D i)
      (L.residualQuadratic D i) (L.residualOddRadicalVector D i ho))
    (J := nilradical (QuadraticOrthogonal.Ring (L.residualQuadraticBasis D i)
      (L.residualQuadratic D i)))
    (L.residualOddFixedIdeal_eq_nilradical D i ho)

/-- The forward whole quotient triangle is literal, before scheme/Lie transfers. -/
theorem residualOddFixedReducedAlgEquiv_quotient (i : ℕ)
    (ho : Odd (L.residualDimension D i)) (x : L.residualQuadraticRing D i) :
    letI := L.residualModule D i
    L.residualOddFixedReducedAlgEquiv D i ho
      (QuadraticOrthogonal.fixedQuotient (L.residualQuadraticBasis D i)
        (L.residualQuadratic D i) (L.residualOddRadicalVector D i ho) x) =
          L.residualReducedQuadraticQuotient D i x := by
  letI := L.residualModule D i
  exact Ideal.quotientEquivAlgOfEq_mk (A := QuadraticOrthogonal.Ring
      (L.residualQuadraticBasis D i) (L.residualQuadratic D i)) κ
    (I := QuadraticOrthogonal.fixedRadicalIdeal (L.residualQuadraticBasis D i)
      (L.residualQuadratic D i) (L.residualOddRadicalVector D i ho))
    (J := nilradical (QuadraticOrthogonal.Ring (L.residualQuadraticBasis D i)
      (L.residualQuadratic D i)))
    (L.residualOddFixedIdeal_eq_nilradical D i ho) x

/-- The inverse whole quotient triangle keeps the same quotient maps. -/
theorem residualOddFixedReducedAlgEquiv_symm_quotient (i : ℕ)
    (ho : Odd (L.residualDimension D i)) (x : L.residualQuadraticRing D i) :
    letI := L.residualModule D i
    (L.residualOddFixedReducedAlgEquiv D i ho).symm
      (L.residualReducedQuadraticQuotient D i x) =
        QuadraticOrthogonal.fixedQuotient (L.residualQuadraticBasis D i)
          (L.residualQuadratic D i) (L.residualOddRadicalVector D i ho) x := by
  letI := L.residualModule D i
  apply (L.residualOddFixedReducedAlgEquiv D i ho).injective
  rw [AlgEquiv.apply_symm_apply, L.residualOddFixedReducedAlgEquiv_quotient]
end LocalDensityMass.BasedLattice
