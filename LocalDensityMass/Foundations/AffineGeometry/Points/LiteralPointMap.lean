import LocalDensityMass.Geometry.Residual.ResidualQuadraticTargetCoordinates
import LocalDensityMass.Geometry.Residual.UnramifiedResidualQuotient

/-! Typed access to the same whole quadratic symmetry point.
This does not construct a different symmetry or certify a field-family application. -/
noncomputable section
open IsLocalRing
open scoped TensorProduct
universe u
namespace LocalDensityMass.BasedLattice
variable {A F κ O : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2]
  [CommRing O] [Algebra A O] [IsLocalRing O] [Module.Finite A O] [Algebra.Etale A O]
  {n : ℕ} (L : BasedLattice A F n) (D : DyadicBase A κ)

variable {K : Type u} [CommRing K] [Algebra κ K]

/-- The entire scalar point map, with its two carriers fixed. -/
def literalPointMap (i : ℕ)
    (σ : letI : Algebra κ (ResidueField O) := (D.localEtaleResidueMap (O := O)).toAlgebra
      ResidueField O →ₐ[κ] K) :
    letI : Algebra κ (ResidueField O) := (D.localEtaleResidueMap (O := O)).toAlgebra
    letI := L.residualModule D i
    QuadraticOrthogonal.pointGroup (L.residualQuadraticBasis D i)
      (L.residualQuadratic D i) (ResidueField O) →
    QuadraticOrthogonal.pointGroup (L.residualQuadraticBasis D i)
      (L.residualQuadratic D i) K := by
  letI : Algebra κ (ResidueField O) := (D.localEtaleResidueMap (O := O)).toAlgebra
  letI := L.residualModule D i
  exact fun g => QuadraticOrthogonal.pointMap (A := κ) (M := L.Residual D i)
    (T := ResidueField O) (U := K)
    (L.residualQuadraticBasis D i) (L.residualQuadratic D i) σ g

/-- Equality of the entire typed map, before applying it to any point. -/
theorem literalPointMap_eq (i : ℕ)
    (σ : letI : Algebra κ (ResidueField O) := (D.localEtaleResidueMap (O := O)).toAlgebra
      ResidueField O →ₐ[κ] K) :
    letI : Algebra κ (ResidueField O) := (D.localEtaleResidueMap (O := O)).toAlgebra
    letI := L.residualModule D i
    L.literalPointMap (O := O) D i σ =
      QuadraticOrthogonal.pointMap (A := κ) (M := L.Residual D i)
        (T := ResidueField O) (U := K)
        (L.residualQuadraticBasis D i) (L.residualQuadratic D i) σ := by
  rfl

end LocalDensityMass.BasedLattice
