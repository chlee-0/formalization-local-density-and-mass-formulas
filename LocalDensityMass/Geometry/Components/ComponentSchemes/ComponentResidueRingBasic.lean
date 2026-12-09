import LocalDensityMass.Geometry.Smoothening.AffineDilatationChain
import LocalDensityMass.Geometry.Smoothening.GroupSmoothFromNeighborhood

/-! Complete residue tensor carrier and its scalar action. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace LocalDensityMass.BasedLattice
open IsLocalRing
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- Stage residue ring, with same A-reduction. -/
abbrev componentResidueRing (m : ℕ) : Type u :=
  letI : Algebra A κ := D.reduction.toAlgebra
  κ ⊗[A] (L.geometricDilatationStage D m).carrier

/-- The κ coefficients on residue tensor ring. -/
def componentResidueRingAlgebra (m : ℕ) :
    Algebra κ (L.componentResidueRing D m) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  exact Algebra.TensorProduct.leftAlgebra

end LocalDensityMass.BasedLattice
