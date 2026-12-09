import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentResidueRingBasic
import LocalDensityMass.Geometry.Smoothening.GroupSmoothness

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

variable (m : ℕ)
local instance residueSmoothAlgebra : Algebra κ (L.componentResidueRing D m) :=
  L.componentResidueRingAlgebra D m
variable [IsAdicComplete (IsLocalRing.maximalIdeal A) A]

/-- Residue source is smooth at every numerically terminal stage. -/
theorem componentResidueRing_smooth
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) :
    Algebra.Smooth κ (L.componentResidueRing D m) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.geometricDilatationStage_smooth_of_initial_le D m hm
  exact Algebra.Smooth.baseChange A (L.geometricDilatationStage D m).carrier κ

end LocalDensityMass.BasedLattice
