import LocalDensityMass.Foundations.OrthogonalGroups.IsometryAlgebraMapBasic
import LocalDensityMass.Foundations.AffineGeometry.Points.UniversalPointBasic

/-! Complete recovery of both universal matrix arrays. -/
noncomputable section
open TensorProduct Module IsLocalRing
open scoped TensorProduct
universe u
namespace LocalDensityMass.BasedLattice
variable {A F κ S T : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  [CommRing S] [Algebra A S] [Algebra.Smooth A S]
  [CommRing T] [Algebra κ T]
variable (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) (i : ℕ)
variable (ρ : letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
  S →ₐ[A] T) (p : NaiveOrthogonal.Point L.gram S)

/-- The universal point evaluates to the same old integral isometry,
retaining both complete matrix coordinate arrays. -/
theorem universalPoint_lift :
    NaiveOrthogonal.Point.map L.gram (L.isometryAlgebraMap D m S p)
      (L.universalPoint D m) = p := by
  rw [universalPoint, ← NaiveOrthogonal.represented_natural,
    L.isometryAlgebraMap_comparison, NaiveOrthogonal.represented_lift]

end LocalDensityMass.BasedLattice
