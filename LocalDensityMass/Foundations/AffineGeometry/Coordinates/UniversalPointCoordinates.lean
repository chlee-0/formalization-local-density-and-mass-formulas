import LocalDensityMass.Foundations.OrthogonalGroups.IsometryAlgebraMapBasic
import LocalDensityMass.Foundations.AffineGeometry.Points.UniversalPointBasic

/-! Complete universal evaluation laws on the terminal carrier. -/
noncomputable section
open CategoryTheory AlgebraicGeometry IsLocalRing
open scoped CategoryTheory.MonObj TensorProduct
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ S T : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)
  [CommRing S] [Algebra A S] [Algebra.Smooth A S]

/-- Terminal smoothness makes the same universal lift the identity on
all source coefficients, rather than just on the naive matrix subalgebra. -/
theorem isometryAlgebraMap_universal (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) :
    letI := L.geometricDilatationStage_smooth_of_initial_le D m hm
    L.isometryAlgebraMap D m (L.geometricDilatationStage D m).carrier
      (L.universalPoint D m) =
        AlgHom.id A (L.geometricDilatationStage D m).carrier := by
  letI := L.geometricDilatationStage_smooth_of_initial_le D m hm
  apply (L.geometricDilatationSource_smoothAlgebraIsometryEquiv D m
    (L.geometricDilatationStage D m).carrier).injective
  rw [isometryAlgebraMap, Equiv.apply_symm_apply]
  rw [L.geometricDilatationSource_smoothAlgebraIsometryEquiv_apply]
  rfl

/-- Both universal integral tensor projections have their full source
maps. No rank comparison or saturation argument is involved. -/
theorem isometryAlgebraMap_universal_map (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
    (f : (L.geometricDilatationStage D m).carrier →ₐ[A] S) :
    L.isometryAlgebraMap D m S
      (NaiveOrthogonal.Point.mapHom L.gram f (L.universalPoint D m)) = f := by
  letI := L.geometricDilatationStage_smooth_of_initial_le D m hm
  rw [← L.isometryAlgebraMap_natural D m f, L.isometryAlgebraMap_universal D m hm,
    AlgHom.comp_id]

end LocalDensityMass.BasedLattice
