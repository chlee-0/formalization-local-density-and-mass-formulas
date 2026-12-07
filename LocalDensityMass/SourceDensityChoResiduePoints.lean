import LocalDensityMass.LocalDensity.Dyadic.DensityComparison
import LocalDensityMass.Manuscript.Section08.ChoResiduePointCardinality

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace LocalDensityMass.BasedLattice
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
  (m : ℕ) (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
include hm in
/-- Actual original density written using the original residue scheme,without a caller model bridge. -/
theorem sourceDensity_hasLocalDensity_original_model :
    HasLocalDensity D L
      ((1/2 : ℝ) * (Nat.card κ : ℝ) ^
        (L.physicalLatticeExponent D-(orthogonalDimension n : ℤ)) *
        (Nat.card (AffineEtaleReduction.affine (A := κ) κ ⟶
          L.componentResidueObject D m) : ℝ)) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  simpa only [L.sourceDensity_ChoResiduePoints_card D m hm] using
    (L.density_hasLocalDensity D)
end LocalDensityMass.BasedLattice
