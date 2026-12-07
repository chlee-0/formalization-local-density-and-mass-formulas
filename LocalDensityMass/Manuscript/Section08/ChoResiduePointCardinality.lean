import LocalDensityMass.LocalDensity.Dyadic.ResiduePointEquivalence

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
/-- The density residue factor counts the SAME original source-component scheme. -/
theorem sourceDensity_ChoResiduePoints_card :
    letI : Algebra A κ := D.reduction.toAlgebra
    Nat.card (L.wholeRhoFibreRing D →ₐ[A] κ) =
      Nat.card (AffineEtaleReduction.affine (A := κ) κ ⟶ L.componentResidueObject D m) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  exact Nat.card_congr (L.densityResiduePointsEquiv D m hm)

end LocalDensityMass.BasedLattice
