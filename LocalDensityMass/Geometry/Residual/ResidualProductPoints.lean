import LocalDensityMass.Geometry.Residual.ResidualProductBasic
import LocalDensityMass.Foundations.OrthogonalGroups.ReducedQuadraticGroup
import LocalDensityMass.Geometry.Smoothening.ProductGroupSchemesBasic

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace LocalDensityMass.BasedLattice
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- The same finite-support H represents its full family of test points. -/
def densityResidualProductPointsEquiv
    (X : Over (NaiveOrthogonal.Base (A := κ))) :
    (X ⟶ L.residualProductTarget D) ≃
      ((j : ↑(L.residualIndices D)) → X ⟶ L.residualProductFamily D j) := by
  letI : ∀ j : ↑(L.residualIndices D), GrpObj (L.residualProductFamily D j) :=
    fun j => L.residualReducedQuadraticGroup D j.val
  exact (ProductGroup.represented (L.residualProductFamily D)).homEquiv

/-- The full residual product point count, including empty support. -/
theorem card_residualProductPoints :
    Nat.card (AffineEtaleReduction.affine (A := κ) κ ⟶ L.residualProductTarget D) =
      ∏ j : ↑(L.residualIndices D),
        Nat.card (AffineEtaleReduction.affine (A := κ) κ ⟶ L.residualProductFamily D j) := by
  rw [Nat.card_congr (L.densityResidualProductPointsEquiv D _),Nat.card_pi]

end LocalDensityMass.BasedLattice
