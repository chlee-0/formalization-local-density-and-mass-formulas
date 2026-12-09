import LocalDensityMass.Foundations.AffineGeometry.Points.AffineClosedPointLifts
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.ConstructibleSurjectivity
import LocalDensityMass.Geometry.Residual.GeometricResidualSurjectivity
import LocalDensityMass.Geometry.Residual.ResidualProductGeometry

/-! The same residual phi is surjective as a scheme morphism.
Constructibility and Jacobson detection convert the old geometric preimages;
no flatness or arbitrary-test point-surjectivity is assumed. -/
noncomputable section
open CategoryTheory AlgebraicGeometry IsLocalRing
universe u
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- Every closed point of the same product target is an phi image. -/
theorem residualProduct_closedPoint_preimage (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
    (x : (L.residualProductTarget D).left)
    (hx : IsClosed ({x} : Set (L.residualProductTarget D).left)) :
    x ∈ Set.range (L.residualProductMap D m hm).left := by
  letI := (L.residualProduct_geometry D).1
  letI := (L.residualProduct_geometry D).2
  obtain ⟨p,z,hpz⟩ := ComponentAffine.closedPoint_lift (L.residualProductTarget D) x hx
  obtain ⟨g,hg,_⟩ := L.geometricResidualProduct_preimage D (K := AlgebraicClosure κ) m hm p
  refine ⟨g.left z,?_⟩
  have h := congrArg (fun a => a.left z) hg
  exact h.trans hpz

/-- Surjectivity of the residual product map as a scheme morphism, with zero
and empty support retained. This does not assert faithful flatness. -/
theorem residualProduct_scheme_surjective (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) :
    Surjective (L.residualProductMap D m hm).left := by
  letI := (L.residualProduct_noetherian_jacobson D).2
  refine ⟨ConstructibleImage.surjective_of_closed (L.residualProductMap D m hm).left
    (L.residualProduct_constructibleImage D m hm) ?_⟩
  exact L.residualProduct_closedPoint_preimage D m hm
end LocalDensityMass.BasedLattice
