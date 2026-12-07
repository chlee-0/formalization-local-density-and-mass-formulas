import LocalDensityMass.Geometry.Residual.ResidualProductGeometricDualTangent
import LocalDensityMass.Geometry.Residual.ResidualProductSmoothGeometry
import LocalDensityMass.Foundations.Smoothness.ClassicalSmoothness

/-! Same geometric phi is smooth relative to exact classical tangent-space criterion.
Its source/target geometry and every source-point tangent lift are proved
by the providers. Source-base descent remains separate. -/
noncomputable section
open CategoryTheory AlgebraicGeometry IsLocalRing
universe u
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)
  [IsAdicComplete (maximalIdeal A) A]
  (m : ℕ) (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
  (K : Type u) [Field K] [Algebra κ K] [IsAlgClosed K]

/-- Geometric smoothness, conditional on the visible generic classical
Milne A.71 input the tangent-space criterion. All manuscript-specific geometry and tangent premises are internal. -/
theorem residualProduct_geometric_smooth_of_smoothness
    (Smoothness : ClassicalCriteria.ClassicalSmoothness.TangentSmoothnessCriterion K) :
    Smooth ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).map
      (L.residualProductMap D m hm)).left := by
  let B := Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)
  let G := B.obj (L.componentResidueObject D m)
  let H := B.obj (L.residualProductTarget D)
  have hgeom : IsAffine G.left ∧ Smooth G.hom ∧ IsAffine H.left ∧ Smooth H.hom :=
    L.residualProductField_smoothGeometry D m hm K
  exact Smoothness G H hgeom.1 hgeom.2.2.1 hgeom.2.1 hgeom.2.2.2
    (B.map (L.residualProductMap D m hm))
    (L.residualProduct_geometricPointDual_preimage D m hm K)

end LocalDensityMass.BasedLattice
