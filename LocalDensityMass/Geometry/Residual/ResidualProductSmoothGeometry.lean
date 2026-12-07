import LocalDensityMass.Geometry.Residual.ResidualTargetGeometry
import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentResidueSmoothBasic

/-! Smooth affine geometric source and target for the phi.
No smoothness of phi or reducedness of its whole kernel is assumed. -/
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
  (K : Type u) [Field K] [Algebra κ K]
local instance smoothAlgebra : Algebra κ (L.componentResidueRing D m) :=
  L.componentResidueRingAlgebra D m

include hm in
/-- Same source is smooth after the field pullback. -/
theorem componentResidueField_smooth :
    Smooth ((Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.componentResidueObject D m)).hom := by
  letI := L.componentResidueRing_smooth D m hm
  exact GroupFiberNeighborhood.openFiber_smooth (A := κ) K (L.componentResidueRing D m)

include hm in
/-- Both geometric fibres are smooth affine schemes. This is geometry
of the source and target, not smoothness of their morphism. -/
theorem residualProductField_smoothGeometry [IsAlgClosed K] :
    let B := Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)
    IsAffine (B.obj (L.componentResidueObject D m)).left ∧
      Smooth (B.obj (L.componentResidueObject D m)).hom ∧
      IsAffine (B.obj (L.residualProductTarget D)).left ∧
      Smooth (B.obj (L.residualProductTarget D)).hom := by
  letI : IsAffine (L.componentResidueObject D m).left :=
    (L.componentResidue_geometry D m).1
  letI : LocallyOfFiniteType (L.componentResidueObject D m).hom :=
    (L.componentResidue_geometry D m).2
  have hG := AffineGeometricFinite.field_geometry (L.componentResidueObject D m)
    (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)
  exact ⟨hG.1, L.componentResidueField_smooth D m hm K,
    (L.residualProductField_geometry D K).1, L.residualProductField_smooth D K⟩
end LocalDensityMass.BasedLattice
