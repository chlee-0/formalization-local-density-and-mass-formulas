import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentResidueSchemeBasic
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType

/-! Affineness and finite type of the same residual product and source.
These properties are derived from the retained schemes and carrier rings. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing Topology
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- Every residue scheme is affine and finite type over κ. -/
theorem componentResidue_geometry (m : ℕ) :
    IsAffine (L.componentResidueScheme D m) ∧
      LocallyOfFiniteType (L.componentResidueProjection D m) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.componentResidueRingAlgebra D m
  refine ⟨inferInstanceAs (IsAffine (Spec (CommRingCat.of (L.componentResidueRing D m)))),?_⟩
  apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
  letI : Algebra.FiniteType A (L.geometricDilatationStage D m).carrier := inferInstance
  exact RingHom.finiteType_algebraMap.mpr
    (Algebra.FiniteType.baseChange (R := A) (A := (L.geometricDilatationStage D m).carrier) κ)

end LocalDensityMass.BasedLattice
