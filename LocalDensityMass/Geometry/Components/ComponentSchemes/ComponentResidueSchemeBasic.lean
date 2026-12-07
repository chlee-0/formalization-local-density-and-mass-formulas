import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentResidueRingBasic

/-! Residue scheme and scalar projection. -/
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

/-- Residue scheme, not an abstract residue model. -/
def componentResidueScheme (m : ℕ) : Scheme :=
  Spec (CommRingCat.of (L.componentResidueRing D m))

/-- κ structure map of the residue scheme. -/
def componentResidueProjection (m : ℕ) :
    L.componentResidueScheme D m ⟶ Spec (CommRingCat.of κ) := by
  letI := L.componentResidueRingAlgebra D m
  letI : SMul κ (L.componentResidueRing D m) := Algebra.toSMul
  letI : Module κ (L.componentResidueRing D m) := Algebra.toModule
  exact Spec.map (CommRingCat.ofHom (algebraMap κ (L.componentResidueRing D m)))

end LocalDensityMass.BasedLattice
