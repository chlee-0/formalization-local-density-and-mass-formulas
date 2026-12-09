import LocalDensityMass.Foundations.AffineGeometry.Coordinates.ResidueAffineGroupCoordinates
import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentResidueGroup

/-! Complete residue point equivalence with its full scalar/group context. -/
noncomputable section
open CategoryTheory AlgebraicGeometry IsLocalRing
open scoped TensorProduct CategoryTheory.MonObj
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ T : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)
  [CommRing T] [Algebra κ T]

/-- Every receiving residue-algebra point has the carrier
point-group equivalence, retaining both scalar maps. -/
def residueCarrierPointsMulEquiv (m : ℕ) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
    letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI := L.componentResidueRingAlgebra D m
    letI := L.componentResidueGroupObject D m
    letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) := L.componentResidueGroupObject D m
    (AffineEtaleReduction.affine (A := κ) T ⟶ L.componentResidueObject D m) ≃*
      (AffineEtaleReduction.affine (A := A) T ⟶
        AffineEtaleReduction.affine (A := A) (L.geometricDilatationStage D m).carrier) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI := L.componentResidueRingAlgebra D m
  letI := L.componentResidueGroupObject D m
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) := L.componentResidueGroupObject D m
  exact ResidueAffineGroup.pointsMulEquiv (A := A) (k := κ) (L.geometricDilatationStage D m).carrier

end LocalDensityMass.BasedLattice
