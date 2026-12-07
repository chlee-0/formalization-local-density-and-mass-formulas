import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentGroup
import LocalDensityMass.Foundations.OrthogonalGroups.IsometryAlgebraMapBasic

/-! Complete integral point hom and coordinates, including both
local geometric instances and the full context. -/
noncomputable section
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits IsLocalRing
open scoped CategoryTheory.MonObj CategoryTheory.Obj
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [IsAdicComplete (maximalIdeal A) A] [CharZero A]
    [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ)
local instance smoothIntegralGeometricGroup (m : ℕ) : GrpObj (L.geometricModelGroup D m) :=
  L.geometricGroupObject D m
local instance smoothIntegralComponentGroup (m : ℕ) : Group (L.geometricComponentGroup D m) :=
  L.componentGroupStructure D m
variable (S : Type u) [CommRing S] [Algebra A S] [Algebra.Smooth A S]

/-- Lift hom on every smooth integral test algebra. -/
def smoothIsometryPointHom (m : ℕ) :
    NaiveOrthogonal.Point L.gram S →*
      (AffineEtaleReduction.affine (A := A) S ⟶
        AffineEtaleReduction.affine (A := A) (L.geometricDilatationStage D m).carrier) := by
  letI : Smooth (AffineEtaleReduction.affine (A := A) S).hom := by
    apply (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
    exact RingHom.smooth_algebraMap.mpr inferInstance
  letI := NaiveOrthogonal.groupObject L.gram
  exact ((L.geometricDilatationSource_smoothPointsMulEquiv D m (AffineEtaleReduction.affine (A := A) S)).trans
    (NaiveOrthogonal.affinePointsMulEquiv L.gram S)).symm.toMonoidHom

/-- All source coefficients equal the same old eq2a map. -/
theorem smoothIsometryPointHom_coordinates (m : ℕ) (g : NaiveOrthogonal.Point L.gram S) :
    L.smoothIsometryPointHom D S m g =
      AffineEtaleReduction.affineMap (L.isometryAlgebraMap D m S g) := by
  apply (AffineEtaleReduction.coordinatesEquiv (A := A) (L.geometricDilatationStage D m).carrier).injective
  change AffineEtaleReduction.coordinates _ (L.smoothIsometryPointHom D S m g) =
    AffineEtaleReduction.coordinates _ (AffineEtaleReduction.affineMap (L.isometryAlgebraMap D m S g))
  rw [AffineEtaleReduction.coordinates_affineMap]
  rfl

end LocalDensityMass.BasedLattice
