import LocalDensityMass.Foundations.GroupCentres.ReductiveCentre
import LocalDensityMass.Geometry.Residual.QuotientReductivity

/-! The multiplicative-type criterion for the center applied to the same quotient Q and its whole centre.
No reduction or particular multiplicative-type/basis certificate. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
local instance centreQuotientGroup : GrpObj (L.identityRightInvariantObject D m hm) := L.identityRightInvariantGroup D m hm
local instance centreQuotientAffine : IsAffine (L.identityRightInvariantObject D m hm).left := (L.identityRightInvariantObject_geometry D m hm).1
local instance centreWholeCentreGroup : GrpObj (AffineCenter.centerObject (L.identityRightInvariantObject D m hm)) := AffineCenter.centerGroup _
local instance centreWholeCentreAffine : IsAffine (AffineCenter.centerObject (L.identityRightInvariantObject D m hm)).left := inferInstanceAs (IsAffine (Spec _))

/-- Same whole centre of Q satisfies the exact geometric coordinate
criterion, CONDITIONAL on the generic selected the multiplicative-type criterion for the center only. No the tangent-space criterion. -/
theorem quotientWholeCentre_geometric_groupLikeBasis_of_centre
    (ReductiveGroups : ClassicalCriteria.ReductiveCentre.Criterion κ) :
    ClassicalCriteria.ReductiveCentre.GeometricGroupLikeBasis
      (AffineCenter.centerObject (L.identityRightInvariantObject D m hm)) :=
  ReductiveGroups _ (L.identityRightInvariant_reductive D m hm)

end LocalDensityMass.BasedLattice
