import LocalDensityMass.Foundations.FlatDescent.ScalarFiberTestPoints
import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentPointGroup
import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentAffineGroupMorphismBasic

/-! Whole affine field-point detection retains the fixed field structure and
Spec maps. No component-class detection is substituted for point equality. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj
namespace LocalDensityMass.SemilinearPointFamily
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {E B : Type u} [Field E] [CommRing B] [Algebra E B]

/-- All coordinates faithfully detect entire field-valued points. -/
theorem points_ext
    (p q : ComponentPointGroup.Points (AffineEtaleReduction.affine (A := E) B))
    (h : ∀ b, ComponentAffine.fieldPointCoordinates p b = ComponentAffine.fieldPointCoordinates q b) : p = q := by
  apply Over.OverMorphism.ext
  rw [← ComponentAffine.fieldPointCoordinates_spec p, ← ComponentAffine.fieldPointCoordinates_spec q]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  exact h

end LocalDensityMass.SemilinearPointFamily
