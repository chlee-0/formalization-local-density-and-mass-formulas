import LocalDensityMass.Geometry.Kernel.SchemeKernel.GroupKernelUnitIdentification
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.GroupGammaUnitFibre

/-! The represented unit at the field point.
The whole Over-map equality is in UnitIdentification. This comparison
compares points in the same kernel, without converting distinct Hom-source
presentations. No global-dimension or group hypothesis is supplied. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
namespace LocalDensityMass.GroupSchemeKernel
universe u
attribute [local instance] AlgebraicGeometry.instCartesianMonoidalCategoryOverScheme
variable {k : Type u} [instField : Field k]
  {G H : Over (NaiveOrthogonal.Base (A := k))} [GrpObj G] [GrpObj H]
  (f : G ⟶ H) [IsMonHom f]

/-- The represented group unit and canonical whole-pullback unit give the same
kernel point. Both maps remain the maps, not replacements. -/
theorem unitPoint_point :
    let g : GrpObj (object (k := k) f) := groupObject f
    (@GroupGammaUnitFibre.unitPoint k instField (object (k := k) f) g).left
        (UnitFibreScheme.fieldPoint (k := k)) =
      (GroupGammaUnitFibre.kernelUnit (k := k) f).left
        (UnitFibreScheme.fieldPoint (k := k)) := by
  let g : GrpObj (object (k := k) f) := groupObject f
  have h := unit_eq_kernelUnit (k := k) f
  exact congrArg (fun v : 𝟙_ (Over (NaiveOrthogonal.Base (A := k))) ⟶ object (k := k) f =>
    v.left (UnitFibreScheme.fieldPoint (k := k))) h

end LocalDensityMass.GroupSchemeKernel
