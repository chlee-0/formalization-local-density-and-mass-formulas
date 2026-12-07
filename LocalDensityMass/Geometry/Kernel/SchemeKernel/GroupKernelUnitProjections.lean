import LocalDensityMass.Geometry.Kernel.SchemeKernel.GroupSchemeKernelBasic
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.GroupGammaUnitFibre

/-! Represented whole-kernel unit:both projection laws.
Separated from unit identification for the measured8GiB compilation boundary. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
namespace LocalDensityMass.GroupSchemeKernel
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k]
  {G H : Over (NaiveOrthogonal.Base (A := k))} [GrpObj G] [GrpObj H]
  (f : G ⟶ H) [IsMonHom f]

/-- The EXISTING represented kernel group unit has its inclusion law. -/
theorem unit_inclusion :
    letI := groupObject f
    η[object f] ≫ inclusion f = η[G] := by
  letI := groupObject f
  exact IsMonHom.one_hom (inclusion f) (self := inclusion_isMonHom f)

/-- The second unit projection is retained as well. -/
theorem unit_baseProjection :
    letI := groupObject f
    η[object f] ≫ baseProjection f = 𝟙 _ := by
  letI := groupObject f
  exact Subsingleton.elim _ _

end LocalDensityMass.GroupSchemeKernel
