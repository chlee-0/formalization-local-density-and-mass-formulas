import LocalDensityMass.Geometry.Kernel.SchemeKernel.GroupKernelUnitProjections
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.GroupGammaUnitFibre

/-! Represented-unit equality,as its measured
compilation stage before the underlying scheme point comparison. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
namespace LocalDensityMass.GroupSchemeKernel
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k]
  {G H : Over (NaiveOrthogonal.Base (A := k))} [GrpObj G] [GrpObj H]
  (f : G ⟶ H) [IsMonHom f]

/-- Both projection laws identify the same represented group unit
with the canonical unit used by the whole-fibre stalk comparison. -/
theorem unit_eq_kernelUnit :
    letI := groupObject f
    η[object f] = GroupGammaUnitFibre.kernelUnit f := by
  letI := groupObject f
  apply pullback.hom_ext
  · change η[object f] ≫ inclusion f =
      GroupGammaUnitFibre.kernelUnit f ≫ pullback.fst f η[H]
    exact (unit_inclusion f).trans (GroupGammaUnitFibre.kernelUnit_inclusion f).symm
  · change η[object f] ≫ baseProjection f =
      GroupGammaUnitFibre.kernelUnit f ≫ pullback.snd f η[H]
    exact (unit_baseProjection f).trans (GroupGammaUnitFibre.kernelUnit_base f).symm

end LocalDensityMass.GroupSchemeKernel
