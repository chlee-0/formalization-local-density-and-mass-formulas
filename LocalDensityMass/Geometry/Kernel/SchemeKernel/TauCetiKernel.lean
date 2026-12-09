import LocalDensityMass.Geometry.Kernel.SchemeKernel.GroupSchemeKernelBasic
import LocalDensityMass.Foundations.HopfAlgebras.TauCetiGammaPullbackInitial
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Scheme.Kernel

/-! Thin group-category transport of the same whole unit pullback.
The kernel object and both inclusion directions are retained. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
open scoped CategoryTheory.MonObj
namespace LocalDensityMass.TauCetiKernel
attribute [local instance] Over.cartesianMonoidalCategory
universe u
variable {k : Type u} [Field k]
variable {G H : Over (NaiveOrthogonal.Base (A := k))} [GrpObj G] [GrpObj H]
variable (f : G ⟶ H) [IsMonHom f]

/-- The represented whole kernel is its group-category unit pullback. -/
theorem isPullback :
    letI : GrpObj (GroupSchemeKernel.object f) := GroupSchemeKernel.groupObject f
    letI : IsMonHom (GroupSchemeKernel.inclusion f) := GroupSchemeKernel.inclusion_isMonHom f
    IsPullback (Grp.homMk (A := Grp.mk (GroupSchemeKernel.object f)) (B := Grp.mk G)
      (GroupSchemeKernel.inclusion f))
      (0 : Grp.mk (GroupSchemeKernel.object f) ⟶ Grp.trivial (Over (NaiveOrthogonal.Base (A := k))))
      (Grp.homMk (A := Grp.mk G) (B := Grp.mk H) f)
      (0 : Grp.trivial (Over (NaiveOrthogonal.Base (A := k))) ⟶ Grp.mk H) := by
  letI : GrpObj (GroupSchemeKernel.object f) := GroupSchemeKernel.groupObject f
  letI : IsMonHom (GroupSchemeKernel.inclusion f) := GroupSchemeKernel.inclusion_isMonHom f
  apply IsPullback.of_map_of_faithful (Grp.forget _)
  apply IsPullback.of_map_of_faithful (Over.forget _)
  change IsPullback (GroupSchemeKernel.inclusion f).left
    (GroupSchemeKernel.object f).hom f.left η[H].left
  have hb : (GroupSchemeKernel.baseProjection f).left = (GroupSchemeKernel.object f).hom := by
    exact (Category.comp_id ((GroupSchemeKernel.baseProjection f).left)).symm.trans
      (GroupSchemeKernel.baseProjection f).w
  rw [← hb]
  exact GroupSchemeKernel.scheme_isPullback f

end LocalDensityMass.TauCetiKernel
