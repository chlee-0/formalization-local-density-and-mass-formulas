import LocalDensityMass.Foundations.AffineGeometry.Morphisms.AffineNormalCokernel
import LocalDensityMass.Geometry.Smoothening.AdditiveGroupScheme
import LocalDensityMass.Geometry.Kernel.SchemeKernel.GroupSchemeKernelLift

/-! Invariant image of a normal Ga map. The normality proof selects
the group structure. No faithful flatness or kernel equality is assumed. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace LocalDensityMass.ClosedGa
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {κ : Type u} [Field κ]
local instance normalInvariantGa : GrpObj (AdditiveGroupScheme.object κ) :=
  AdditiveGroupScheme.groupObject κ
local instance normalInvariantGaAffine : IsAffine (AdditiveGroupScheme.object κ).left :=
  inferInstanceAs (IsAffine (Spec _))
variable {G : Over (NaiveOrthogonal.Base (A := κ))} [GrpObj G] [IsAffine G.left]
  (jGa : AdditiveGroupScheme.object κ ⟶ G) [IsMonHom jGa]

/-- The scheme is the literal Spec of the entire invariant subalgebra. -/
def quotientObject
    (_hN : ∀ X : Over (NaiveOrthogonal.Base (A := κ)),
      (GroupSchemeKernel.pointHom jGa X).range.Normal) :
    Over (NaiveOrthogonal.Base (A := κ)) := RightInvariantAffine.object jGa

variable (hN : ∀ X : Over (NaiveOrthogonal.Base (A := κ)),
  (GroupSchemeKernel.pointHom jGa X).range.Normal)
def quotientGroup : GrpObj (quotientObject jGa hN) := RightInvariantAffine.group jGa hN
local instance normalInvariantGroup : GrpObj (quotientObject jGa hN) := quotientGroup jGa hN
def projection : G ⟶ quotientObject jGa hN := RightInvariantAffine.projection jGa
theorem projection_isMonHom : IsMonHom (projection jGa hN) :=
  RightInvariantAffine.projection_isMonHom jGa hN
local instance normalInvariantProjectionHom : IsMonHom (projection jGa hN) :=
  projection_isMonHom jGa hN
theorem projection_kills : jGa ≫ projection jGa hN = 1 := AffineNormalCokernel.kills jGa hN

def kernelObject := GroupSchemeKernel.object (projection jGa hN)
def kernelGroup : GrpObj (kernelObject jGa hN) := GroupSchemeKernel.groupObject (projection jGa hN)
local instance normalInvariantKernelGroup : GrpObj (kernelObject jGa hN) := kernelGroup jGa hN
def toKernel : AdditiveGroupScheme.object κ ⟶ kernelObject jGa hN :=
  GroupSchemeKernel.lift (projection jGa hN) jGa (projection_kills jGa hN)
theorem toKernel_isMonHom : IsMonHom (toKernel jGa hN) := GroupSchemeKernel.lift_isMonHom _ _ _
theorem toKernel_triangle :
    toKernel jGa hN ≫ GroupSchemeKernel.inclusion (projection jGa hN) = jGa :=
  GroupSchemeKernel.lift_inclusion _ _ _
end LocalDensityMass.ClosedGa
