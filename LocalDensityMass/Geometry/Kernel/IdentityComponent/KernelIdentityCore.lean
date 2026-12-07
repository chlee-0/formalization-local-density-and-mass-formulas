import LocalDensityMass.Geometry.Kernel.SchemeKernel.ResidualReducedKernelGroup
import LocalDensityMass.Geometry.Components.RationalDescent.ComponentGaloisIdentityGeometryCore

/-! U identity quotient,group,open inclusion and connected scalar fibre. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
local instance checkedIdentitySourceFullGroup : GrpObj (L.residualKernelObject D m hm) :=
  L.residualKernelGroup D m hm
local instance checkedIdentitySourceReducedGroup : GrpObj (L.residualReducedKernelObject D m hm) :=
  L.residualReducedKernelGroup D m hm
local instance checkedIdentitySourceFullAffine : IsAffine (L.residualKernelObject D m hm).left :=
  (L.residualKernel_geometry D m hm).1
local instance checkedIdentitySourceFullFinite : LocallyOfFiniteType (L.residualKernelObject D m hm).hom :=
  (L.residualKernel_geometry D m hm).2
local instance checkedIdentitySourceReducedAffine : IsAffine (L.residualReducedKernelObject D m hm).left :=
  (L.residualReducedKernel_geometry D m hm).1
local instance checkedIdentitySourceReducedFinite : LocallyOfFiniteType (L.residualReducedKernelObject D m hm).hom :=
  (L.residualReducedKernel_geometry D m hm).2.1

/-- Full coordinate ring of the U identity component. -/
abbrev reducedKernelIdentityRing := ComponentGalois.identityRing (K := AlgebraicClosure κ)
  (L.residualReducedKernelObject D m hm)

/-- κ identity-component scheme of same U. -/
def reducedKernelIdentityObject := ComponentGalois.identityObject (K := AlgebraicClosure κ)
  (L.residualReducedKernelObject D m hm)

def reducedKernelIdentityInclusion : L.reducedKernelIdentityObject D m hm ⟶
    L.residualReducedKernelObject D m hm := ComponentGalois.identityInclusion _

def reducedKernelIdentityGroup : GrpObj (L.reducedKernelIdentityObject D m hm) :=
  ComponentGalois.identityGroup _

/-- U⁰ inclusion is a group map, with both whole group diagrams. -/
theorem reducedKernelIdentityInclusion_isMonHom :
    letI := L.reducedKernelIdentityGroup D m hm
    IsMonHom (L.reducedKernelIdentityInclusion D m hm) :=
  ComponentGalois.identityInclusion_isMonHom _

/-- U⁰ is an open subgroup of same U. -/
theorem reducedKernelIdentityInclusion_open :
    IsOpenImmersion (L.reducedKernelIdentityInclusion D m hm).left :=
  ComponentGalois.identityInclusion_open _

/-- Left scalar extension of U⁰ is connected in its full Spec topology. -/
theorem reducedKernelIdentity_geometricallyConnected :
    ConnectedSpace (PrimeSpectrum (AlgebraicClosure κ ⊗[κ] L.reducedKernelIdentityRing D m hm)) :=
  ComponentGalois.identity_geometricallyConnected _

/-- The entire scalar equivalence uses same U identity fibre. -/
def reducedKernelIdentityTensorEquiv :
    AlgebraicClosure κ ⊗[κ] L.reducedKernelIdentityRing D m hm ≃ₐ[AlgebraicClosure κ]
      ComponentGalois.geometricIdentityRing (K := AlgebraicClosure κ)
        (L.residualReducedKernelObject D m hm) := ComponentGalois.identityTensorEquiv _

/-- Every scheme test sees the true U component-kernel group. -/
def reducedKernelIdentityPoints (X : Over (NaiveOrthogonal.Base (A := κ))) :=
  ComponentGalois.identityPointsMulEquiv (K := AlgebraicClosure κ)
    (L.residualReducedKernelObject D m hm) X

/-- κ U⁰ is connected, by its true scalar fibre. -/
theorem reducedKernelIdentity_connected : ConnectedSpace (L.reducedKernelIdentityObject D m hm).left :=
  ComponentGalois.identity_connected (K := AlgebraicClosure κ) _

theorem reducedKernelIdentityInclusion_closed :
    IsClosedImmersion (L.reducedKernelIdentityInclusion D m hm).left :=
  ComponentGalois.identityInclusion_closed _

end LocalDensityMass.BasedLattice
