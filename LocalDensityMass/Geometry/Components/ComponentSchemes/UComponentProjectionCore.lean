import LocalDensityMass.Geometry.Kernel.IdentityComponent.KernelIdentitySmooth
import LocalDensityMass.Geometry.Components.RationalDescent.ComponentGaloisDomainCore

/-! The component projection of U and its scheme-theoretic identity fibre
for the component torsor. -/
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
local instance componentCoreUGroup : GrpObj (L.residualReducedKernelObject D m hm) :=
  L.residualReducedKernelGroup D m hm
local instance componentCoreUAffine : IsAffine (L.residualReducedKernelObject D m hm).left :=
  (L.residualReducedKernel_geometry D m hm).1
local instance componentCoreUFinite : LocallyOfFiniteType (L.residualReducedKernelObject D m hm).hom :=
  (L.residualReducedKernel_geometry D m hm).2.1

/-- Residue field algebra of invariant functions on U labels. -/
abbrev reducedKernelComponentInvariantAlgebra :=
  ComponentGalois.invariantAlgebra (K := AlgebraicClosure κ) (L.residualReducedKernelObject D m hm)

/-- Finite-etale residue field scheme candidate for U. -/
abbrev reducedKernelComponentInvariantScheme :=
  ComponentGalois.invariantScheme (K := AlgebraicClosure κ) (L.residualReducedKernelObject D m hm)

theorem reducedKernelComponentInvariantScheme_geometry :
    IsFinite (L.reducedKernelComponentInvariantScheme D m hm).hom ∧
      Smooth (L.reducedKernelComponentInvariantScheme D m hm).hom :=
  ⟨ComponentGalois.invariantScheme_finite _,ComponentGalois.invariantScheme_smooth _⟩

/-- Residue field scheme projection from same U. -/
def reducedKernelComponentProjection : L.residualReducedKernelObject D m hm ⟶
    L.reducedKernelComponentInvariantScheme D m hm := ComponentGalois.componentProjection _

theorem reducedKernelComponentProjection_surjective :
    Surjective (L.reducedKernelComponentProjection D m hm).left :=
  ComponentGalois.componentProjection_surjective _

/-- Target group on same residue field finite-etale scheme. -/
def reducedKernelComponentTargetGroup : GrpObj (L.reducedKernelComponentInvariantScheme D m hm) := ComponentGalois.targetGroup _

local instance componentCoreTargetGroup : GrpObj (L.reducedKernelComponentInvariantScheme D m hm) :=
  L.reducedKernelComponentTargetGroup D m hm

/-- Same projection is a group morphism over kappa. -/
theorem reducedKernelComponentProjection_isMonHom :
    letI := L.reducedKernelComponentTargetGroup D m hm
    IsMonHom (L.reducedKernelComponentProjection D m hm) :=
  ComponentGalois.componentProjection_isMonHom (K := AlgebraicClosure κ) (L.residualReducedKernelObject D m hm)

local instance componentCoreProjectionHom : IsMonHom (L.reducedKernelComponentProjection D m hm) :=
  L.reducedKernelComponentProjection_isMonHom D m hm

/-- Every scheme test has a unique U⁰ lift iff its whole component value is identity. -/
theorem reducedKernelIdentity_allScheme_factor (X : Over (NaiveOrthogonal.Base (A := κ)))
    (p : X ⟶ L.residualReducedKernelObject D m hm)
    (hp : p ≫ L.reducedKernelComponentProjection D m hm = 1) :
    ∃! q : X ⟶ L.reducedKernelIdentityObject D m hm,
      q ≫ L.reducedKernelIdentityInclusion D m hm = p :=
  ComponentGalois.identity_allScheme_factor _ X p hp

/-- Identity inclusion, on all scheme tests. -/
theorem reducedKernelIdentityInclusion_identity :
    L.reducedKernelIdentityInclusion D m hm ≫ L.reducedKernelComponentProjection D m hm = 1 :=
  ComponentGalois.identityInclusion_identity _

end LocalDensityMass.BasedLattice
