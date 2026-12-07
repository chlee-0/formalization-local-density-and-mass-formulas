import LocalDensityMass.Geometry.Components.ComponentSchemes.UComponentProjectionCore
import LocalDensityMass.Geometry.Components.RationalDescent.ComponentGaloisGroup

/-! Residue field Hopf operations and component target GROUPS
for same U/full kernel. Group-map/universal quotient laws are separate. -/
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
local instance hopfFullGroup : GrpObj (L.residualKernelObject D m hm) :=
  L.residualKernelGroup D m hm
local instance hopfReducedGroup : GrpObj (L.residualReducedKernelObject D m hm) :=
  L.residualReducedKernelGroup D m hm
local instance hopfFullAffine : IsAffine (L.residualKernelObject D m hm).left :=
  (L.residualKernel_geometry D m hm).1
local instance hopfFullFinite : LocallyOfFiniteType (L.residualKernelObject D m hm).hom :=
  (L.residualKernel_geometry D m hm).2
local instance hopfReducedAffine : IsAffine (L.residualReducedKernelObject D m hm).left :=
  (L.residualReducedKernel_geometry D m hm).1
local instance hopfReducedFinite : LocallyOfFiniteType (L.residualReducedKernelObject D m hm).hom :=
  (L.residualReducedKernel_geometry D m hm).2.1

/-- Residue field counit on same invariant algebra. -/
def kernelComponentCounit : L.kernelComponentInvariantAlgebra D m hm →ₐ[κ] κ := ComponentGalois.counit _

/-- Residue field inverse, with all function values. -/
def kernelComponentAntipode : L.kernelComponentInvariantAlgebra D m hm ≃ₐ[κ] L.kernelComponentInvariantAlgebra D m hm := ComponentGalois.antipode _

/-- comultiplication. No multiplication or tensor preimage certificate. -/
def kernelComponentComultiplication : L.kernelComponentInvariantAlgebra D m hm →ₐ[κ] (L.kernelComponentInvariantAlgebra D m hm ⊗[κ] L.kernelComponentInvariantAlgebra D m hm) := ComponentGalois.delta _

theorem kernelComponentCounit_coefficient (f : L.kernelComponentInvariantAlgebra D m hm) :
    algebraMap κ (AlgebraicClosure κ) (L.kernelComponentCounit D m hm f) = f.val 1 :=
  ComponentGalois.counit_coefficient _ f

theorem kernelComponentAntipode_coefficient (f : L.kernelComponentInvariantAlgebra D m hm) (c : ComponentGalois.Labels (K := AlgebraicClosure κ) (L.residualKernelObject D m hm)) :
    (L.kernelComponentAntipode D m hm f).val c = f.val c⁻¹ :=
  ComponentGalois.antipode_coefficient _ f c

theorem kernelComponentComultiplication_coefficient (f : L.kernelComponentInvariantAlgebra D m hm) (c d : ComponentGalois.Labels (K := AlgebraicClosure κ) (L.residualKernelObject D m hm)) :
    ComponentGalois.pairCoordinates (K := AlgebraicClosure κ) (L.residualKernelObject D m hm)
      (L.kernelComponentComultiplication D m hm f) (c,d) = f.val (c*d) :=
  ComponentGalois.delta_coefficient _ f c d

/-- Target group on same residue field finite-etale scheme. -/
def kernelComponentTargetGroup : GrpObj (L.kernelComponentInvariantScheme D m hm) := ComponentGalois.targetGroup _

/-- Every receiving algebra has its group, including zero/nonreduced. -/
def kernelComponentAlgebraPointGroup (T : Type u) [CommRing T] [Algebra κ T] :
    Group (L.kernelComponentInvariantAlgebra D m hm →ₐ[κ] T) := ComponentGalois.algebraPointGroup _ T

/-- All scheme tests retain the entire Hopf-coordinate group. -/
def kernelComponentSchemePointsMulEquiv (X : Over (NaiveOrthogonal.Base (A := κ))) :
    letI := L.kernelComponentTargetGroup D m hm
    letI := L.kernelComponentAlgebraPointGroup D m hm (NaiveOrthogonal.globalRing X)
    (X ⟶ L.kernelComponentInvariantScheme D m hm) ≃* (L.kernelComponentInvariantAlgebra D m hm →ₐ[κ] NaiveOrthogonal.globalRing X) :=
  ComponentGalois.schemePointsMulEquiv _ X

/-- Residue field counit on same invariant algebra. -/
def reducedKernelComponentCounit : L.reducedKernelComponentInvariantAlgebra D m hm →ₐ[κ] κ := ComponentGalois.counit _

/-- Residue field inverse, with all function values. -/
def reducedKernelComponentAntipode : L.reducedKernelComponentInvariantAlgebra D m hm ≃ₐ[κ] L.reducedKernelComponentInvariantAlgebra D m hm := ComponentGalois.antipode _

/-- comultiplication. No multiplication or tensor preimage certificate. -/
def reducedKernelComponentComultiplication : L.reducedKernelComponentInvariantAlgebra D m hm →ₐ[κ] (L.reducedKernelComponentInvariantAlgebra D m hm ⊗[κ] L.reducedKernelComponentInvariantAlgebra D m hm) := ComponentGalois.delta _

theorem reducedKernelComponentCounit_coefficient (f : L.reducedKernelComponentInvariantAlgebra D m hm) :
    algebraMap κ (AlgebraicClosure κ) (L.reducedKernelComponentCounit D m hm f) = f.val 1 :=
  ComponentGalois.counit_coefficient _ f

theorem reducedKernelComponentAntipode_coefficient (f : L.reducedKernelComponentInvariantAlgebra D m hm) (c : ComponentGalois.Labels (K := AlgebraicClosure κ) (L.residualReducedKernelObject D m hm)) :
    (L.reducedKernelComponentAntipode D m hm f).val c = f.val c⁻¹ :=
  ComponentGalois.antipode_coefficient _ f c

theorem reducedKernelComponentComultiplication_coefficient (f : L.reducedKernelComponentInvariantAlgebra D m hm) (c d : ComponentGalois.Labels (K := AlgebraicClosure κ) (L.residualReducedKernelObject D m hm)) :
    ComponentGalois.pairCoordinates (K := AlgebraicClosure κ) (L.residualReducedKernelObject D m hm)
      (L.reducedKernelComponentComultiplication D m hm f) (c,d) = f.val (c*d) :=
  ComponentGalois.delta_coefficient _ f c d


/-- Every receiving algebra has its group, including zero/nonreduced. -/
def reducedKernelComponentAlgebraPointGroup (T : Type u) [CommRing T] [Algebra κ T] :
    Group (L.reducedKernelComponentInvariantAlgebra D m hm →ₐ[κ] T) := ComponentGalois.algebraPointGroup _ T

/-- All scheme tests retain the entire Hopf-coordinate group. -/
def reducedKernelComponentSchemePointsMulEquiv (X : Over (NaiveOrthogonal.Base (A := κ))) :
    letI := L.reducedKernelComponentTargetGroup D m hm
    letI := L.reducedKernelComponentAlgebraPointGroup D m hm (NaiveOrthogonal.globalRing X)
    (X ⟶ L.reducedKernelComponentInvariantScheme D m hm) ≃* (L.reducedKernelComponentInvariantAlgebra D m hm →ₐ[κ] NaiveOrthogonal.globalRing X) :=
  ComponentGalois.schemePointsMulEquiv _ X

end LocalDensityMass.BasedLattice
