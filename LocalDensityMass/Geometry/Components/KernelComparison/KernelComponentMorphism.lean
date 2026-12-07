import LocalDensityMass.Geometry.Components.ComponentSchemes.UComponentProjectionCore
import LocalDensityMass.Geometry.Components.RationalDescent.ComponentGaloisMorphism
import LocalDensityMass.Geometry.Components.KernelComparison.KernelComponentHopf

/-! Residue field group projections and geometric group recovery
for same U/full kernel. Universal quotient identification remains separate. -/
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
local instance morphismFullGroup : GrpObj (L.residualKernelObject D m hm) :=
  L.residualKernelGroup D m hm
local instance morphismReducedGroup : GrpObj (L.residualReducedKernelObject D m hm) :=
  L.residualReducedKernelGroup D m hm
local instance morphismFullAffine : IsAffine (L.residualKernelObject D m hm).left :=
  (L.residualKernel_geometry D m hm).1
local instance morphismFullFinite : LocallyOfFiniteType (L.residualKernelObject D m hm).hom :=
  (L.residualKernel_geometry D m hm).2
local instance morphismReducedAffine : IsAffine (L.residualReducedKernelObject D m hm).left :=
  (L.residualReducedKernel_geometry D m hm).1
local instance morphismReducedFinite : LocallyOfFiniteType (L.residualReducedKernelObject D m hm).hom :=
  (L.residualReducedKernel_geometry D m hm).2.1

/-- Same projection is a group morphism over kappa. -/
theorem kernelComponentProjection_isMonHom :
    letI := L.kernelComponentTargetGroup D m hm
    IsMonHom (L.kernelComponentProjection D m hm) :=
  ComponentGalois.componentProjection_isMonHom (K := AlgebraicClosure κ) (L.residualKernelObject D m hm)

/-- Whole source unit diagram. -/
theorem kernelComponentProjection_unit :
    letI := L.kernelComponentTargetGroup D m hm
    η[L.residualKernelObject D m hm] ≫ L.kernelComponentProjection D m hm =
      η[L.kernelComponentInvariantScheme D m hm] := by
  letI := L.kernelComponentTargetGroup D m hm
  letI := L.kernelComponentProjection_isMonHom D m hm
  exact IsMonHom.one_hom _

/-- Whole product diagram, retaining both full factors. -/
theorem kernelComponentProjection_multiplication :
    letI := L.kernelComponentTargetGroup D m hm
    μ[L.residualKernelObject D m hm] ≫ L.kernelComponentProjection D m hm =
      (L.kernelComponentProjection D m hm ⊗ₘ L.kernelComponentProjection D m hm) ≫
        μ[L.kernelComponentInvariantScheme D m hm] := by
  letI := L.kernelComponentTargetGroup D m hm
  letI := L.kernelComponentProjection_isMonHom D m hm
  exact IsMonHom.mul_hom _

/-- Whole source inverse diagram. -/
theorem kernelComponentProjection_inverse :
    letI := L.kernelComponentTargetGroup D m hm
    ι[L.residualKernelObject D m hm] ≫ L.kernelComponentProjection D m hm =
      L.kernelComponentProjection D m hm ≫ ι[L.kernelComponentInvariantScheme D m hm] := by
  letI := L.kernelComponentTargetGroup D m hm
  letI := L.kernelComponentProjection_isMonHom D m hm
  exact GrpObj.inv_hom _

/-- Postcomposition hom on every residue field scheme test. -/
def kernelComponentProjectionPoints (X : Over (NaiveOrthogonal.Base (A := κ))) :
    letI := L.kernelComponentTargetGroup D m hm
    (X ⟶ L.residualKernelObject D m hm) →* (X ⟶ L.kernelComponentInvariantScheme D m hm) := by
  letI := L.kernelComponentTargetGroup D m hm
  letI := L.kernelComponentProjection_isMonHom D m hm
  exact {
    toFun p := p ≫ L.kernelComponentProjection D m hm
    map_one' := MonObj.one_comp _
    map_mul' p q := MonObj.mul_comp p q _ }

/-- Whole point-map naturality for arbitrary scheme tests. -/
theorem kernelComponentProjectionPoints_natural {X Y : Over (NaiveOrthogonal.Base (A := κ))}
    (f : X ⟶ Y) (p : Y ⟶ L.residualKernelObject D m hm) :
    L.kernelComponentProjectionPoints D m hm X (f ≫ p) =
      f ≫ L.kernelComponentProjectionPoints D m hm Y p := by
  change (f ≫ p) ≫ L.kernelComponentProjection D m hm =
    f ≫ p ≫ L.kernelComponentProjection D m hm
  exact Category.assoc _ _ _


/-- Whole source unit diagram. -/
theorem reducedKernelComponentProjection_unit :
    letI := L.reducedKernelComponentTargetGroup D m hm
    η[L.residualReducedKernelObject D m hm] ≫ L.reducedKernelComponentProjection D m hm =
      η[L.reducedKernelComponentInvariantScheme D m hm] := by
  letI := L.reducedKernelComponentTargetGroup D m hm
  letI := L.reducedKernelComponentProjection_isMonHom D m hm
  exact IsMonHom.one_hom _

/-- Whole product diagram, retaining both full factors. -/
theorem reducedKernelComponentProjection_multiplication :
    letI := L.reducedKernelComponentTargetGroup D m hm
    μ[L.residualReducedKernelObject D m hm] ≫ L.reducedKernelComponentProjection D m hm =
      (L.reducedKernelComponentProjection D m hm ⊗ₘ L.reducedKernelComponentProjection D m hm) ≫
        μ[L.reducedKernelComponentInvariantScheme D m hm] := by
  letI := L.reducedKernelComponentTargetGroup D m hm
  letI := L.reducedKernelComponentProjection_isMonHom D m hm
  exact IsMonHom.mul_hom _

/-- Whole source inverse diagram. -/
theorem reducedKernelComponentProjection_inverse :
    letI := L.reducedKernelComponentTargetGroup D m hm
    ι[L.residualReducedKernelObject D m hm] ≫ L.reducedKernelComponentProjection D m hm =
      L.reducedKernelComponentProjection D m hm ≫ ι[L.reducedKernelComponentInvariantScheme D m hm] := by
  letI := L.reducedKernelComponentTargetGroup D m hm
  letI := L.reducedKernelComponentProjection_isMonHom D m hm
  exact GrpObj.inv_hom _

/-- Postcomposition hom on every residue field scheme test. -/
def reducedKernelComponentProjectionPoints (X : Over (NaiveOrthogonal.Base (A := κ))) :
    letI := L.reducedKernelComponentTargetGroup D m hm
    (X ⟶ L.residualReducedKernelObject D m hm) →* (X ⟶ L.reducedKernelComponentInvariantScheme D m hm) := by
  letI := L.reducedKernelComponentTargetGroup D m hm
  letI := L.reducedKernelComponentProjection_isMonHom D m hm
  exact {
    toFun p := p ≫ L.reducedKernelComponentProjection D m hm
    map_one' := MonObj.one_comp _
    map_mul' p q := MonObj.mul_comp p q _ }

/-- Whole point-map naturality for arbitrary scheme tests. -/
theorem reducedKernelComponentProjectionPoints_natural {X Y : Over (NaiveOrthogonal.Base (A := κ))}
    (f : X ⟶ Y) (p : Y ⟶ L.residualReducedKernelObject D m hm) :
    L.reducedKernelComponentProjectionPoints D m hm X (f ≫ p) =
      f ≫ L.reducedKernelComponentProjectionPoints D m hm Y p := by
  change (f ≫ p) ≫ L.reducedKernelComponentProjection D m hm =
    f ≫ p ≫ L.reducedKernelComponentProjection D m hm
  exact Category.assoc _ _ _

/-- The same prior recovery iso is literally the constructed generic recovery. -/
theorem kernelComponentRecoveryIso_eq :
    L.kernelComponentRecoveryIso D m hm =
      ComponentGalois.geometricRecoveryIso (K := AlgebraicClosure κ) (L.residualKernelObject D m hm) := rfl

/-- Proof of group compatibility for that same retained recovery iso.
The inferred full proposition retains the canonical target group. -/
def kernelComponentRecoveryIsoIsMonHom :=
  ComponentGalois.geometricRecoveryIso_isMonHom (K := AlgebraicClosure κ) (L.residualKernelObject D m hm)

/-- Its inverse also preserves the retained group operations. -/
def kernelComponentRecoveryIsoInverseIsMonHom :=
  ComponentGalois.geometricRecoveryIso_inverse_isMonHom (K := AlgebraicClosure κ) (L.residualKernelObject D m hm)

/-- Every geometric test retains the same group recovery equivalence. -/
def kernelComponentRecoveryPoints (X : Over (NaiveOrthogonal.Base (A := AlgebraicClosure κ))) :=
  ComponentGalois.geometricRecoveryPoints (K := AlgebraicClosure κ) (L.residualKernelObject D m hm) X

/-- The same prior recovery iso is literally the constructed generic recovery. -/
theorem reducedKernelComponentRecoveryIso_eq :
    L.reducedKernelComponentRecoveryIso D m hm =
      ComponentGalois.geometricRecoveryIso (K := AlgebraicClosure κ) (L.residualReducedKernelObject D m hm) := rfl

/-- Proof of group compatibility for that same retained recovery iso.
The inferred full proposition retains the canonical target group. -/
def reducedKernelComponentRecoveryIsoIsMonHom :=
  ComponentGalois.geometricRecoveryIso_isMonHom (K := AlgebraicClosure κ) (L.residualReducedKernelObject D m hm)

/-- Its inverse also preserves the retained group operations. -/
def reducedKernelComponentRecoveryIsoInverseIsMonHom :=
  ComponentGalois.geometricRecoveryIso_inverse_isMonHom (K := AlgebraicClosure κ) (L.residualReducedKernelObject D m hm)

/-- Every geometric test retains the same group recovery equivalence. -/
def reducedKernelComponentRecoveryPoints (X : Over (NaiveOrthogonal.Base (A := AlgebraicClosure κ))) :=
  ComponentGalois.geometricRecoveryPoints (K := AlgebraicClosure κ) (L.residualReducedKernelObject D m hm) X

end LocalDensityMass.BasedLattice
