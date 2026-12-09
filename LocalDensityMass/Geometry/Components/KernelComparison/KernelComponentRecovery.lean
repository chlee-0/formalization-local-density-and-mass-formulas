import LocalDensityMass.Geometry.Components.KernelComparison.KernelComponentInvariants
import LocalDensityMass.Geometry.Components.KernelComparison.KernelGeometricComponents

/-! Finite normal fields/actions and whole scalar recovery for same
kernel invariant algebras. Projections/group quotient remain separate. -/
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
local instance recoveryFullGroup : GrpObj (L.residualKernelObject D m hm) :=
  L.residualKernelGroup D m hm
local instance recoveryReducedGroup : GrpObj (L.residualReducedKernelObject D m hm) :=
  L.residualReducedKernelGroup D m hm
local instance recoveryFullAffine : IsAffine (L.residualKernelObject D m hm).left :=
  (L.residualKernel_geometry D m hm).1
local instance recoveryFullFinite : LocallyOfFiniteType (L.residualKernelObject D m hm).hom :=
  (L.residualKernel_geometry D m hm).2
local instance recoveryReducedAffine : IsAffine (L.residualReducedKernelObject D m hm).left :=
  (L.residualReducedKernel_geometry D m hm).1
local instance recoveryReducedFinite : LocallyOfFiniteType (L.residualReducedKernelObject D m hm).hom :=
  (L.residualReducedKernel_geometry D m hm).2.1
local instance recoveryReducedInclusionHom : IsMonHom (L.residualReducedKernelInclusion D m hm) :=
  L.residualReducedKernelInclusion_isMonHom D m hm

/-- Finite normal field controlling the full kernel action. -/
abbrev kernelComponentNormalField :=
  ComponentGalois.normalField (K := AlgebraicClosure κ) (L.residualKernelObject D m hm)

/-- Finite normal field controlling the U action. -/
abbrev reducedKernelComponentNormalField :=
  ComponentGalois.normalField (K := AlgebraicClosure κ) (L.residualReducedKernelObject D m hm)

theorem kernelComponentNormalField_data :
    FiniteDimensional κ (L.kernelComponentNormalField D m hm) ∧
      Normal κ (L.kernelComponentNormalField D m hm) ∧
      IsGalois κ (L.kernelComponentNormalField D m hm) ∧
      Finite (L.kernelComponentNormalField D m hm) := by
  letI : FiniteDimensional κ (L.kernelComponentNormalField D m hm) :=
    ComponentGalois.normalFieldFinite _
  exact ⟨inferInstance,ComponentGalois.normalFieldNormal _,ComponentGalois.normalFieldGalois _,
    Module.finite_of_finite κ⟩

theorem reducedKernelComponentNormalField_data :
    FiniteDimensional κ (L.reducedKernelComponentNormalField D m hm) ∧
      Normal κ (L.reducedKernelComponentNormalField D m hm) ∧
      IsGalois κ (L.reducedKernelComponentNormalField D m hm) ∧
      Finite (L.reducedKernelComponentNormalField D m hm) := by
  letI : FiniteDimensional κ (L.reducedKernelComponentNormalField D m hm) :=
    ComponentGalois.normalFieldFinite _
  exact ⟨inferInstance,ComponentGalois.normalFieldNormal _,ComponentGalois.normalFieldGalois _,
    Module.finite_of_finite κ⟩

/-- Genuine finite-domain actor, with no field or action certificate supplied. -/
def kernelComponentFiniteRepresentation :
    (L.kernelComponentNormalField D m hm ≃ₐ[κ] L.kernelComponentNormalField D m hm) →*
      MulAut (ComponentGalois.Labels (K := AlgebraicClosure κ) (L.residualKernelObject D m hm)) :=
  ComponentGalois.finiteRepresentation _

def reducedKernelComponentFiniteRepresentation :
    (L.reducedKernelComponentNormalField D m hm ≃ₐ[κ] L.reducedKernelComponentNormalField D m hm) →*
      MulAut (ComponentGalois.Labels (K := AlgebraicClosure κ) (L.residualReducedKernelObject D m hm)) :=
  ComponentGalois.finiteRepresentation _

/-- All left actors are retained under normal-field restriction. -/
theorem kernelComponentFiniteRepresentation_restrict
    (σ : AlgebraicClosure κ ≃ₐ[κ] AlgebraicClosure κ) :
    L.kernelComponentFiniteRepresentation D m hm
        (ComponentGalois.restriction (L.residualKernelObject D m hm) σ) =
      L.kernelComponentGaloisRepresentation D m hm σ :=
  ComponentGalois.finiteRepresentation_restrict _ σ

theorem reducedKernelComponentFiniteRepresentation_restrict
    (σ : AlgebraicClosure κ ≃ₐ[κ] AlgebraicClosure κ) :
    L.reducedKernelComponentFiniteRepresentation D m hm
        (ComponentGalois.restriction (L.residualReducedKernelObject D m hm) σ) =
      L.reducedKernelComponentGaloisRepresentation D m hm σ :=
  ComponentGalois.finiteRepresentation_restrict _ σ

/-- Same full-kernel invariant scalar map is genuinely surjective. -/
theorem kernelComponentInvariant_scalar_surjective : Function.Surjective
    (SemilinearFunctions.invariantScalarMap
      (fun σ : AlgebraicClosure κ ≃ₐ[κ] AlgebraicClosure κ =>
        (ComponentGalois.componentMulEquiv (L.residualKernelObject D m hm) σ).toEquiv)) :=
  ComponentGalois.scalarMap_surjective _

theorem reducedKernelComponentInvariant_scalar_surjective : Function.Surjective
    (SemilinearFunctions.invariantScalarMap
      (fun σ : AlgebraicClosure κ ≃ₐ[κ] AlgebraicClosure κ =>
        (ComponentGalois.componentMulEquiv (L.residualReducedKernelObject D m hm) σ).toEquiv)) :=
  ComponentGalois.scalarMap_surjective _

/-- Whole recovery of same full-kernel invariant algebra. -/
def kernelComponentScalarRecovery :
    AlgebraicClosure κ ⊗[κ] L.kernelComponentInvariantAlgebra D m hm ≃ₐ[AlgebraicClosure κ]
      (ComponentGalois.Labels (K := AlgebraicClosure κ) (L.residualKernelObject D m hm) → AlgebraicClosure κ) :=
  ComponentGalois.scalarRecoveryEquiv _

def reducedKernelComponentScalarRecovery :
    AlgebraicClosure κ ⊗[κ] L.reducedKernelComponentInvariantAlgebra D m hm ≃ₐ[AlgebraicClosure κ]
      (ComponentGalois.Labels (K := AlgebraicClosure κ) (L.residualReducedKernelObject D m hm) → AlgebraicClosure κ) :=
  ComponentGalois.scalarRecoveryEquiv _

theorem kernelComponentScalarRecovery_tmul (a : AlgebraicClosure κ)
    (f : L.kernelComponentInvariantAlgebra D m hm)
    (c : ComponentGalois.Labels (K := AlgebraicClosure κ) (L.residualKernelObject D m hm)) :
    L.kernelComponentScalarRecovery D m hm (a ⊗ₜ[κ] f) c = a * f.val c := rfl

theorem reducedKernelComponentScalarRecovery_tmul (a : AlgebraicClosure κ)
    (f : L.reducedKernelComponentInvariantAlgebra D m hm)
    (c : ComponentGalois.Labels (K := AlgebraicClosure κ) (L.residualReducedKernelObject D m hm)) :
    L.reducedKernelComponentScalarRecovery D m hm (a ⊗ₜ[κ] f) c = a * f.val c := rfl

/-- True geometric splitting of full-kernel kappa scheme candidate. -/
def kernelComponentRecoveryIso :
    L.kernelGeometricComponentScheme D m hm (AlgebraicClosure κ) ≅
      (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj
        (L.kernelComponentInvariantScheme D m hm) := ComponentGalois.geometricRecoveryIso _

/-- True geometric splitting of U kappa scheme candidate. -/
def reducedKernelComponentRecoveryIso :
    L.reducedKernelGeometricComponentScheme D m hm (AlgebraicClosure κ) ≅
      (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))).obj
        (L.reducedKernelComponentInvariantScheme D m hm) := ComponentGalois.geometricRecoveryIso _

end LocalDensityMass.BasedLattice

