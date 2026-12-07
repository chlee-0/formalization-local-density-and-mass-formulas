import LocalDensityMass.Geometry.Components.ComponentSchemes.UComponentProjectionCore
import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentInvariantAlgebra

/-! Galois invariant finite-etale kappa algebras for the U/full kernel. These are constructed descent candidates; scalar surjectivity,
projections and represented component group models remain separate. -/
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
local instance invariantFullGroup : GrpObj (L.residualKernelObject D m hm) :=
  L.residualKernelGroup D m hm
local instance invariantReducedGroup : GrpObj (L.residualReducedKernelObject D m hm) :=
  L.residualReducedKernelGroup D m hm
local instance invariantFullAffine : IsAffine (L.residualKernelObject D m hm).left :=
  (L.residualKernel_geometry D m hm).1
local instance invariantFullFinite : LocallyOfFiniteType (L.residualKernelObject D m hm).hom :=
  (L.residualKernel_geometry D m hm).2
local instance invariantReducedAffine : IsAffine (L.residualReducedKernelObject D m hm).left :=
  (L.residualReducedKernel_geometry D m hm).1
local instance invariantReducedFinite : LocallyOfFiniteType (L.residualReducedKernelObject D m hm).hom :=
  (L.residualReducedKernel_geometry D m hm).2.1
local instance invariantReducedInclusionHom : IsMonHom (L.residualReducedKernelInclusion D m hm) :=
  L.residualReducedKernelInclusion_isMonHom D m hm

/-- Left Galois representation on same full-kernel labels. -/
def kernelComponentGaloisRepresentation :
    (AlgebraicClosure κ ≃ₐ[κ] AlgebraicClosure κ) →*
      MulAut (ComponentGalois.Labels (K := AlgebraicClosure κ) (L.residualKernelObject D m hm)) :=
  ComponentGalois.representation _

/-- Left Galois representation on same U labels. -/
def reducedKernelComponentGaloisRepresentation :
    (AlgebraicClosure κ ≃ₐ[κ] AlgebraicClosure κ) →*
      MulAut (ComponentGalois.Labels (K := AlgebraicClosure κ) (L.residualReducedKernelObject D m hm)) :=
  ComponentGalois.representation _

/-- Residue field algebra of invariant functions on full-kernel labels. -/
abbrev kernelComponentInvariantAlgebra :=
  ComponentGalois.invariantAlgebra (K := AlgebraicClosure κ) (L.residualKernelObject D m hm)


theorem kernelComponentInvariant_finiteEtale :
    Module.Finite κ (L.kernelComponentInvariantAlgebra D m hm) ∧
      Algebra.Etale κ (L.kernelComponentInvariantAlgebra D m hm) :=
  ComponentGalois.invariantAlgebra_finiteEtale _

theorem reducedKernelComponentInvariant_finiteEtale :
    Module.Finite κ (L.reducedKernelComponentInvariantAlgebra D m hm) ∧
      Algebra.Etale κ (L.reducedKernelComponentInvariantAlgebra D m hm) :=
  ComponentGalois.invariantAlgebra_finiteEtale _

/-- Finite-etale residue field scheme candidate for full kernel. -/
abbrev kernelComponentInvariantScheme :=
  ComponentGalois.invariantScheme (K := AlgebraicClosure κ) (L.residualKernelObject D m hm)


theorem kernelComponentInvariantScheme_geometry :
    IsFinite (L.kernelComponentInvariantScheme D m hm).hom ∧
      Smooth (L.kernelComponentInvariantScheme D m hm).hom :=
  ⟨ComponentGalois.invariantScheme_finite _,ComponentGalois.invariantScheme_smooth _⟩


/-- Entire reduced/full comparison is Galois compatible. This is
derived from the inclusion, not supplied as descent data. -/
theorem kernelComponentInvariant_comparison_scalar
    (σ : AlgebraicClosure κ ≃ₐ[κ] AlgebraicClosure κ)
    (c : ComponentGalois.Labels (K := AlgebraicClosure κ) (L.residualReducedKernelObject D m hm)) :
    L.residualReducedKernelFieldComponentsMulEquiv D m hm (AlgebraicClosure κ)
        (ComponentGalois.componentMulEquiv (L.residualReducedKernelObject D m hm) σ c) =
      ComponentGalois.componentMulEquiv (L.residualKernelObject D m hm) σ
        (L.residualReducedKernelFieldComponentsMulEquiv D m hm (AlgebraicClosure κ) c) := by
  apply ComponentGalois.component_equiv_natural (L.residualReducedKernelInclusion D m hm)
    (L.residualReducedKernelFieldComponentsMulEquiv D m hm (AlgebraicClosure κ)).toEquiv
  intro x
  refine Quotient.inductionOn x ?_
  intro p
  rfl

/-- Kappa algebra equivalence, with every coefficient reindexed by
same component group equivalence. -/
def kernelComponentInvariantEquiv : L.kernelComponentInvariantAlgebra D m hm ≃ₐ[κ]
    L.reducedKernelComponentInvariantAlgebra D m hm :=
  SemilinearFunctions.invariantReindex _ _
    (L.residualReducedKernelFieldComponentsMulEquiv D m hm (AlgebraicClosure κ)).toEquiv
    (fun σ c => L.kernelComponentInvariant_comparison_scalar D m hm σ c)

theorem kernelComponentInvariantEquiv_apply (f : L.kernelComponentInvariantAlgebra D m hm)
    (c : ComponentGalois.Labels (K := AlgebraicClosure κ) (L.residualReducedKernelObject D m hm)) :
    (L.kernelComponentInvariantEquiv D m hm f).val c =
      f.val (L.residualReducedKernelFieldComponentsMulEquiv D m hm (AlgebraicClosure κ) c) := rfl

/-- Residue field scheme isomorphism of invariant candidates.
This does not assert component projection or group-quotient identification. -/
def kernelComponentInvariantSchemeIso : L.reducedKernelComponentInvariantScheme D m hm ≅
    L.kernelComponentInvariantScheme D m hm :=
  ComponentAffine.algebraIso (L.kernelComponentInvariantEquiv D m hm)

/-- Entire scalar-extension kernel of full-kernel invariant candidate is zero. -/
theorem kernelComponentInvariant_scalar_injective : Function.Injective
    (SemilinearFunctions.invariantScalarMap
      (fun σ : AlgebraicClosure κ ≃ₐ[κ] AlgebraicClosure κ =>
        (ComponentGalois.componentMulEquiv (L.residualKernelObject D m hm) σ).toEquiv)) :=
  SemilinearFunctions.invariantScalarMap_injective _

theorem reducedKernelComponentInvariant_scalar_injective : Function.Injective
    (SemilinearFunctions.invariantScalarMap
      (fun σ : AlgebraicClosure κ ≃ₐ[κ] AlgebraicClosure κ =>
        (ComponentGalois.componentMulEquiv (L.residualReducedKernelObject D m hm) σ).toEquiv)) :=
  SemilinearFunctions.invariantScalarMap_injective _

end LocalDensityMass.BasedLattice
