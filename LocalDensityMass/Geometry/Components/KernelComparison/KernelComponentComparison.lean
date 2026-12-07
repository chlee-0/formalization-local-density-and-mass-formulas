import LocalDensityMass.Geometry.Components.RationalDescent.ComponentGaloisComparison
import LocalDensityMass.Geometry.Components.KernelComparison.KernelComponentMorphism

/-! Same residue field reduced/full component group comparison and whole source
triangle. Universal quotient identification remains a separate obligation. -/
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
local instance comparisonFullGroup : GrpObj (L.residualKernelObject D m hm) :=
  L.residualKernelGroup D m hm
local instance comparisonReducedGroup : GrpObj (L.residualReducedKernelObject D m hm) :=
  L.residualReducedKernelGroup D m hm
local instance comparisonFullAffine : IsAffine (L.residualKernelObject D m hm).left :=
  (L.residualKernel_geometry D m hm).1
local instance comparisonFullFinite : LocallyOfFiniteType (L.residualKernelObject D m hm).hom :=
  (L.residualKernel_geometry D m hm).2
local instance comparisonReducedAffine : IsAffine (L.residualReducedKernelObject D m hm).left :=
  (L.residualReducedKernel_geometry D m hm).1
local instance comparisonReducedFinite : LocallyOfFiniteType (L.residualReducedKernelObject D m hm).hom :=
  (L.residualReducedKernel_geometry D m hm).2.1

local instance comparisonFullTargetGroup : GrpObj (L.kernelComponentInvariantScheme D m hm) := L.kernelComponentTargetGroup D m hm
local instance comparisonReducedTargetGroup : GrpObj (L.reducedKernelComponentInvariantScheme D m hm) := L.reducedKernelComponentTargetGroup D m hm

/-- Entire residue field counit diagram for same retained invariant equivalence. -/
theorem kernelComponentInvariantEquiv_counit :
    (L.reducedKernelComponentCounit D m hm).comp
      (L.kernelComponentInvariantEquiv D m hm).toAlgHom = L.kernelComponentCounit D m hm :=
  ComponentGalois.comparison_counit (L.residualReducedKernelObject D m hm)
    (L.residualKernelObject D m hm) (L.kernelComponentInvariantEquiv D m hm).toAlgHom
    (L.residualReducedKernelFieldComponentsMulEquiv D m hm (AlgebraicClosure κ)).toMonoidHom
    (L.kernelComponentInvariantEquiv_apply D m hm)

/-- Entire comultiplication diagram for the same invariant equivalence. -/
theorem kernelComponentInvariantEquiv_comultiplication :
    (L.reducedKernelComponentComultiplication D m hm).comp
      (L.kernelComponentInvariantEquiv D m hm).toAlgHom =
    (Algebra.TensorProduct.map (L.kernelComponentInvariantEquiv D m hm).toAlgHom
      (L.kernelComponentInvariantEquiv D m hm).toAlgHom).comp
        (L.kernelComponentComultiplication D m hm) :=
  ComponentGalois.comparison_comultiplication (L.residualReducedKernelObject D m hm)
    (L.residualKernelObject D m hm) (L.kernelComponentInvariantEquiv D m hm).toAlgHom
    (L.residualReducedKernelFieldComponentsMulEquiv D m hm (AlgebraicClosure κ)).toMonoidHom
    (L.kernelComponentInvariantEquiv_apply D m hm)

/-- Same retained residue field scheme comparison is a group isomorphism. -/
theorem kernelComponentInvariantSchemeIso_isMonHom :
    IsMonHom (L.kernelComponentInvariantSchemeIso D m hm).hom :=
  ComponentGalois.comparison_isMonHom (L.residualReducedKernelObject D m hm)
    (L.residualKernelObject D m hm) (L.kernelComponentInvariantEquiv D m hm).toAlgHom
    (L.residualReducedKernelFieldComponentsMulEquiv D m hm (AlgebraicClosure κ)).toMonoidHom
    (L.kernelComponentInvariantEquiv_apply D m hm)

/-- Its inverse also preserves the residue field groups. -/
theorem kernelComponentInvariantSchemeIso_inverse_isMonHom :
    IsMonHom (L.kernelComponentInvariantSchemeIso D m hm).inv := by
  letI := L.kernelComponentInvariantSchemeIso_isMonHom D m hm
  infer_instance

/-- Entire residue field comparison unit diagram. -/
theorem kernelComponentInvariantSchemeIso_unit :
    η[L.reducedKernelComponentInvariantScheme D m hm] ≫
      (L.kernelComponentInvariantSchemeIso D m hm).hom =
        η[L.kernelComponentInvariantScheme D m hm] := by
  letI := L.kernelComponentInvariantSchemeIso_isMonHom D m hm
  exact IsMonHom.one_hom _

/-- Entire comparison product diagram on both true residue field factors. -/
theorem kernelComponentInvariantSchemeIso_multiplication :
    μ[L.reducedKernelComponentInvariantScheme D m hm] ≫
      (L.kernelComponentInvariantSchemeIso D m hm).hom =
        ((L.kernelComponentInvariantSchemeIso D m hm).hom ⊗ₘ
          (L.kernelComponentInvariantSchemeIso D m hm).hom) ≫
            μ[L.kernelComponentInvariantScheme D m hm] := by
  letI := L.kernelComponentInvariantSchemeIso_isMonHom D m hm
  exact IsMonHom.mul_hom _

/-- Entire comparison inverse diagram. -/
theorem kernelComponentInvariantSchemeIso_inverse :
    ι[L.reducedKernelComponentInvariantScheme D m hm] ≫
      (L.kernelComponentInvariantSchemeIso D m hm).hom =
        (L.kernelComponentInvariantSchemeIso D m hm).hom ≫
          ι[L.kernelComponentInvariantScheme D m hm] := by
  letI := L.kernelComponentInvariantSchemeIso_isMonHom D m hm
  exact GrpObj.inv_hom _

/-- Whole residue field triangle for same U/full kernel/projections. -/
theorem kernelComponentInvariantSchemeIso_source_triangle :
    L.residualReducedKernelInclusion D m hm ≫ L.kernelComponentProjection D m hm =
      L.reducedKernelComponentProjection D m hm ≫
        (L.kernelComponentInvariantSchemeIso D m hm).hom := by
  apply ComponentGalois.comparison_source_triangle (L.residualReducedKernelObject D m hm)
    (L.residualKernelObject D m hm) (L.kernelComponentInvariantEquiv D m hm).toAlgHom
    (L.residualReducedKernelFieldComponentsMulEquiv D m hm (AlgebraicClosure κ)).toMonoidHom
    (L.kernelComponentInvariantEquiv_apply D m hm)
    (L.residualReducedKernelInclusion D m hm)
  exact L.residualReducedKernelFieldComponentsMulEquiv_projection D m hm (AlgebraicClosure κ)

/-- Every residue field scheme test has the retained comparison group equivalence. -/
def kernelComponentInvariantComparisonPoints (X : Over (NaiveOrthogonal.Base (A := κ))) :
    (X ⟶ L.reducedKernelComponentInvariantScheme D m hm) ≃*
      (X ⟶ L.kernelComponentInvariantScheme D m hm) := by
  letI := L.kernelComponentInvariantSchemeIso_isMonHom D m hm
  exact ScalarFiber.postIsoPoints (L.kernelComponentInvariantSchemeIso D m hm) X

/-- Whole testwise triangle, without test affineness or reducedness. -/
theorem kernelComponentInvariantComparisonPoints_source_triangle
    (X : Over (NaiveOrthogonal.Base (A := κ)))
    (p : X ⟶ L.residualReducedKernelObject D m hm) :
    L.kernelComponentProjectionPoints D m hm X (p ≫ L.residualReducedKernelInclusion D m hm) =
      L.kernelComponentInvariantComparisonPoints D m hm X
        (L.reducedKernelComponentProjectionPoints D m hm X p) := by
  change (p ≫ L.residualReducedKernelInclusion D m hm) ≫ L.kernelComponentProjection D m hm =
    (p ≫ L.reducedKernelComponentProjection D m hm) ≫
      (L.kernelComponentInvariantSchemeIso D m hm).hom
  rw [Category.assoc,L.kernelComponentInvariantSchemeIso_source_triangle,Category.assoc]

/-- All-test naturality preserves the same comparison map. -/
theorem kernelComponentInvariantComparisonPoints_natural
    {X Y : Over (NaiveOrthogonal.Base (A := κ))} (f : X ⟶ Y)
    (p : Y ⟶ L.reducedKernelComponentInvariantScheme D m hm) :
    L.kernelComponentInvariantComparisonPoints D m hm X (f ≫ p) =
      f ≫ L.kernelComponentInvariantComparisonPoints D m hm Y p := by
  change (f ≫ p) ≫ (L.kernelComponentInvariantSchemeIso D m hm).hom =
    f ≫ p ≫ (L.kernelComponentInvariantSchemeIso D m hm).hom
  exact Category.assoc _ _ _

/-- Whole triangle also retains the inverse comparison. -/
theorem kernelComponentInvariantSchemeIso_source_triangle_inverse :
    (L.residualReducedKernelInclusion D m hm ≫ L.kernelComponentProjection D m hm) ≫
      (L.kernelComponentInvariantSchemeIso D m hm).inv =
        L.reducedKernelComponentProjection D m hm := by
  rw [L.kernelComponentInvariantSchemeIso_source_triangle,Category.assoc,
    Iso.hom_inv_id,Category.comp_id]

end LocalDensityMass.BasedLattice
