import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentSectionSmoothness
import LocalDensityMass.Geometry.Components.KernelComparison.ComponentExactnessSmoothnessAndCentre
import LocalDensityMass.Foundations.FiniteGroups.FiniteConstantCommutative
import LocalDensityMass.Geometry.Smoothening.SplitCommutativeGroupScheme

/-! Equation (5e) for the same component group schemes. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory IsLocalRing
open scoped CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
  (Smoothness : ClassicalCriteria.ClassicalSmoothness.TangentSmoothnessCriterion (AlgebraicClosure κ))
  (ReductiveGroups : ClassicalCriteria.ReductiveCentre.Criterion κ)
local instance nativeProductGGroup : GrpObj (L.componentTargetObject D m) := L.componentTargetGroup D m
local instance nativeProductHGroup : GrpObj (L.residualComponentObject D) := L.residualComponentGroup D
local instance nativeProductUGroup : GrpObj (L.reducedKernelComponentInvariantScheme D m hm) := L.reducedKernelComponentTargetGroup D m hm
local instance nativeProductLabels : Group (L.geometricComponentGroup D m) := L.componentGroupStructure D m
local instance nativeProductFinite : Finite (L.geometricComponentGroup D m) := L.componentGroup_finite D m
local instance nativeProductFintype : Fintype (L.geometricComponentGroup D m) := Fintype.ofFinite _
local instance nativeProductDecidable : DecidableEq (L.geometricComponentGroup D m) := Classical.decEq _
local instance nativeProductConstantGroup : GrpObj (AffineEtaleReduction.affine (A := κ) (L.geometricComponentGroup D m → κ)) := L.constantComponentGroup D m
local instance nativeProductBitsDecidable : DecidableEq (ULift.{u} ((i : ↑(L.evenResidualIndices D)) → Multiplicative (ZMod 2))) := Classical.decEq _
local instance nativeProductBitsGroup : GrpObj (AffineEtaleReduction.affine (A := κ)
    (ULift.{u} ((i : ↑(L.evenResidualIndices D)) → Multiplicative (ZMod 2)) → κ)) := FiniteFunctionGroup.schemeGroup
local instance nativeProductRightHom : IsMonHom (L.ambientComponentsToResidual D m hm) := L.ambientComponentsToResidual_isMonHom D m hm
local instance nativeProductSectionHom : IsMonHom (L.componentSequenceSectionOfSmoothness D m hm Smoothness) := L.componentSequenceSection_isMonHom_of_smoothness D m hm Smoothness
local instance nativeProductKernelGroup : GrpObj (L.componentSequenceKernel D m hm) := L.componentSequenceKernelGroup D m hm

include hm in
/-- Old finite component commutativity holds on every scheme test. -/
theorem componentScheme_isCommMonObj : IsCommMonObj (L.componentTargetObject D m) := by
  apply (isCommMonObj_iff_isMulCommutative _).mpr
  intro X
  refine ⟨⟨fun f g => ?_⟩⟩
  letI := L.constantComponentSchemeIso_inv_isMonHom D m hm
  apply (cancel_mono (L.constantComponentSchemeIso D m hm).inv).mp
  rw [MonObj.mul_comp,MonObj.mul_comp]
  letI := L.componentCommGroup D m hm
  exact FiniteFunctionGroup.schemePoints_comm X _ _

/-- Component product decomposition, with the whole U-component
kernel retained and the positive-even bit scheme as second factor. -/
def componentProductIsoOfSmoothnessAndCentre : L.reducedKernelComponentInvariantScheme D m hm ⊗
    AffineEtaleReduction.affine (A := κ)
      (ULift.{u} ((i : ↑(L.evenResidualIndices D)) → Multiplicative (ZMod 2)) → κ) ≅
        L.componentTargetObject D m := by
  letI := L.componentScheme_isCommMonObj D m hm
  exact (tensorIso (L.componentKernelIsoOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups) (L.residualDicksonComponentSchemeIsoOfSmoothness D m hm Smoothness)).trans
    (SplitCommutativeGroupScheme.iso (L.ambientComponentsToResidual D m hm)
      (L.componentSequenceSectionOfSmoothness D m hm Smoothness) (L.componentSequenceSection_right_of_smoothness D m hm Smoothness))

theorem componentProductIso_group_of_smoothness_and_centre : IsMonHom (L.componentProductIsoOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups).hom ∧
    IsMonHom (L.componentProductIsoOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups).inv := by
  letI := L.componentScheme_isCommMonObj D m hm
  letI : IsMonHom (L.componentKernelIsoOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups).hom :=
    (L.componentKernelIso_group_of_smoothness_and_centre D m hm Smoothness ReductiveGroups).1
  letI : IsMonHom (L.residualDicksonComponentSchemeIsoOfSmoothness D m hm Smoothness).hom :=
    L.residualDicksonComponentSchemeIso_isMonHom_of_smoothness D m hm Smoothness
  letI : IsMonHom ((L.componentKernelIsoOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups).hom ⊗ₘ
      (L.residualDicksonComponentSchemeIsoOfSmoothness D m hm Smoothness).hom) := by
    rw [← CartesianMonoidalCategory.lift_fst_comp_snd_comp]
    infer_instance
  letI : IsMonHom (SplitCommutativeGroupScheme.iso (L.ambientComponentsToResidual D m hm)
      (L.componentSequenceSectionOfSmoothness D m hm Smoothness)
      (L.componentSequenceSection_right_of_smoothness D m hm Smoothness)).hom :=
    (SplitCommutativeGroupScheme.iso_group (L.ambientComponentsToResidual D m hm)
      (L.componentSequenceSectionOfSmoothness D m hm Smoothness)
      (L.componentSequenceSection_right_of_smoothness D m hm Smoothness)).1
  have h : IsMonHom (L.componentProductIsoOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups).hom := by
    dsimp only [componentProductIsoOfSmoothnessAndCentre,Iso.trans_hom,tensorIso_hom]
    exact CategoryTheory.instIsMonHomComp _ _
  letI : IsMonHom (L.componentProductIsoOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups).hom := h
  exact ⟨h,inferInstance⟩

/-- Both factors retain their inclusion and canonical section. -/
theorem componentProductIso_hom_of_smoothness_and_centre : (L.componentProductIsoOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups).hom =
    (fst _ _ ≫ L.reducedKernelComponentsToAmbient D m hm) *
      (snd _ _ ≫ L.componentDicksonSection D m hm) := by
  change (tensorIso (L.componentKernelIsoOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups) (L.residualDicksonComponentSchemeIsoOfSmoothness D m hm Smoothness)).hom ≫
    SplitCommutativeGroupScheme.multiplication (L.ambientComponentsToResidual D m hm)
      (L.componentSequenceSectionOfSmoothness D m hm Smoothness) = _
  rw [SplitCommutativeGroupScheme.multiplication,MonObj.comp_mul,← Category.assoc,← Category.assoc,
    tensorIso_hom,tensorHom_fst,tensorHom_snd]
  have hk : (L.componentKernelIsoOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups).hom ≫
      GroupSchemeKernel.inclusion (L.ambientComponentsToResidual D m hm) =
        L.reducedKernelComponentsToAmbient D m hm := L.componentKernelComparison_triangle D m hm
  rw [Category.assoc,hk,Category.assoc,componentSequenceSectionOfSmoothness,Iso.hom_inv_id_assoc]

theorem componentProductIso_projection_of_smoothness_and_centre :
    (L.componentProductIsoOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups).hom ≫ L.componentDicksonMapOfSmoothness D m hm Smoothness = snd _ _ := by
  letI := L.componentDicksonMap_isMonHom_of_smoothness D m hm Smoothness
  letI := L.residualDicksonComponentSchemeIso_inv_isMonHom_of_smoothness D m hm Smoothness
  have hz : L.reducedKernelComponentsToAmbient D m hm ≫ L.componentDicksonMapOfSmoothness D m hm Smoothness = 1 := by
    rw [componentDicksonMapOfSmoothness,← Category.assoc,L.componentSequence_complex,MonObj.one_comp]
  rw [L.componentProductIso_hom_of_smoothness_and_centre,MonObj.mul_comp]
  simp only [Category.assoc]
  rw [hz,L.componentDicksonSection_right_of_smoothness,MonObj.comp_one,Category.comp_id,one_mul]

/-- Every scheme test receives the product group equivalence. -/
def componentProductPointsOfSmoothnessAndCentre (X : Over (NaiveOrthogonal.Base (A := κ))) :
    (X ⟶ L.reducedKernelComponentInvariantScheme D m hm ⊗ AffineEtaleReduction.affine (A := κ)
      (ULift.{u} ((i : ↑(L.evenResidualIndices D)) → Multiplicative (ZMod 2)) → κ)) ≃*
      (X ⟶ L.componentTargetObject D m) := by
  letI := (L.componentProductIso_group_of_smoothness_and_centre D m hm Smoothness ReductiveGroups).1
  exact ScalarFiber.postIsoPoints (L.componentProductIsoOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups) X

theorem componentProductPoints_natural_of_smoothness_and_centre {X Y : Over (NaiveOrthogonal.Base (A := κ))}
    (f : X ⟶ Y) (p : Y ⟶ _) :
    L.componentProductPointsOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups X (f ≫ p) = f ≫ L.componentProductPointsOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups Y p := by
  change (f ≫ p) ≫ (L.componentProductIsoOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups).hom = f ≫ (p ≫ (L.componentProductIsoOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups).hom)
  exact Category.assoc _ _ _
end LocalDensityMass.BasedLattice
