import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentSectionSmoothness
import LocalDensityMass.Geometry.Components.KernelComparison.ComponentExactnessSmoothnessAndCentre

/-! Exact odd-reflection kernel generation for the same component
classes. The canonical section removes the even part. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory IsLocalRing
open scoped BigOperators CategoryTheory.Obj CategoryTheory.MonObj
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
local instance nativeOddGenerationLabels : Group (L.geometricComponentGroup D m) := L.componentGroupStructure D m
local instance nativeOddGenerationGGroup : GrpObj (L.componentTargetObject D m) := L.componentTargetGroup D m
local instance nativeOddGenerationHGroup : GrpObj (L.residualComponentObject D) := L.residualComponentGroup D
local instance nativeOddGenerationUGroup : GrpObj (L.reducedKernelComponentInvariantScheme D m hm) := L.reducedKernelComponentTargetGroup D m hm
local instance nativeOddGenerationBitsDecidable : DecidableEq (ULift.{u} ((i : ↑(L.evenResidualIndices D)) → Multiplicative (ZMod 2))) := Classical.decEq _
local instance nativeOddGenerationBitsGroup : GrpObj (AffineEtaleReduction.affine (A := κ)
  (ULift.{u} ((i : ↑(L.evenResidualIndices D)) → Multiplicative (ZMod 2)) → κ)) := FiniteFunctionGroup.schemeGroup

theorem componentDicksonLabelHom_odd_of_smoothness (i : ℕ) (hi : i ∈ L.oddResidualIndices D) :
    L.componentDicksonLabelHomOfSmoothness D m hm Smoothness
      (L.reflectionComponentElement D m i (Finset.mem_filter.mp hi).1) = 1 := by
  apply (FiniteFunctionGroup.evaluationPointEquiv (E := κ)).injective
  rw [map_one]
  have h := (L.componentDicksonLabelHom_value_of_smoothness D m hm Smoothness
    (L.reflectionComponentElement D m i (Finset.mem_filter.mp hi).1)).symm.trans
      (L.canonicalSourceReflection_dickson_odd_of_smoothness D m hm Smoothness i hi)
  have hh := congrArg (fun p => (ComponentAffine.sameFieldTestIso (k := κ)).inv ≫ p) h
  exact hh.trans (MonObj.comp_one _)

def oddComponentGeneratedSubgroup : Subgroup (L.geometricComponentGroup D m) :=
  Subgroup.closure (Set.range (fun i : ↑(L.oddResidualIndices D) =>
    L.reflectionComponentElement D m i.val (Finset.mem_filter.mp i.property).1))

def componentOddCorrectionOfSmoothness : L.geometricComponentGroup D m →* L.geometricComponentGroup D m := by
  let f : L.geometricComponentGroup D m →* L.geometricComponentGroup D m :=
    (L.evenComponentSectionHom D m hm).comp (L.componentDicksonLabelHomOfSmoothness D m hm Smoothness)
  exact { toFun := fun c => c * (f c)⁻¹
          map_one' := (congrArg (fun x : L.geometricComponentGroup D m => (1 : L.geometricComponentGroup D m) * x⁻¹) f.map_one).trans
            (mul_inv_cancel (1 : L.geometricComponentGroup D m))
          map_mul' := fun c d =>
            (congrArg (fun x : L.geometricComponentGroup D m => (c*d) * x⁻¹) (f.map_mul c d)).trans
              ((congrArg (fun x : L.geometricComponentGroup D m => (c*d) * x) (mul_inv_rev (f c) (f d))).trans
                ((mul_assoc c d ((f d)⁻¹ * (f c)⁻¹)).trans
                  ((congrArg (fun x : L.geometricComponentGroup D m => c*x)
                    (mul_assoc d (f d)⁻¹ (f c)⁻¹).symm).trans
                    ((congrArg (fun x : L.geometricComponentGroup D m => c*x)
                      (L.component_mul_comm D m hm (d*(f d)⁻¹) (f c)⁻¹)).trans
                      (mul_assoc c (f c)⁻¹ (d*(f d)⁻¹)).symm)))) }

theorem componentOddCorrection_even_of_smoothness (i : ↑(L.evenResidualIndices D)) :
    L.componentOddCorrectionOfSmoothness D m hm Smoothness (L.evenComponentGenerator D m i) = 1 := by
  change L.evenComponentGenerator D m i *
    (L.evenComponentSectionHom D m hm (L.componentDicksonLabelHomOfSmoothness D m hm Smoothness (L.evenComponentGenerator D m i)))⁻¹ = 1
  rw [show L.componentDicksonLabelHomOfSmoothness D m hm Smoothness (L.evenComponentGenerator D m i) =
      L.residualDicksonStandardBasis D i from L.componentDicksonLabelHom_reflection_of_smoothness D m hm Smoothness i,
    L.evenComponentSectionHom_basis]
  exact mul_inv_cancel _

theorem componentOddCorrection_odd_of_smoothness (i : ℕ) (hi : i ∈ L.oddResidualIndices D) :
    L.componentOddCorrectionOfSmoothness D m hm Smoothness (L.reflectionComponentElement D m i (Finset.mem_filter.mp hi).1) =
      L.reflectionComponentElement D m i (Finset.mem_filter.mp hi).1 := by
  let c := L.reflectionComponentElement D m i (Finset.mem_filter.mp hi).1
  have hs : L.evenComponentSectionHom D m hm
      (L.componentDicksonLabelHomOfSmoothness D m hm Smoothness c) = 1 :=
    (congrArg (fun b => L.evenComponentSectionHom D m hm b)
      (L.componentDicksonLabelHom_odd_of_smoothness D m hm Smoothness i hi)).trans
        (L.evenComponentSectionHom D m hm).map_one
  exact (congrArg (fun x : L.geometricComponentGroup D m => c * x⁻¹) hs).trans
    ((congrArg (fun x : L.geometricComponentGroup D m => c*x)
      (inv_one : (1 : L.geometricComponentGroup D m)⁻¹ = 1)).trans (mul_one c))

include hm in
theorem componentOddCorrection_mem_of_smoothness (c : L.geometricComponentGroup D m) :
    L.componentOddCorrectionOfSmoothness D m hm Smoothness c ∈ L.oddComponentGeneratedSubgroup D m := by
  obtain ⟨indices,rfl⟩ := L.component_product D m hm c
  rw [map_list_prod]
  simp only [List.map_map]
  apply Subgroup.list_prod_mem
  intro a ha
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
  dsimp only [Function.comp_apply]
  rcases Nat.even_or_odd (L.residualDimension D i.val) with he|ho
  · have hi : i.val ∈ L.evenResidualIndices D := Finset.mem_filter.mpr ⟨i.property,he⟩
    have hh := L.componentOddCorrection_even_of_smoothness D m hm Smoothness ⟨i.val,hi⟩
    change L.componentOddCorrectionOfSmoothness D m hm Smoothness (L.reflectionComponentElement D m i.val i.property) ∈ _
    change L.componentOddCorrectionOfSmoothness D m hm Smoothness (L.reflectionComponentElement D m i.val i.property) = 1 at hh
    rw [hh]
    exact Subgroup.one_mem _
  · have hi : i.val ∈ L.oddResidualIndices D := Finset.mem_filter.mpr ⟨i.property,ho⟩
    rw [L.componentOddCorrection_odd_of_smoothness D m hm Smoothness i.val hi]
    exact Subgroup.subset_closure ⟨⟨i.val,hi⟩,rfl⟩

/-- Kernel of the right-label hom is generated by the OLD odd
canonical source classes, without a replacement component presentation. -/
theorem componentDicksonLabelHom_kernel_of_smoothness :
    (L.componentDicksonLabelHomOfSmoothness D m hm Smoothness).ker = L.oddComponentGeneratedSubgroup D m := by
  apply le_antisymm
  · intro c hc
    have h := L.componentOddCorrection_mem_of_smoothness D m hm Smoothness c
    change L.componentDicksonLabelHomOfSmoothness D m hm Smoothness c = 1 at hc
    change c * (L.evenComponentSectionHom D m hm (L.componentDicksonLabelHomOfSmoothness D m hm Smoothness c))⁻¹ ∈ _ at h
    have hs : L.evenComponentSectionHom D m hm
        (L.componentDicksonLabelHomOfSmoothness D m hm Smoothness c) = 1 :=
      (congrArg (fun b => L.evenComponentSectionHom D m hm b) hc).trans
        (L.evenComponentSectionHom D m hm).map_one
    have he : c * (L.evenComponentSectionHom D m hm
        (L.componentDicksonLabelHomOfSmoothness D m hm Smoothness c))⁻¹ = c :=
      (congrArg (fun x : L.geometricComponentGroup D m => c * x⁻¹) hs).trans
        ((congrArg (fun x : L.geometricComponentGroup D m => c*x)
          (inv_one : (1 : L.geometricComponentGroup D m)⁻¹ = 1)).trans (mul_one c))
    exact he ▸ h
  · change Subgroup.closure _ ≤ _
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i,rfl⟩
    exact L.componentDicksonLabelHom_odd_of_smoothness D m hm Smoothness i.val i.property

/-- The even section has precisely the subgroup generated by the OLD
canonical even reflections; both directions retain the generators. -/
theorem evenComponentSectionHom_range :
    (L.evenComponentSectionHom D m hm).range =
      Subgroup.closure (Set.range (L.evenComponentGenerator D m)) := by
  letI := L.componentCommGroup D m hm
  apply le_antisymm
  · rintro _ ⟨b,rfl⟩
    change (∏ i : ↑(L.evenResidualIndices D), BinaryReflection.bitHom
      (L.evenComponentGenerator D m i) (L.evenComponentGenerator_mul_self D m i) (b.down i)) ∈ _
    apply Subgroup.prod_mem
    intro i _
    change (if b.down i=1 then 1 else L.evenComponentGenerator D m i) ∈ _
    split_ifs
    · exact Subgroup.one_mem _
    · exact Subgroup.subset_closure ⟨i,rfl⟩
  · apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨L.residualDicksonStandardBasis D i,L.evenComponentSectionHom_basis D m hm i⟩

include Smoothness in
/-- Rational odd classes have unit value under the right component arrow. -/
theorem oddComponentPoint_identity_of_smoothness (i : ↑(L.oddResidualIndices D)) :
    L.constantRationalLabelPoint D m hm
      (L.reflectionComponentElement D m i.val (Finset.mem_filter.mp i.property).1) ≫
        L.ambientComponentsToResidual D m hm = 1 := by
  letI := L.residualDicksonComponentSchemeIso_inv_isMonHom_of_smoothness D m hm Smoothness
  apply (cancel_mono (L.residualDicksonComponentSchemeIsoOfSmoothness D m hm Smoothness).inv).mp
  rw [Category.assoc,MonObj.one_comp]
  exact L.canonicalSourceReflection_dickson_odd_of_smoothness D m hm Smoothness i.val i.property

def oddUComponentPointOfSmoothnessAndCentre (i : ↑(L.oddResidualIndices D)) :
    AffineEtaleReduction.affine (A := κ) κ ⟶ L.reducedKernelComponentInvariantScheme D m hm :=
  Classical.choose ((L.componentSequence_allScheme_exact_of_smoothness_and_centre D m hm Smoothness ReductiveGroups _ _).mp
    (L.oddComponentPoint_identity_of_smoothness D m hm Smoothness i))

theorem oddUComponentPoint_triangle_of_smoothness_and_centre (i : ↑(L.oddResidualIndices D)) :
    L.oddUComponentPointOfSmoothnessAndCentre D m hm Smoothness ReductiveGroups i ≫ L.reducedKernelComponentsToAmbient D m hm =
      L.constantRationalLabelPoint D m hm
        (L.reflectionComponentElement D m i.val (Finset.mem_filter.mp i.property).1) :=
  (Classical.choose_spec ((L.componentSequence_allScheme_exact_of_smoothness_and_centre D m hm Smoothness ReductiveGroups _ _).mp
    (L.oddComponentPoint_identity_of_smoothness D m hm Smoothness i))).1
end LocalDensityMass.BasedLattice
