import LocalDensityMass.Geometry.Components.ReflectionAndDickson.CanonicalDicksonCoordinatesSmoothness
import LocalDensityMass.Geometry.Components.ReflectionAndDickson.BinaryReflectionSection
import LocalDensityMass.Manuscript.Section04.ReflectionCentrality
import LocalDensityMass.Foundations.FiniteGroups.FiniteConstantGroupMap

/-! The canonical even reflection products give a section of the same
component arrow, through whole finite-function algebra maps. -/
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
local instance nativeSectionLabels : Group (L.geometricComponentGroup D m) := L.componentGroupStructure D m
local instance nativeSectionFinite : Finite (L.geometricComponentGroup D m) := L.componentGroup_finite D m
local instance nativeSectionFintype : Fintype (L.geometricComponentGroup D m) := Fintype.ofFinite _
local instance nativeSectionDecidable : DecidableEq (L.geometricComponentGroup D m) := Classical.decEq _
local instance nativeSectionHGroup : GrpObj (L.residualComponentObject D) := L.residualComponentGroup D
local instance nativeSectionGGroup : GrpObj (L.componentTargetObject D m) := L.componentTargetGroup D m
local instance nativeSectionConstantGroup : GrpObj (AffineEtaleReduction.affine (A := κ) (L.geometricComponentGroup D m → κ)) := L.constantComponentGroup D m
local instance nativeSectionBitsDecidable : DecidableEq (ULift.{u} ((i : ↑(L.evenResidualIndices D)) → Multiplicative (ZMod 2))) := Classical.decEq _
local instance nativeSectionBitsGroup : GrpObj (AffineEtaleReduction.affine (A := κ)
    (ULift.{u} ((i : ↑(L.evenResidualIndices D)) → Multiplicative (ZMod 2)) → κ)) := FiniteFunctionGroup.schemeGroup

def evenComponentGenerator (i : ↑(L.evenResidualIndices D)) : L.geometricComponentGroup D m :=
  L.reflectionComponentElement D m i.val (Finset.mem_filter.mp i.property).1

theorem evenComponentGenerator_mul_self (i : ↑(L.evenResidualIndices D)) :
    L.evenComponentGenerator D m i * L.evenComponentGenerator D m i = 1 :=
  L.reflectionComponentElement_mul_self D m i.val (Finset.mem_filter.mp i.property).1

theorem constantRationalLabelPoint_factor (c : L.geometricComponentGroup D m) :
    AffineEtaleReduction.affineMap (Pi.evalAlgHom κ (fun _ => κ) c) ≫
      (L.constantComponentSchemeIso D m hm).hom = L.constantRationalLabelPoint D m hm c := by
  change AffineEtaleReduction.affineMap (Pi.evalAlgHom κ (fun _ => κ) c) ≫
    AffineEtaleReduction.affineMap (L.constantComponentAlgEquiv D m hm).toAlgHom = _
  exact (AffineEtaleReduction.affineMap_comp
    (L.constantComponentAlgEquiv D m hm).toAlgHom
    (Pi.evalAlgHom κ (fun _ => κ) c)).symm

def evenComponentSectionHom :
    ULift.{u} ((i : ↑(L.evenResidualIndices D)) → Multiplicative (ZMod 2)) →* L.geometricComponentGroup D m := by
  letI := L.componentCommGroup D m hm
  exact BinaryReflection.productHom (I := ↑(L.evenResidualIndices D))
    (L.evenComponentGenerator D m) (L.evenComponentGenerator_mul_self D m)

theorem evenComponentSectionHom_basis (i : ↑(L.evenResidualIndices D)) :
    L.evenComponentSectionHom D m hm (L.residualDicksonStandardBasis D i) =
      L.reflectionComponentElement D m i.val (Finset.mem_filter.mp i.property).1 :=
  by
    letI := L.componentCommGroup D m hm
    exact BinaryReflection.productHom_basis _ _ i

def componentDicksonSection : AffineEtaleReduction.affine (A := κ)
    (ULift.{u} ((i : ↑(L.evenResidualIndices D)) → Multiplicative (ZMod 2)) → κ) ⟶
      L.componentTargetObject D m :=
  FiniteFunctionGroup.homScheme (L.evenComponentSectionHom D m hm) ≫
    (L.constantComponentSchemeIso D m hm).hom

theorem componentDicksonSection_isMonHom : IsMonHom (L.componentDicksonSection D m hm) := by
  letI : IsMonHom (FiniteFunctionGroup.homScheme (k := κ) (L.evenComponentSectionHom D m hm)) :=
    FiniteFunctionGroup.homScheme_isMonHom (k := κ) (L.evenComponentSectionHom D m hm)
  letI : IsMonHom (L.constantComponentSchemeIso D m hm).hom :=
    L.constantComponentSchemeIso_isMonHom D m hm
  dsimp only [componentDicksonSection]
  infer_instance

theorem componentDicksonSection_value
    (b : ULift.{u} ((i : ↑(L.evenResidualIndices D)) → Multiplicative (ZMod 2))) :
    AffineEtaleReduction.affineMap (Pi.evalAlgHom κ (fun _ => κ) b) ≫
      L.componentDicksonSection D m hm =
    L.constantRationalLabelPoint D m hm (L.evenComponentSectionHom D m hm b) := by
  exact (Category.assoc
    (AffineEtaleReduction.affineMap (Pi.evalAlgHom κ (fun _ => κ) b))
    (FiniteFunctionGroup.homScheme (k := κ) (L.evenComponentSectionHom D m hm))
    (L.constantComponentSchemeIso D m hm).hom).symm.trans
      ((congrArg (fun p => p ≫ (L.constantComponentSchemeIso D m hm).hom)
        (FiniteFunctionGroup.homScheme_evaluation (k := κ)
          (L.evenComponentSectionHom D m hm) b)).trans
        (L.constantRationalLabelPoint_factor D m hm _))
local instance nativeSectionMapMonHom : IsMonHom
    ((L.constantComponentSchemeIso D m hm).hom ≫ L.componentDicksonMapOfSmoothness D m hm Smoothness) := by
  letI : IsMonHom (L.constantComponentSchemeIso D m hm).hom :=
    L.constantComponentSchemeIso_isMonHom D m hm
  letI := L.componentDicksonMap_isMonHom_of_smoothness D m hm Smoothness
  infer_instance

/-- Whole coefficient recovery of the right component arrow. -/
def componentDicksonLabelHomOfSmoothness : L.geometricComponentGroup D m →*
    ULift.{u} ((i : ↑(L.evenResidualIndices D)) → Multiplicative (ZMod 2)) :=
by
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.geometricComponentGroup D m → κ)) :=
    FiniteFunctionGroup.schemeGroup
  letI : IsMonHom ((L.constantComponentSchemeIso D m hm).hom ≫
      L.componentDicksonMapOfSmoothness D m hm Smoothness) :=
    L.nativeSectionMapMonHom D m hm Smoothness
  exact FiniteFunctionGroup.labelHom
    ((L.constantComponentSchemeIso D m hm).hom ≫ L.componentDicksonMapOfSmoothness D m hm Smoothness)

theorem componentDicksonLabelHom_value_of_smoothness (c : L.geometricComponentGroup D m) :
    L.constantRationalLabelPoint D m hm c ≫ L.componentDicksonMapOfSmoothness D m hm Smoothness =
      AffineEtaleReduction.affineMap (Pi.evalAlgHom κ (fun _ => κ)
        (L.componentDicksonLabelHomOfSmoothness D m hm Smoothness c)) := by
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.geometricComponentGroup D m → κ)) :=
    FiniteFunctionGroup.schemeGroup
  letI : IsMonHom ((L.constantComponentSchemeIso D m hm).hom ≫
      L.componentDicksonMapOfSmoothness D m hm Smoothness) :=
    L.nativeSectionMapMonHom D m hm Smoothness
  have h := FiniteFunctionGroup.labelHom_evaluation
    ((L.constantComponentSchemeIso D m hm).hom ≫ L.componentDicksonMapOfSmoothness D m hm Smoothness) c
  rw [← Category.assoc,L.constantRationalLabelPoint_factor] at h
  exact h

theorem componentDicksonLabelHom_reflection_of_smoothness (i : ↑(L.evenResidualIndices D)) :
    L.componentDicksonLabelHomOfSmoothness D m hm Smoothness
      (L.reflectionComponentElement D m i.val (Finset.mem_filter.mp i.property).1) =
        L.residualDicksonStandardBasis D i := by
  apply FiniteFunctionGroup.evaluationPoint_injective (E := κ)
  have h := (L.componentDicksonLabelHom_value_of_smoothness D m hm Smoothness
    (L.reflectionComponentElement D m i.val (Finset.mem_filter.mp i.property).1)).symm.trans
      (L.canonicalSourceReflection_dickson_even_of_smoothness D m hm Smoothness i)
  exact congrArg (fun p => (ComponentAffine.sameFieldTestIso (k := κ)).inv ≫ p) h

/-- The finite-group section is right inverse on every binary value. -/
theorem evenComponentSectionHom_right_of_smoothness
    (b : ULift.{u} ((i : ↑(L.evenResidualIndices D)) → Multiplicative (ZMod 2))) :
    L.componentDicksonLabelHomOfSmoothness D m hm Smoothness (L.evenComponentSectionHom D m hm b) = b := by
  letI := L.componentCommGroup D m hm
  change L.componentDicksonLabelHomOfSmoothness D m hm Smoothness
    (∏ i : ↑(L.evenResidualIndices D), BinaryReflection.bitHom
      (L.evenComponentGenerator D m i) (L.evenComponentGenerator_mul_self D m i) (b.down i)) = b
  rw [map_prod]
  trans ∏ i, BinaryReflection.bitHom (BinaryReflection.basis i)
    (BinaryReflection.basis_mul_self i) (b.down i)
  · apply Finset.prod_congr rfl
    intro i _
    change L.componentDicksonLabelHomOfSmoothness D m hm Smoothness (if b.down i=1 then 1 else _) =
      if b.down i=1 then 1 else _
    split_ifs
    · exact map_one _
    · exact L.componentDicksonLabelHom_reflection_of_smoothness D m hm Smoothness i
  · exact BinaryReflection.bits_product b

/-- Entire scheme section equation, detected by all function coefficients. -/
theorem componentDicksonSection_right_of_smoothness :
    L.componentDicksonSection D m hm ≫ L.componentDicksonMapOfSmoothness D m hm Smoothness = 𝟙 _ := by
  apply FiniteFunctionGroup.maps_ext
  intro b
  rw [← Category.assoc,L.componentDicksonSection_value,
    L.componentDicksonLabelHom_value_of_smoothness,L.evenComponentSectionHom_right_of_smoothness,Category.comp_id]

/-- The section of the right component arrow. -/
def componentSequenceSectionOfSmoothness : L.residualComponentObject D ⟶ L.componentTargetObject D m :=
  (L.residualDicksonComponentSchemeIsoOfSmoothness D m hm Smoothness).inv ≫ L.componentDicksonSection D m hm

theorem componentSequenceSection_isMonHom_of_smoothness : IsMonHom (L.componentSequenceSectionOfSmoothness D m hm Smoothness) := by
  letI := L.residualDicksonComponentSchemeIso_inv_isMonHom_of_smoothness D m hm Smoothness
  letI := L.componentDicksonSection_isMonHom D m hm
  dsimp only [componentSequenceSectionOfSmoothness]
  infer_instance

theorem componentSequenceSection_right_of_smoothness :
    L.componentSequenceSectionOfSmoothness D m hm Smoothness ≫ L.ambientComponentsToResidual D m hm = 𝟙 _ := by
  apply (cancel_mono (L.residualDicksonComponentSchemeIsoOfSmoothness D m hm Smoothness).inv).mp
  change ((L.residualDicksonComponentSchemeIsoOfSmoothness D m hm Smoothness).inv ≫ L.componentDicksonSection D m hm) ≫
    L.ambientComponentsToResidual D m hm ≫ (L.residualDicksonComponentSchemeIsoOfSmoothness D m hm Smoothness).inv = _
  simp only [Category.assoc]
  change (L.residualDicksonComponentSchemeIsoOfSmoothness D m hm Smoothness).inv ≫
    L.componentDicksonSection D m hm ≫ L.componentDicksonMapOfSmoothness D m hm Smoothness = _
  rw [L.componentDicksonSection_right_of_smoothness,Category.comp_id,Category.id_comp]

/-- Every scheme test has a genuine, natural split point group hom. -/
def componentSectionPointsOfSmoothness (X : Over (NaiveOrthogonal.Base (A := κ))) :
    (X ⟶ L.residualComponentObject D) →* (X ⟶ L.componentTargetObject D m) := by
  letI := L.componentSequenceSection_isMonHom_of_smoothness D m hm Smoothness
  exact GroupSchemeKernel.pointHom (L.componentSequenceSectionOfSmoothness D m hm Smoothness) X

theorem componentSectionPoints_right_of_smoothness (X : Over (NaiveOrthogonal.Base (A := κ)))
    (p : X ⟶ L.residualComponentObject D) :
    L.componentSectionPointsOfSmoothness D m hm Smoothness X p ≫ L.ambientComponentsToResidual D m hm = p := by
  change (p ≫ L.componentSequenceSectionOfSmoothness D m hm Smoothness) ≫ L.ambientComponentsToResidual D m hm = p
  rw [Category.assoc,L.componentSequenceSection_right_of_smoothness,Category.comp_id]

theorem componentSectionPoints_natural_of_smoothness {X Y : Over (NaiveOrthogonal.Base (A := κ))}
    (f : X ⟶ Y) (p : Y ⟶ L.residualComponentObject D) :
    L.componentSectionPointsOfSmoothness D m hm Smoothness X (f ≫ p) = f ≫ L.componentSectionPointsOfSmoothness D m hm Smoothness Y p := by
  change (f ≫ p) ≫ L.componentSequenceSectionOfSmoothness D m hm Smoothness = f ≫ (p ≫ L.componentSequenceSectionOfSmoothness D m hm Smoothness)
  exact Category.assoc _ _ _

end LocalDensityMass.BasedLattice
