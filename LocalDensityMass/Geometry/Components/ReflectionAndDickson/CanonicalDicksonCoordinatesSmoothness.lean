import LocalDensityMass.Geometry.Components.ReflectionAndDickson.CanonicalResidualReflections
import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ResidualDicksonSchemeSmoothness
import LocalDensityMass.Foundations.FlatDescent.RationalScalarInjectionCore

/-! Canonical reflection classes have the standard-basis
Dickson scheme values over kappa. All component triangles are retained. -/
noncomputable section
open Module IsLocalRing CategoryTheory AlgebraicGeometry MonoidalCategory
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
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
local instance canonicalDicksonPiGGroupSmoothness : GrpObj (L.componentTargetObject D m) := L.componentTargetGroup D m
local instance canonicalDicksonPiHGroupSmoothness : GrpObj (L.residualComponentObject D) := L.residualComponentGroup D
local instance canonicalDicksonGGroupSmoothness : GrpObj (L.componentResidueObject D m) := L.componentResidueGroupObject D m
local instance canonicalDicksonHGroupSmoothness : GrpObj (L.residualProductTarget D) := L.residualProductGroup D
local instance canonicalDicksonLabelsSmoothness : Group (L.geometricComponentGroup D m) := L.componentGroupStructure D m
local instance canonicalDicksonBitDecidableSmoothness : DecidableEq (ULift.{u} ((i : ↑(L.evenResidualIndices D)) → Multiplicative (ZMod 2))) := Classical.decEq _
local instance canonicalDicksonBitGroupSmoothness : GrpObj (AffineEtaleReduction.affine (A := κ)
    (ULift.{u} ((i : ↑(L.evenResidualIndices D)) → Multiplicative (ZMod 2)) → κ)) := FiniteFunctionGroup.schemeGroup

local instance canonicalDicksonBitsAffineSmoothness : IsAffine (AffineEtaleReduction.affine (A := κ)
    (ULift.{u} ((i : ↑(L.evenResidualIndices D)) → Multiplicative (ZMod 2)) → κ)).left :=
  inferInstanceAs (IsAffine (Spec (CommRingCat.of
    (ULift.{u} ((i : ↑(L.evenResidualIndices D)) → Multiplicative (ZMod 2)) → κ))))

/-- The right component map in Dickson scheme coordinates. -/
def componentDicksonMapOfSmoothness : L.componentTargetObject D m ⟶
    AffineEtaleReduction.affine (A := κ)
      (ULift.{u} ((i : ↑(L.evenResidualIndices D)) → Multiplicative (ZMod 2)) → κ) :=
  L.ambientComponentsToResidual D m hm ≫ (L.residualDicksonComponentSchemeIsoOfSmoothness D m hm Smoothness).inv

theorem componentDicksonMap_isMonHom_of_smoothness : IsMonHom (L.componentDicksonMapOfSmoothness D m hm Smoothness) := by
  letI := L.ambientComponentsToResidual_isMonHom D m hm
  letI := L.residualDicksonComponentSchemeIso_inv_isMonHom_of_smoothness D m hm Smoothness
  dsimp only [componentDicksonMapOfSmoothness]
  infer_instance

/-- Entire phi/component square, not a label-only equation. -/
theorem componentDicksonMap_triangle_of_smoothness :
    L.residueComponentGroupMap D m ≫ L.componentDicksonMapOfSmoothness D m hm Smoothness =
      L.residualProductMap D m hm ≫ L.residualDicksonComponentProjectionOfSmoothness D m hm Smoothness := by
  rw [componentDicksonMapOfSmoothness,← Category.assoc,L.ambientComponentsToResidual_triangle,Category.assoc]
  rfl

/-- Residue field rational point of the same component class. -/
def constantRationalLabelPoint (c : L.geometricComponentGroup D m) :
    AffineEtaleReduction.affine (A := κ) κ ⟶ L.componentTargetObject D m :=
  AffineEtaleReduction.affineMap ((Pi.evalAlgHom κ (fun _ => κ) c).comp
    (L.constantComponentAlgEquiv D m hm).toAlgHom)

theorem constantRationalLabelPoint_scalar (c : L.geometricComponentGroup D m) :
    AffineEtaleReduction.affineMap (Algebra.ofId κ (AlgebraicClosure κ)) ≫
      L.constantRationalLabelPoint D m hm c = L.constantLabelPoint D m hm c := by
  exact (AffineEtaleReduction.affineMap_comp
    ((Pi.evalAlgHom κ (fun _ => κ) c).comp
      (L.constantComponentAlgEquiv D m hm).toAlgHom)
    (Algebra.ofId κ (AlgebraicClosure κ))).symm.trans (by rfl)

/-- All coefficients of each rational class retain its OLD component class, under the faithful scalar inclusion. -/
theorem constantRationalLabelPoint_value (c : L.geometricComponentGroup D m)
    (f : L.invariantComponentAlgebra D m) :
    algebraMap κ (AlgebraicClosure κ)
      (AffineEtaleReduction.coordinates (L.invariantComponentAlgebra D m)
        (L.constantRationalLabelPoint D m hm c) f) = f.val (L.componentClassesEquiv D m c) := by
  rw [constantRationalLabelPoint,AffineEtaleReduction.coordinates_affineMap]
  exact L.constantComponentCoordinates_value D m hm f c

/-- The standard basis retains the factor indices and bits. -/
def residualDicksonStandardBasis (i : ↑(L.evenResidualIndices D)) :
    ULift.{u} ((j : ↑(L.evenResidualIndices D)) → Multiplicative (ZMod 2)) :=
  ULift.up (fun j => if j = i then Multiplicative.ofAdd (1 : ZMod 2) else 1)

/-- EVEN canonical reflection images, with all function coefficients
on the canonical-closure scheme test. -/
theorem canonicalSourceReflection_dickson_even_closure_of_smoothness (i : ↑(L.evenResidualIndices D)) :
    L.constantLabelPoint D m hm
      (L.reflectionComponentElement D m i.val (Finset.mem_filter.mp i.property).1) ≫
        L.componentDicksonMapOfSmoothness D m hm Smoothness =
      AffineEtaleReduction.affineMap ((Algebra.ofId κ (AlgebraicClosure κ)).comp
        (Pi.evalAlgHom κ (fun _ => κ) (L.residualDicksonStandardBasis D i))) := by
  letI := L.residualModule D i.val
  obtain ⟨hp,he⟩ := (L.mem_evenResidualIndices D i.val).mp i.property
  obtain ⟨w,hw⟩ := L.exists_evenResidualStabilizerGeometry D (K := AlgebraicClosure κ) i.val he hp
  have hQ : ScalarExtension.quadratic (T := AlgebraicClosure κ) (L.residualQuadratic D i.val) w ≠ 0 := hw.norm.symm ▸ one_ne_zero
  obtain ⟨g,hg,hc⟩ := L.exists_canonicalSourceResidualSymmetryLift D m hm i.val (Finset.mem_filter.mp i.property).1 w hQ
  rw [← hc,Category.assoc,L.componentDicksonMap_triangle_of_smoothness,← Category.assoc,hg]
  apply (AffineEtaleReduction.coordinatesEquiv
    (ULift.{u} ((j : ↑(L.evenResidualIndices D)) → Multiplicative (ZMod 2)) → κ)).injective
  change AffineEtaleReduction.coordinates _ (_ ≫ _) =
    AffineEtaleReduction.coordinates _ (AffineEtaleReduction.affineMap _)
  rw [L.residualDicksonComponentProjection_point_of_smoothness,AffineEtaleReduction.coordinates_affineMap]
  have hδ : L.residualDicksonCoordinates D (AlgebraicClosure κ)
      (L.residualSymmetryPoint D i.val (AlgebraicClosure κ) w hQ ≫ L.residualSupportedFactor D i.val) =
      (L.residualDicksonStandardBasis D i).down := by
    funext j
    exact L.residualDicksonCoordinates_supported_symmetry D i w hQ j
  dsimp only [residualDicksonPointEvaluation]
  rw [hδ]

/-- ODD canonical reflections have entire unit right component value. The
proof uses the whole odd factor H0 section, without an odd rank character. -/
theorem canonicalSourceReflection_dickson_odd_closure_of_smoothness (i : ℕ) (hi : i ∈ L.oddResidualIndices D) :
    L.constantLabelPoint D m hm
      (L.reflectionComponentElement D m i (Finset.mem_filter.mp hi).1) ≫
        L.componentDicksonMapOfSmoothness D m hm Smoothness = 1 := by
  letI := L.residualModule D i
  have ho := ((L.mem_oddResidualIndices D i).mp hi).2
  obtain ⟨w,hw,_⟩ := L.exists_normalizedResidualPolarVector D (K := AlgebraicClosure κ) i ho
  have hQ : ScalarExtension.quadratic (T := AlgebraicClosure κ) (L.residualQuadratic D i) w ≠ 0 := hw.symm ▸ one_ne_zero
  obtain ⟨g,hg,hc⟩ := L.exists_canonicalSourceResidualSymmetryLift D m hm i (Finset.mem_filter.mp hi).1 w hQ
  letI := L.residualDicksonComponentSchemeIso_inv_isMonHom_of_smoothness D m hm Smoothness
  rw [← hc,Category.assoc,L.componentDicksonMap_triangle_of_smoothness,← Category.assoc,hg]
  change L.residualSymmetryPoint D i (AlgebraicClosure κ) w hQ ≫
    (L.residualSupportedFactor D i ≫ L.residualComponentProjection D) ≫
      (L.residualDicksonComponentSchemeIsoOfSmoothness D m hm Smoothness).inv = 1
  rw [L.residualOddSupportedFactor_component D i ho]
  simp only [MonObj.comp_one,MonObj.one_comp]

/-- Residue field rational canonical even reflection has the exact standard
basis scheme value, by faithful scalar detection of the proved whole equation. -/
theorem canonicalSourceReflection_dickson_even_of_smoothness (i : ↑(L.evenResidualIndices D)) :
    L.constantRationalLabelPoint D m hm
      (L.reflectionComponentElement D m i.val (Finset.mem_filter.mp i.property).1) ≫
        L.componentDicksonMapOfSmoothness D m hm Smoothness =
      AffineEtaleReduction.affineMap (Pi.evalAlgHom κ (fun _ => κ) (L.residualDicksonStandardBasis D i)) := by
  apply ReducedTestDiagonal.rational_scalar_injective (AlgebraicClosure κ)
    (AffineEtaleReduction.affine (A := κ)
      (ULift.{u} ((j : ↑(L.evenResidualIndices D)) → Multiplicative (ZMod 2)) → κ))
  dsimp only
  rw [← Category.assoc,L.constantRationalLabelPoint_scalar,
    L.canonicalSourceReflection_dickson_even_closure_of_smoothness,← AffineEtaleReduction.affineMap_comp]

theorem canonicalSourceReflection_dickson_odd_of_smoothness (i : ℕ) (hi : i ∈ L.oddResidualIndices D) :
    L.constantRationalLabelPoint D m hm
      (L.reflectionComponentElement D m i (Finset.mem_filter.mp hi).1) ≫
        L.componentDicksonMapOfSmoothness D m hm Smoothness = 1 := by
  apply ReducedTestDiagonal.rational_scalar_injective (AlgebraicClosure κ)
    (AffineEtaleReduction.affine (A := κ)
      (ULift.{u} ((j : ↑(L.evenResidualIndices D)) → Multiplicative (ZMod 2)) → κ))
  dsimp only
  rw [← Category.assoc,L.constantRationalLabelPoint_scalar,
    L.canonicalSourceReflection_dickson_odd_closure_of_smoothness D m hm Smoothness i hi,MonObj.comp_one]

/-- Every scheme test retains the canonical even image equation,
including nonaffine and nonreduced tests. -/
theorem canonicalSourceReflection_dickson_even_allScheme_of_smoothness
    (i : ↑(L.evenResidualIndices D)) (X : Over (NaiveOrthogonal.Base (A := κ)))
    (f : X ⟶ AffineEtaleReduction.affine (A := κ) κ) :
    (f ≫ L.constantRationalLabelPoint D m hm
      (L.reflectionComponentElement D m i.val (Finset.mem_filter.mp i.property).1)) ≫
      L.componentDicksonMapOfSmoothness D m hm Smoothness =
      f ≫ AffineEtaleReduction.affineMap (Pi.evalAlgHom κ (fun _ => κ) (L.residualDicksonStandardBasis D i)) := by
  rw [Category.assoc,L.canonicalSourceReflection_dickson_even_of_smoothness D m hm Smoothness]

theorem canonicalSourceReflection_dickson_odd_allScheme_of_smoothness
    (i : ℕ) (hi : i ∈ L.oddResidualIndices D) (X : Over (NaiveOrthogonal.Base (A := κ)))
    (f : X ⟶ AffineEtaleReduction.affine (A := κ) κ) :
    (f ≫ L.constantRationalLabelPoint D m hm
      (L.reflectionComponentElement D m i (Finset.mem_filter.mp hi).1)) ≫
      L.componentDicksonMapOfSmoothness D m hm Smoothness = 1 := by
  rw [Category.assoc,L.canonicalSourceReflection_dickson_odd_of_smoothness D m hm Smoothness i hi,MonObj.comp_one]

end LocalDensityMass.BasedLattice
