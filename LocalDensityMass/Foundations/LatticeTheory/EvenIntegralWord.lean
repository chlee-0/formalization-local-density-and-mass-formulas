import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentSectionSmoothness
import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionComponentCoordinates
import LocalDensityMass.Geometry.Components.ComponentSchemes.IntegralComponentGeneration
import LocalDensityMass.Foundations.FiniteGroups.FiniteConstantFieldPoints

/-! Ordered canonical even A-reflections and their reductions. -/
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
local instance nativeIntegralResidueLabels : Group (L.geometricComponentGroup D m) := L.componentGroupStructure D m
local instance nativeIntegralWordFinite : Finite (L.geometricComponentGroup D m) := L.componentGroup_finite D m
local instance nativeIntegralWordFintype : Fintype (L.geometricComponentGroup D m) := Fintype.ofFinite _
local instance nativeIntegralWordDecidable : DecidableEq (L.geometricComponentGroup D m) := Classical.decEq _
local instance nativeIntegralResidueGGroup : GrpObj (L.componentResidueObject D m) := L.componentResidueGroupObject D m
local instance nativeIntegralResiduePiGGroup : GrpObj (L.componentTargetObject D m) := L.componentTargetGroup D m
local instance nativeIntegralResidueGeometricGroup : GrpObj (L.geometricModelGroup D m) := L.geometricGroupObject D m
local instance nativeIntegralResiduePiGAffine : IsAffine (L.componentTargetObject D m).left :=
  inferInstanceAs (IsAffine (Spec (CommRingCat.of (L.invariantComponentAlgebra D m))))

def integralResiduePoint (g : NaiveOrthogonal.Point L.gram A) :
    AffineEtaleReduction.affine (A := κ) κ ⟶ L.componentResidueObject D m := by
  letI : Algebra A κ := D.reduction.toAlgebra
  exact AffineEtaleReduction.affineMap (L.smoothResidueEvaluation D m (Algebra.ofId A κ) g)

theorem integralResiduePoint_component (g : NaiveOrthogonal.Point L.gram A) :
    L.integralResiduePoint D m g ≫ L.residueComponentGroupMap D m =
      L.constantRationalLabelPoint D m hm (L.integralIsometryComponentHom D m g) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A (AlgebraicClosure κ) := ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  apply ReducedTestDiagonal.rational_scalar_injective (AlgebraicClosure κ) (L.componentTargetObject D m)
  dsimp only
  rw [← Category.assoc,L.constantRationalLabelPoint_scalar]
  change (AffineEtaleReduction.affineMap (Algebra.ofId κ (AlgebraicClosure κ)) ≫
    AffineEtaleReduction.affineMap (L.smoothResidueEvaluation D m (Algebra.ofId A κ) g)) ≫ _ = _
  rw [L.smoothClosurePoint_scalar D m A]
  apply (AffineEtaleReduction.coordinatesEquiv (L.invariantComponentAlgebra D m)).injective
  change AffineEtaleReduction.coordinates (L.invariantComponentAlgebra D m) (_ ≫ _) =
    AffineEtaleReduction.coordinates (L.invariantComponentAlgebra D m) (AffineEtaleReduction.affineMap _)
  refine (L.residueComponentGroupMap_fieldCoordinates D m
    (L.smoothClosurePoint D m A _ g)).trans ?_
  rw [AffineEtaleReduction.coordinates_affineMap]
  apply AlgHom.ext
  intro f
  change L.geometricComponentPointHom D m
    (L.residueFieldPointsMulEquiv D m (L.smoothClosurePoint D m A _ g)) f = _
  rw [L.smoothClosurePoint_geometric]
  have hg : L.integralLiftGeometricPoint D m A
      (smoothClosureScalarMap D A (Algebra.ofId κ (AlgebraicClosure κ)) (Algebra.ofId A κ))
      (L.isometryAlgebraMap D m A g) = L.integralIsometryGeometricHom D m g := by
    rw [L.integralIsometryGeometricHom_eq]
    rfl
  rw [hg]
  change f.val (L.componentClassesEquiv D m (L.integralIsometryComponentHom D m g)) = _
  exact (L.constantComponentCoordinates_value D m hm f _).symm

local instance nativeIntegralWordConstantGroup : GrpObj (AffineEtaleReduction.affine (A := κ)
    (L.geometricComponentGroup D m → κ)) := L.constantComponentGroup D m
local instance nativeIntegralWordConstantHom : IsMonHom (L.constantComponentSchemeIso D m hm).hom :=
  L.constantComponentSchemeIso_isMonHom D m hm
local instance nativeIntegralWordPiHom : IsMonHom (L.residueComponentGroupMap D m) :=
  L.residueComponentGroupMap_isMonHom D m

def evenIntegralReflection (i : ↑(L.evenResidualIndices D)) : NaiveOrthogonal.Point L.gram A :=
  L.reflectionMatrixPoint D.uniformizer i.val D.uniformizer_irreducible.ne_zero
    (L.reflectionRepresentative D i.val (Finset.mem_filter.mp i.property).1)

theorem evenIntegralReflection_component (i : ↑(L.evenResidualIndices D)) :
    L.integralIsometryComponentHom D m (L.evenIntegralReflection D i) =
      L.evenComponentGenerator D m i := by
  letI : Algebra A (AlgebraicClosure κ) := ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  change L.componentProjection D m (L.integralIsometryGeometricHom D m _) = _
  rw [L.integralIsometryGeometricHom_eq]
  exact L.reflectionComponentElement_value D m i.val (Finset.mem_filter.mp i.property).1
    A (Algebra.ofId A _) (L.reflectionRepresentative D i.val (Finset.mem_filter.mp i.property).1)

/-- The filtered ordered word contains only selected even canonical
A-reflections. No multiplication is commuted in the A-isometry group. -/
def evenIntegralWord
    (b : ULift.{u} ((i : ↑(L.evenResidualIndices D)) → Multiplicative (ZMod 2))) :
    List (NaiveOrthogonal.Point L.gram A) :=
  ((Finset.univ.filter (fun i => b.down i ≠ 1)).toList.map (L.evenIntegralReflection D))

theorem evenIntegralWord_component
    (b : ULift.{u} ((i : ↑(L.evenResidualIndices D)) → Multiplicative (ZMod 2))) :
    L.integralIsometryComponentHom D m (L.evenIntegralWord D b).prod =
      L.evenComponentSectionHom D m hm b := by
  letI := L.componentCommGroup D m hm
  rw [map_list_prod]
  change (((Finset.univ.filter (fun i => b.down i ≠ 1)).toList.map (L.evenIntegralReflection D)).map
    (L.integralIsometryComponentHom D m)).prod = _
  rw [List.map_map]
  trans ((Finset.univ.filter (fun i => b.down i ≠ 1)).toList.map
    (L.evenComponentGenerator D m)).prod
  · exact congrArg (fun h : ↑(L.evenResidualIndices D) → L.geometricComponentGroup D m =>
      ((Finset.univ.filter (fun i => b.down i ≠ 1)).toList.map h).prod)
        (funext (fun i => L.evenIntegralReflection_component D m i))
  · refine (Finset.prod_map_toList
      (Finset.univ.filter (fun i : ↑(L.evenResidualIndices D) => b.down i ≠ 1))
      (L.evenComponentGenerator D m)).trans ?_
    rw [Finset.prod_filter]
    change (∏ i : ↑(L.evenResidualIndices D), if b.down i ≠ 1 then L.evenComponentGenerator D m i else 1) =
      ∏ i : ↑(L.evenResidualIndices D), BinaryReflection.bitHom
        (L.evenComponentGenerator D m i) (L.evenComponentGenerator_mul_self D m i) (b.down i)
    apply Finset.prod_congr rfl
    intro i _
    change (if b.down i ≠ 1 then L.evenComponentGenerator D m i else 1) =
      (if b.down i = 1 then 1 else L.evenComponentGenerator D m i)
    by_cases h : b.down i = 1 <;> simp [h]

/-- Reduce each factor to kappa, then multiply the same ordered list. -/
def evenResidueWordPoint
    (b : ULift.{u} ((i : ↑(L.evenResidualIndices D)) → Multiplicative (ZMod 2))) :
    AffineEtaleReduction.affine (A := κ) κ ⟶ L.componentResidueObject D m :=
  ((L.evenIntegralWord D b).map (L.integralResiduePoint D m)).prod

theorem evenResidueWordPoint_component
    (b : ULift.{u} ((i : ↑(L.evenResidualIndices D)) → Multiplicative (ZMod 2))) :
    L.evenResidueWordPoint D m b ≫ L.residueComponentGroupMap D m =
      L.constantRationalLabelPoint D m hm (L.evenComponentSectionHom D m hm b) := by
  let f := GroupSchemeKernel.pointHom (L.residueComponentGroupMap D m) (AffineEtaleReduction.affine (A := κ) κ)
  let c : L.geometricComponentGroup D m →* (AffineEtaleReduction.affine (A := κ) κ ⟶ L.componentTargetObject D m) :=
    (GroupSchemeKernel.pointHom (L.constantComponentSchemeIso D m hm).hom _).comp
      (FiniteFunctionGroup.evaluationAffineHom (k := κ))
  have hc (x : L.geometricComponentGroup D m) : c x = L.constantRationalLabelPoint D m hm x :=
    (congrArg (fun p => p ≫ (L.constantComponentSchemeIso D m hm).hom)
      (FiniteFunctionGroup.evaluationAffineHom_value (k := κ) x)).trans
        (L.constantRationalLabelPoint_factor D m hm x)
  have hval (g : NaiveOrthogonal.Point L.gram A) :
      f (L.integralResiduePoint D m g) = c (L.integralIsometryComponentHom D m g) :=
    (L.integralResiduePoint_component D m hm g).trans (hc _).symm
  change f ((L.evenIntegralWord D b).map (L.integralResiduePoint D m)).prod = _
  rw [map_list_prod,List.map_map]
  trans ((L.evenIntegralWord D b).map
    (fun g => c (L.integralIsometryComponentHom D m g))).prod
  · exact congrArg (fun h : NaiveOrthogonal.Point L.gram A →
      (AffineEtaleReduction.affine (A := κ) κ ⟶ L.componentTargetObject D m) =>
        ((L.evenIntegralWord D b).map h).prod) (funext hval)
  · calc
      _ = c (((L.evenIntegralWord D b).map
          (L.integralIsometryComponentHom D m)).prod) := by
        simpa only [List.map_map,Function.comp_def] using
          (map_list_prod c ((L.evenIntegralWord D b).map
            (L.integralIsometryComponentHom D m))).symm
      _ = c (L.integralIsometryComponentHom D m (L.evenIntegralWord D b).prod) :=
        congrArg c (map_list_prod (L.integralIsometryComponentHom D m)
          (L.evenIntegralWord D b)).symm
      _ = c (L.evenComponentSectionHom D m hm b) :=
        congrArg c (L.evenIntegralWord_component D m hm b)
      _ = _ := hc _

end LocalDensityMass.BasedLattice
