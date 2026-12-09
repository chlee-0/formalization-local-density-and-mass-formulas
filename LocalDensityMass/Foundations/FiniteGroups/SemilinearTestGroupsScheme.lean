import LocalDensityMass.Foundations.FiniteGroups.SemilinearTestGroups
import LocalDensityMass.Foundations.AffineGeometry.Points.FixedIntegralPoints
import LocalDensityMass.Foundations.FiniteGroups.FiniteActorSchemes

/-! Whole source and target scalar point maps on all scheme tests.
Field structures, recovery groups, Pi and finite actors retained. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
namespace LocalDensityMass.BasedLattice
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
local instance semilinearTestRingCommRing : CommRing (L.geometricComponentRing D m) := by
  letI : Algebra A (AlgebraicClosure κ) := ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  exact Algebra.TensorProduct.instCommRing
local instance semilinearTestRingAlgebra : Algebra (AlgebraicClosure κ) (L.geometricComponentRing D m) :=
  L.geometricComponentRingAlgebra D m
local instance semilinearTestResidueCommRing : CommRing (L.componentResidueRing D m) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  exact Algebra.TensorProduct.instCommRing
local instance semilinearTestResidueAlgebra : Algebra κ (L.componentResidueRing D m) :=
  L.componentResidueRingAlgebra D m
variable (E : Type u) [Field E] [Algebra (AlgebraicClosure κ) E]
local instance semilinearTestKappaAlgebra : Algebra κ E :=
  ((algebraMap (AlgebraicClosure κ) E).comp (algebraMap κ (AlgebraicClosure κ))).toAlgebra
local instance semilinearTestKappaTower : IsScalarTower κ (AlgebraicClosure κ) E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
local instance semilinearTestSourceRight : Algebra E (L.geometricComponentRing D m ⊗[AlgebraicClosure κ] E) := Algebra.TensorProduct.rightAlgebra
local instance semilinearTestSourceGroup : GrpObj (L.extendedGeometricGroup D m E) := L.extendedGeometricGroupObject D m E
local instance semilinearTestFieldCommRing : CommRing (L.residueFieldAlgebra D m E) :=
  L.residueFieldCommRing D m E
local instance semilinearTestFieldRight : Algebra E (L.residueFieldAlgebra D m E) := L.residueFieldAlgebraAlgebra D m E
local instance semilinearTestFieldGroup : GrpObj (L.fieldResidueObject D m E) := L.residueFieldGroup D m E
local instance semilinearTestTargetRight : Algebra E (L.componentFieldAlgebra D m E) := L.componentFieldAlgebraAlgebra D m E
local instance semilinearTestTargetModule : Module E (L.componentFieldAlgebra D m E) := by
  letI : Algebra E (L.componentFieldAlgebra D m E) := L.componentFieldAlgebraAlgebra D m E
  exact Algebra.toModule
local instance semilinearTestTargetGroup : GrpObj (AffineEtaleReduction.affine (A := E) (L.componentFieldAlgebra D m E)) :=
  L.componentFieldGroup D m E
local instance semilinearTestClassGroup : Group (L.extendedComponentGroup D m E) := L.extendedComponentGroupStructure D m E
local instance semilinearTestClassFinite : Finite (L.extendedComponentGroup D m E) := L.extendedComponentGroup_finite D m E
local instance semilinearTestClassFintype : Fintype (L.extendedComponentGroup D m E) := Fintype.ofFinite _
local instance semilinearTestClassDecidable : DecidableEq (L.extendedComponentGroup D m E) := Classical.decEq _

local instance semilinearTestFunctionAlgebra : Algebra E (L.extendedComponentGroup D m E → E) :=
  Function.algebra (L.extendedComponentGroup D m E) E

local instance semilinearTestOwnFieldGroup : GrpObj
    (AffineEtaleReduction.affine (A := E) (L.extendedComponentGroup D m E → E)) :=
  L.functionTargetGroup D m E

local instance semilinearTestResidueGroup : GrpObj
    (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) :=
  L.componentResidueGroupObject D m

local instance semilinearTestInvariantGroup : GrpObj
    (AffineEtaleReduction.affine (A := κ) (L.invariantComponentAlgebra D m)) :=
  L.componentTargetGroup D m

local instance semilinearTestResidueTensorRight :
    Algebra E (L.componentResidueRing D m ⊗[κ] E) := Algebra.TensorProduct.rightAlgebra
local instance semilinearTestResidueTensorGroup : GrpObj
    (AffineEtaleReduction.affine (A := E) (L.componentResidueRing D m ⊗[κ] E)) :=
  GroupFiberNeighborhood.tensorGroup (A := κ) (L.componentResidueRing D m) E
local instance semilinearTestInvariantTensorRight :
    Algebra E (L.invariantComponentAlgebra D m ⊗[κ] E) := Algebra.TensorProduct.rightAlgebra
local instance semilinearTestInvariantTensorGroup : GrpObj
    (AffineEtaleReduction.affine (A := E) (L.invariantComponentAlgebra D m ⊗[κ] E)) :=
  GroupFiberNeighborhood.tensorGroup (A := κ) (L.invariantComponentAlgebra D m) E

/-- Recovered point MulEquiv on every scheme test. -/
def scalarTestSource (τ : E ≃ₐ[κ] E) (X : Over (Spec (.of E))) :
    (X ⟶ L.extendedGeometricGroup D m E) ≃*
      (ScalarFiber.shiftedTest (TensorScalarComponent.fieldIso τ) X ⟶ L.extendedGeometricGroup D m E) := by
  let e : (X ⟶ L.fieldResidueObject D m E) ≃*
      (ScalarFiber.shiftedTest (TensorScalarComponent.fieldIso τ) X ⟶ L.fieldResidueObject D m E) :=
    TensorScalarComponent.testPoints (L.componentResidueRing D m) τ X
  exact (L.residueRecoveryPoints D m E X).trans
    (e.trans
      (L.residueRecoveryPoints D m E (ScalarFiber.shiftedTest (TensorScalarComponent.fieldIso τ) X)).symm)

/-- Recovered function TARGET point MulEquiv on every scheme test. -/
def scalarTestTarget (τ : E ≃ₐ[κ] E) (X : Over (Spec (.of E))) :
    (X ⟶ AffineEtaleReduction.affine (A := E) (L.extendedComponentGroup D m E → E)) ≃*
      (ScalarFiber.shiftedTest (TensorScalarComponent.fieldIso τ) X ⟶
        AffineEtaleReduction.affine (A := E) (L.extendedComponentGroup D m E → E)) :=
  (L.functionRecoveryPoints D m E X).trans
    ((TensorScalarComponent.testPoints (L.invariantComponentAlgebra D m) τ X).trans
      (L.functionRecoveryPoints D m E (ScalarFiber.shiftedTest (TensorScalarComponent.fieldIso τ) X)).symm)

/-- Entire source scheme map, on arbitrary nonaffine tests. -/
theorem scalarTestSource_left (τ : E ≃ₐ[κ] E) (X : Over (Spec (.of E)))
    (p : X ⟶ L.extendedGeometricGroup D m E) :
    (L.scalarTestSource D m E τ X p).left =
      p.left ≫ (L.scalarSchemeIso D m E τ).hom := by
  change (TensorScalarComponent.testPoints (L.componentResidueRing D m) τ X
    (p ≫ (L.residueRecoveryIso D m E).hom)).left ≫
      (L.residueRecoveryIso D m E).inv.left = _
  rw [TensorScalarComponent.testPoints_left]
  change ((p.left ≫ (L.residueRecoveryIso D m E).hom.left) ≫
    (TensorScalarComponent.schemeIso (L.componentResidueRing D m) τ).hom) ≫
      (L.residueRecoveryIso D m E).inv.left = _
  change ((p.left ≫ (L.residueRecoveryIso D m E).hom.left) ≫
    (TensorScalarComponent.schemeIso (L.componentResidueRing D m) τ).hom) ≫
      (L.residueRecoveryIso D m E).inv.left =
    p.left ≫ ((L.residueRecoveryIso D m E).hom.left ≫
      (TensorScalarComponent.schemeIso (L.componentResidueRing D m) τ).hom ≫
        (L.residueRecoveryIso D m E).inv.left)
  exact (Category.assoc (p.left ≫ (L.residueRecoveryIso D m E).hom.left)
    (TensorScalarComponent.schemeIso (L.componentResidueRing D m) τ).hom
    (L.residueRecoveryIso D m E).inv.left).trans
      (Category.assoc p.left (L.residueRecoveryIso D m E).hom.left
        ((TensorScalarComponent.schemeIso (L.componentResidueRing D m) τ).hom ≫
          (L.residueRecoveryIso D m E).inv.left))

/-- Entire Pi TARGET scalar scheme map, through same group recovery. -/
theorem scalarTestTarget_left (τ : E ≃ₐ[κ] E) (X : Over (Spec (.of E)))
    (p : X ⟶ AffineEtaleReduction.affine (A := E) (L.extendedComponentGroup D m E → E)) :
    (L.scalarTestTarget D m E τ X p).left =
      p.left ≫ (L.functionScalarSchemeIso D m E τ).hom := by
  change (TensorScalarComponent.testPoints (L.invariantComponentAlgebra D m) τ X
    (p ≫ (L.functionRecoveryIso D m E).hom)).left ≫
      (L.functionRecoveryIso D m E).inv.left = _
  rw [TensorScalarComponent.testPoints_left]
  change ((p.left ≫ (L.functionRecoveryIso D m E).hom.left) ≫
    (TensorScalarComponent.schemeIso (L.invariantComponentAlgebra D m) τ).hom) ≫
      (L.functionRecoveryIso D m E).inv.left = _
  have h := SemilinearRecovery.conjugate_spec (L.componentRecovery D m E)
    (TensorScalarComponent.ringEquiv (L.invariantComponentAlgebra D m) τ)
  change (L.functionRecoveryIso D m E).hom.left ≫
    (TensorScalarComponent.schemeIso (L.invariantComponentAlgebra D m) τ).hom ≫
      (L.functionRecoveryIso D m E).inv.left =
    (L.functionScalarSchemeIso D m E τ).hom at h
  simpa only [Category.assoc] using congrArg (fun g => p.left ≫ g) h

/-- Both base-field projections retain the test twist on points. -/
theorem scalarTestSource_projection (τ : E ≃ₐ[κ] E) (X : Over (Spec (.of E)))
    (p : X ⟶ L.extendedGeometricGroup D m E) :
    (L.scalarTestSource D m E τ X p).left ≫ (L.extendedGeometricGroup D m E).hom =
      X.hom ≫ (TensorScalarComponent.fieldIso τ).hom :=
  (L.scalarTestSource D m E τ X p).w

theorem scalarTestTarget_projection (τ : E ≃ₐ[κ] E) (X : Over (Spec (.of E)))
    (p : X ⟶ AffineEtaleReduction.affine (A := E) (L.extendedComponentGroup D m E → E)) :
    (L.scalarTestTarget D m E τ X p).left ≫
      (AffineEtaleReduction.affine (A := E) (L.extendedComponentGroup D m E → E)).hom =
      X.hom ≫ (TensorScalarComponent.fieldIso τ).hom :=
  (L.scalarTestTarget D m E τ X p).w

/-- Full all-test group point square, retaining same Pi map. -/
theorem scalarTest_pi (τ : E ≃ₐ[κ] E) (X : Over (Spec (.of E)))
    (p : X ⟶ L.extendedGeometricGroup D m E) :
    L.scalarTestTarget D m E τ X (p ≫ L.functionGroupMap D m E) =
      L.scalarTestSource D m E τ X p ≫ L.functionGroupMap D m E := by
  apply Over.OverMorphism.ext
  rw [scalarTestTarget_left]
  change (p.left ≫ (L.functionGroupMap D m E).left) ≫
      (L.functionScalarSchemeIso D m E τ).hom =
    (L.scalarTestSource D m E τ X p).left ≫ (L.functionGroupMap D m E).left
  rw [scalarTestSource_left]
  simp only [Category.assoc]
  rw [← functionGroupMap_scalar]
  exact (Category.assoc p.left _ _).symm

/-- Whole target test point equals same inverse finite actor after the explicit coefficient twist. -/
theorem scalarTestTarget_finiteActor (τ : E ≃ₐ[κ] E) (X : Over (Spec (.of E)))
    (p : X ⟶ AffineEtaleReduction.affine (A := E) (L.extendedComponentGroup D m E → E)) :
    (L.scalarTestTarget D m E τ X p).left =
      p.left ≫ Spec.map (CommRingCat.ofHom (FiniteFunctionGroup.coefficientTwist
        (C := L.extendedComponentGroup D m E) τ.toRingEquiv).toRingHom) ≫
      (L.finiteActorIso D m E (L.finiteRestriction D m E τ.symm)).hom.left := by
  rw [scalarTestTarget_left]
  change _ ≫ Spec.map (CommRingCat.ofHom (L.functionScalarRingEquiv D m E τ).toRingHom) = _
  rw [functionScalarRingEquiv_finiteActor]
  change _ ≫ Spec.map (CommRingCat.ofHom ((FiniteFunctionGroup.coefficientTwist
    (C := L.extendedComponentGroup D m E) τ.toRingEquiv).toRingHom.comp
      (L.finiteActorAlgebra D m E (L.finiteRestriction D m E τ.symm)).toRingHom)) = _
  rw [CommRingCat.ofHom_comp, Spec.map_comp]
  rfl

/-- All-test source naturality retains the full input morphism. -/
theorem scalarTestSource_natural (τ : E ≃ₐ[κ] E) {X Y : Over (Spec (.of E))}
    (q : X ⟶ Y) (p : Y ⟶ L.extendedGeometricGroup D m E) :
    L.scalarTestSource D m E τ X (q ≫ p) =
      ScalarFiber.shiftedTestMap (TensorScalarComponent.fieldIso τ) q ≫ L.scalarTestSource D m E τ Y p := by
  apply Over.OverMorphism.ext
  rw [scalarTestSource_left]
  change (q.left ≫ p.left) ≫ (L.scalarSchemeIso D m E τ).hom =
    q.left ≫ (L.scalarTestSource D m E τ Y p).left
  rw [scalarTestSource_left, Category.assoc]

theorem scalarTestTarget_natural (τ : E ≃ₐ[κ] E) {X Y : Over (Spec (.of E))}
    (q : X ⟶ Y) (p : Y ⟶ AffineEtaleReduction.affine (A := E) (L.extendedComponentGroup D m E → E)) :
    L.scalarTestTarget D m E τ X (q ≫ p) =
      ScalarFiber.shiftedTestMap (TensorScalarComponent.fieldIso τ) q ≫ L.scalarTestTarget D m E τ Y p := by
  apply Over.OverMorphism.ext
  rw [scalarTestTarget_left]
  change (q.left ≫ p.left) ≫ (L.functionScalarSchemeIso D m E τ).hom =
    q.left ≫ (L.scalarTestTarget D m E τ Y p).left
  rw [scalarTestTarget_left, Category.assoc]
/-- Removing the terminal test twist recovers same scalar points. -/
theorem scalarTestSource_terminal (τ : E ≃ₐ[κ] E)
    (p : ComponentPointGroup.Points (L.extendedGeometricGroup D m E)) :
    (ScalarFiber.preIsoPoints (L.extendedGeometricGroup D m E)
      (ScalarFiber.terminalShiftIso (TensorScalarComponent.fieldIso τ)))
        (L.scalarTestSource D m E τ (𝟙_ _) p) = L.scalarPoints D m E τ p := by
  apply Over.OverMorphism.ext
  change (TensorScalarComponent.fieldIso τ).inv ≫ (L.scalarTestSource D m E τ (𝟙_ _) p).left = _
  rw [scalarTestSource_left, scalarPoints_left]

/-- Genuine target scalar point MulEquiv, using the canonical terminal test isomorphism. -/
def scalarTargetPoints (τ : E ≃ₐ[κ] E) :
    ComponentPointGroup.Points (AffineEtaleReduction.affine (A := E) (L.extendedComponentGroup D m E → E)) ≃*
      ComponentPointGroup.Points (AffineEtaleReduction.affine (A := E) (L.extendedComponentGroup D m E → E)) :=
  (L.scalarTestTarget D m E τ (𝟙_ _)).trans
    (ScalarFiber.preIsoPoints _ (ScalarFiber.terminalShiftIso (TensorScalarComponent.fieldIso τ)))

theorem scalarTargetPoints_left (τ : E ≃ₐ[κ] E)
    (p : ComponentPointGroup.Points (AffineEtaleReduction.affine (A := E) (L.extendedComponentGroup D m E → E))) :
    (L.scalarTargetPoints D m E τ p).left =
      (TensorScalarComponent.fieldIso τ).inv ≫ p.left ≫ (L.functionScalarSchemeIso D m E τ).hom := by
  change (TensorScalarComponent.fieldIso τ).inv ≫ (L.scalarTestTarget D m E τ (𝟙_ _) p).left = _
  rw [scalarTestTarget_left]

/-- Same complete source-target scalar point square on the terminal test. -/
theorem scalarTargetPoints_pi (τ : E ≃ₐ[κ] E)
    (p : ComponentPointGroup.Points (L.extendedGeometricGroup D m E)) :
    L.scalarTargetPoints D m E τ (p ≫ L.functionGroupMap D m E) =
      L.scalarPoints D m E τ p ≫ L.functionGroupMap D m E := by
  apply Over.OverMorphism.ext
  rw [scalarTargetPoints_left]
  change (TensorScalarComponent.fieldIso τ).inv ≫ (p.left ≫ (L.functionGroupMap D m E).left) ≫
      (L.functionScalarSchemeIso D m E τ).hom =
    (L.scalarPoints D m E τ p).left ≫ (L.functionGroupMap D m E).left
  rw [scalarPoints_left]
  simp only [Category.assoc]
  rw [← functionGroupMap_scalar]

/-- Every point retains all Pi values at the same scalar class label. -/
theorem scheme_scalarTargetPoints_pi (τ : E ≃ₐ[κ] E)
    (p : ComponentPointGroup.Points (L.extendedGeometricGroup D m E))
    (f : L.extendedComponentGroup D m E → E) :
    ComponentAffine.fieldPointCoordinates
      (L.scalarTargetPoints D m E τ (p ≫ L.functionGroupMap D m E)) f =
    f (L.scalarClassMulEquiv D m E τ (ComponentPointGroup.projection _ p)) := by
  rw [scalarTargetPoints_pi, functionGroupMap_point]
  rw [scalarClassMulEquiv_projection]
  rfl

section Reflections
variable [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
/-- Same entire canonical reflected target point is fixed by the scalar point MulEquiv. -/
theorem scalarTargetPoints_reflection (τ : E ≃ₐ[κ] E) (j : ℕ) (hj : j ∈ L.residualIndices D) :
    letI : Algebra A (AlgebraicClosure κ) := ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    let p := L.extendedGeometricPointMap D m E (L.reflectionGeometricGroupPoint D m j A
      (Algebra.ofId A _) (L.reflectionRepresentative D j hj))
    L.scalarTargetPoints D m E τ (p ≫ L.functionGroupMap D m E) =
      p ≫ L.functionGroupMap D m E := by
  letI : Algebra A (AlgebraicClosure κ) := ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  dsimp only
  rw [scalarTargetPoints_pi, scalarPoints_reflection]
end Reflections
end LocalDensityMass.BasedLattice
