import LocalDensityMass.Foundations.FiniteGroups.SemilinearFieldTestTowers
import LocalDensityMass.Foundations.FiniteGroups.SemilinearTestGroupsScheme

/-! Source/target all-test field restriction and three-field
coherence, retaining full scalar squares, Pi and reflections. -/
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
local instance fieldTestRingCommRing : CommRing (L.geometricComponentRing D m) := by
  letI : Algebra A (AlgebraicClosure κ) := ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  exact Algebra.TensorProduct.instCommRing
local instance fieldTestRingAlgebra : Algebra (AlgebraicClosure κ) (L.geometricComponentRing D m) :=
  L.geometricComponentRingAlgebra D m
local instance fieldTestResidueCommRing : CommRing (L.componentResidueRing D m) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  exact Algebra.TensorProduct.instCommRing
local instance fieldTestResidueAlgebra : Algebra κ (L.componentResidueRing D m) :=
  L.componentResidueRingAlgebra D m
variable (K : Type u) [Field K] [Algebra (AlgebraicClosure κ) K]
local instance fieldTestKKappaAlgebra : Algebra κ K :=
  ((algebraMap (AlgebraicClosure κ) K).comp (algebraMap κ (AlgebraicClosure κ))).toAlgebra
local instance fieldTestKKappaTower : IsScalarTower κ (AlgebraicClosure κ) K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
local instance fieldTestKSourceRight : Algebra K (L.geometricComponentRing D m ⊗[AlgebraicClosure κ] K) := Algebra.TensorProduct.rightAlgebra
local instance fieldTestKSourceGroup : GrpObj (L.extendedGeometricGroup D m K) := L.extendedGeometricGroupObject D m K
local instance fieldTestKFieldCommRing : CommRing (L.residueFieldAlgebra D m K) :=
  L.residueFieldCommRing D m K
local instance fieldTestKFieldRight : Algebra K (L.residueFieldAlgebra D m K) := L.residueFieldAlgebraAlgebra D m K
local instance fieldTestKFieldGroup : GrpObj (L.fieldResidueObject D m K) := L.residueFieldGroup D m K
local instance fieldTestKTargetRight : Algebra K (L.componentFieldAlgebra D m K) := L.componentFieldAlgebraAlgebra D m K
local instance fieldTestKTargetModule : Module K (L.componentFieldAlgebra D m K) := by
  letI : Algebra K (L.componentFieldAlgebra D m K) := L.componentFieldAlgebraAlgebra D m K
  exact Algebra.toModule
local instance fieldTestKTargetGroup : GrpObj (AffineEtaleReduction.affine (A := K) (L.componentFieldAlgebra D m K)) :=
  L.componentFieldGroup D m K
local instance fieldTestKClassGroup : Group (L.extendedComponentGroup D m K) := L.extendedComponentGroupStructure D m K
local instance fieldTestKClassFinite : Finite (L.extendedComponentGroup D m K) := L.extendedComponentGroup_finite D m K
local instance fieldTestKClassFintype : Fintype (L.extendedComponentGroup D m K) := Fintype.ofFinite _
local instance fieldTestKClassDecidable : DecidableEq (L.extendedComponentGroup D m K) := Classical.decEq _

local instance fieldTestKFunctionAlgebra : Algebra K (L.extendedComponentGroup D m K → K) :=
  Function.algebra (L.extendedComponentGroup D m K) K

local instance fieldTestKOwnFieldGroup : GrpObj
    (AffineEtaleReduction.affine (A := K) (L.extendedComponentGroup D m K → K)) :=
  L.functionTargetGroup D m K

local instance fieldTestKResidueGroup : GrpObj
    (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) :=
  L.componentResidueGroupObject D m

variable (E : Type u) [Field E] [Algebra (AlgebraicClosure κ) E]
  [Algebra K E] [IsScalarTower (AlgebraicClosure κ) K E]
local instance fieldTestEKappaAlgebra : Algebra κ E :=
  ((algebraMap (AlgebraicClosure κ) E).comp (algebraMap κ (AlgebraicClosure κ))).toAlgebra
local instance fieldTestEKappaTower : IsScalarTower κ (AlgebraicClosure κ) E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
local instance fieldTestESourceRight : Algebra E (L.geometricComponentRing D m ⊗[AlgebraicClosure κ] E) := Algebra.TensorProduct.rightAlgebra
local instance fieldTestESourceGroup : GrpObj (L.extendedGeometricGroup D m E) := L.extendedGeometricGroupObject D m E
local instance fieldTestEFieldCommRing : CommRing (L.residueFieldAlgebra D m E) :=
  L.residueFieldCommRing D m E
local instance fieldTestEFieldRight : Algebra E (L.residueFieldAlgebra D m E) := L.residueFieldAlgebraAlgebra D m E
local instance fieldTestEFieldGroup : GrpObj (L.fieldResidueObject D m E) := L.residueFieldGroup D m E
local instance fieldTestETargetRight : Algebra E (L.componentFieldAlgebra D m E) := L.componentFieldAlgebraAlgebra D m E
local instance fieldTestETargetModule : Module E (L.componentFieldAlgebra D m E) := by
  letI : Algebra E (L.componentFieldAlgebra D m E) := L.componentFieldAlgebraAlgebra D m E
  exact Algebra.toModule
local instance fieldTestETargetGroup : GrpObj (AffineEtaleReduction.affine (A := E) (L.componentFieldAlgebra D m E)) :=
  L.componentFieldGroup D m E
local instance fieldTestEClassGroup : Group (L.extendedComponentGroup D m E) := L.extendedComponentGroupStructure D m E
local instance fieldTestEClassFinite : Finite (L.extendedComponentGroup D m E) := L.extendedComponentGroup_finite D m E
local instance fieldTestEClassFintype : Fintype (L.extendedComponentGroup D m E) := Fintype.ofFinite _
local instance fieldTestEClassDecidable : DecidableEq (L.extendedComponentGroup D m E) := Classical.decEq _

local instance fieldTestEFunctionAlgebra : Algebra E (L.extendedComponentGroup D m E → E) :=
  Function.algebra (L.extendedComponentGroup D m E) E

local instance fieldTestEOwnFieldGroup : GrpObj
    (AffineEtaleReduction.affine (A := E) (L.extendedComponentGroup D m E → E)) :=
  L.functionTargetGroup D m E

local instance fieldTestEResidueGroup : GrpObj
    (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) :=
  L.componentResidueGroupObject D m

local instance fieldTestKETower : IsScalarTower κ K E :=
  IsScalarTower.of_algebraMap_eq (fun a => by
    change algebraMap (AlgebraicClosure κ) E (algebraMap κ (AlgebraicClosure κ) a) =
      algebraMap K E (algebraMap (AlgebraicClosure κ) K (algebraMap κ (AlgebraicClosure κ) a))
    exact IsScalarTower.algebraMap_apply (AlgebraicClosure κ) K E _)
local instance fieldTestKFieldModule : Module K (L.residueFieldAlgebra D m K) := by
  letI : Algebra K (L.residueFieldAlgebra D m K) := L.residueFieldAlgebraAlgebra D m K
  exact Algebra.toModule
local instance fieldTestKGeoModule : Module K (L.geometricComponentRing D m ⊗[AlgebraicClosure κ] K) := by
  letI : Algebra K (L.geometricComponentRing D m ⊗[AlgebraicClosure κ] K) := Algebra.TensorProduct.rightAlgebra
  exact Algebra.toModule
local instance fieldTestIteratedFunctionRight : Algebra E
    ((L.extendedComponentGroup D m K → K) ⊗[K] E) := Algebra.TensorProduct.rightAlgebra
local instance fieldTestIteratedSourceRight : Algebra E
    ((L.geometricComponentRing D m ⊗[AlgebraicClosure κ] K) ⊗[K] E) := Algebra.TensorProduct.rightAlgebra

local instance fieldTestRingGroup : GrpObj
    (AffineEtaleReduction.affine (A := AlgebraicClosure κ) (L.geometricComponentRing D m)) := by
  letI : Algebra A (AlgebraicClosure κ) := ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  exact GroupFiberNeighborhood.tensorGroup (A := A) (L.geometricDilatationStage D m).carrier (AlgebraicClosure κ)
local instance fieldTestGeometricGroup : GrpObj (L.geometricModelGroup D m) :=
  L.geometricGroupObject D m

local instance fieldTestIteratedFunctionGroup : GrpObj (AffineEtaleReduction.affine (A := E)
    ((L.extendedComponentGroup D m K → K) ⊗[K] E)) :=
  GroupFiberNeighborhood.tensorGroup (A := K) (L.extendedComponentGroup D m K → K) E

/-- TARGET restriction MulEquiv on every scheme test. -/
def intermediateTargetTestPoints (X : Over (Spec (.of E))) :
    (X ⟶ AffineEtaleReduction.affine (A := E) (L.extendedComponentGroup D m E → E)) ≃*
      (FieldTestTower.restrictTest X ⟶ AffineEtaleReduction.affine (A := K) (L.extendedComponentGroup D m K → K)) :=
  (L.functionTowerPoints D m K E X).trans
    (ComponentFieldGroup.tensorPoints (A := K) (L.extendedComponentGroup D m K → K) E X)

/-- Complete function scalar inclusion identifies target restriction. -/
theorem intermediateTargetTestPoints_left (X : Over (Spec (.of E)))
    (p : X ⟶ AffineEtaleReduction.affine (A := E) (L.extendedComponentGroup D m E → E)) :
    (L.intermediateTargetTestPoints D m K E X p).left =
      p.left ≫ Spec.map (CommRingCat.ofHom (L.functionScalarInclusion D m K E)) := by
  change (ComponentFieldGroup.tensorPoints (A := K) (L.extendedComponentGroup D m K → K) E X
    (p ≫ (L.functionTowerIso D m K E).hom)).left = _
  rw [ComponentFieldGroup.tensorPoints_left]
  change (p.left ≫ Spec.map (CommRingCat.ofHom (L.functionTowerEquiv D m K E).toAlgHom.toRingHom)) ≫
    Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) = _
  rw [Category.assoc, ← Spec.map_comp]
  rfl

/-- Whole scalar/restriction square, for every test. -/
theorem scalarTestSource_restriction (σ : K ≃ₐ[κ] K) (τ : E ≃ₐ[κ] E)
    (h : ∀ a, τ (algebraMap K E a) = algebraMap K E (σ a)) (X : Over (Spec (.of E)))
    (p : X ⟶ L.extendedGeometricGroup D m E) :
    L.intermediateTestPoints D m K E (ScalarFiber.shiftedTest (TensorScalarComponent.fieldIso τ) X)
      (L.scalarTestSource D m E τ X p) =
    ScalarFiber.preIsoPoints (L.extendedGeometricGroup D m K) (FieldTestTower.restrictionTwistIso σ τ h X)
      (L.scalarTestSource D m K σ (FieldTestTower.restrictTest X)
        (L.intermediateTestPoints D m K E X p)) :=
  FieldTestTower.points_square (L.extendedGeometricGroup D m K) (L.extendedGeometricGroup D m E) σ τ h
    (L.intermediateTestPoints D m K E)
    (L.scalarTestSource D m K σ) (L.scalarTestSource D m E τ)
    (Spec.map (CommRingCat.ofHom (L.geometricScalarInclusion D m K E)))
    (L.scalarSchemeIso D m K σ).hom (L.scalarSchemeIso D m E τ).hom
    (L.intermediateTestPoints_left D m K E)
    (L.scalarTestSource_left D m K σ) (L.scalarTestSource_left D m E τ)
    (L.geometricScalarInclusion_spec D m K E σ τ h) X p

/-- Entire retained group point MulEquiv families form the scalar tower square. -/
theorem scalarTestSource_restriction_equiv (σ : K ≃ₐ[κ] K) (τ : E ≃ₐ[κ] E)
    (h : ∀ a, τ (algebraMap K E a) = algebraMap K E (σ a)) (X : Over (Spec (.of E))) :
    (L.scalarTestSource D m E τ X).trans
      (L.intermediateTestPoints D m K E (ScalarFiber.shiftedTest (TensorScalarComponent.fieldIso τ) X)) =
    (L.intermediateTestPoints D m K E X).trans
      ((L.scalarTestSource D m K σ (FieldTestTower.restrictTest X)).trans
        (ScalarFiber.preIsoPoints (L.extendedGeometricGroup D m K) (FieldTestTower.restrictionTwistIso σ τ h X))) :=
  FieldTestTower.equiv_square (L.extendedGeometricGroup D m K) (L.extendedGeometricGroup D m E) σ τ h
    (L.intermediateTestPoints D m K E)
    (L.scalarTestSource D m K σ) (L.scalarTestSource D m E τ)
    (Spec.map (CommRingCat.ofHom (L.geometricScalarInclusion D m K E)))
    (L.scalarSchemeIso D m K σ).hom (L.scalarSchemeIso D m E τ).hom
    (L.intermediateTestPoints_left D m K E)
    (L.scalarTestSource_left D m K σ) (L.scalarTestSource_left D m E τ)
    (L.geometricScalarInclusion_spec D m K E σ τ h) X

/-- Inverse scalar restriction uses derived ordinary inverse field compatibility. -/
theorem scalarTestSource_restriction_inverse (σ : K ≃ₐ[κ] K) (τ : E ≃ₐ[κ] E)
    (h : ∀ a, τ (algebraMap K E a) = algebraMap K E (σ a)) (X : Over (Spec (.of E)))
    (p : X ⟶ L.extendedGeometricGroup D m E) :
    L.intermediateTestPoints D m K E (ScalarFiber.shiftedTest (TensorScalarComponent.fieldIso τ.symm) X)
      (L.scalarTestSource D m E τ.symm X p) =
    ScalarFiber.preIsoPoints (L.extendedGeometricGroup D m K)
      (FieldTestTower.restrictionTwistIso σ.symm τ.symm (SemilinearTower.inverse_compatible σ τ h) X)
      (L.scalarTestSource D m K σ.symm (FieldTestTower.restrictTest X)
        (L.intermediateTestPoints D m K E X p)) :=
  L.scalarTestSource_restriction D m K E σ.symm τ.symm
    (SemilinearTower.inverse_compatible σ τ h) X p

/-- Whole target scalar/restriction square, for every test. -/
theorem scalarTestTarget_restriction (σ : K ≃ₐ[κ] K) (τ : E ≃ₐ[κ] E)
    (h : ∀ a, τ (algebraMap K E a) = algebraMap K E (σ a)) (X : Over (Spec (.of E)))
    (p : X ⟶ AffineEtaleReduction.affine (A := E) (L.extendedComponentGroup D m E → E)) :
    L.intermediateTargetTestPoints D m K E (ScalarFiber.shiftedTest (TensorScalarComponent.fieldIso τ) X)
      (L.scalarTestTarget D m E τ X p) =
    ScalarFiber.preIsoPoints (AffineEtaleReduction.affine (A := K) (L.extendedComponentGroup D m K → K)) (FieldTestTower.restrictionTwistIso σ τ h X)
      (L.scalarTestTarget D m K σ (FieldTestTower.restrictTest X)
        (L.intermediateTargetTestPoints D m K E X p)) :=
  FieldTestTower.points_square (AffineEtaleReduction.affine (A := K) (L.extendedComponentGroup D m K → K)) (AffineEtaleReduction.affine (A := E) (L.extendedComponentGroup D m E → E)) σ τ h
    (L.intermediateTargetTestPoints D m K E)
    (L.scalarTestTarget D m K σ) (L.scalarTestTarget D m E τ)
    (Spec.map (CommRingCat.ofHom (L.functionScalarInclusion D m K E)))
    (L.functionScalarSchemeIso D m K σ).hom (L.functionScalarSchemeIso D m E τ).hom
    (L.intermediateTargetTestPoints_left D m K E)
    (L.scalarTestTarget_left D m K σ) (L.scalarTestTarget_left D m E τ)
    (L.functionScalarInclusion_spec D m K E σ τ h) X p

/-- Entire retained target group point MulEquiv families form the scalar tower square. -/
theorem scalarTestTarget_restriction_equiv (σ : K ≃ₐ[κ] K) (τ : E ≃ₐ[κ] E)
    (h : ∀ a, τ (algebraMap K E a) = algebraMap K E (σ a)) (X : Over (Spec (.of E))) :
    (L.scalarTestTarget D m E τ X).trans
      (L.intermediateTargetTestPoints D m K E (ScalarFiber.shiftedTest (TensorScalarComponent.fieldIso τ) X)) =
    (L.intermediateTargetTestPoints D m K E X).trans
      ((L.scalarTestTarget D m K σ (FieldTestTower.restrictTest X)).trans
        (ScalarFiber.preIsoPoints (AffineEtaleReduction.affine (A := K) (L.extendedComponentGroup D m K → K)) (FieldTestTower.restrictionTwistIso σ τ h X))) :=
  FieldTestTower.equiv_square (AffineEtaleReduction.affine (A := K) (L.extendedComponentGroup D m K → K)) (AffineEtaleReduction.affine (A := E) (L.extendedComponentGroup D m E → E)) σ τ h
    (L.intermediateTargetTestPoints D m K E)
    (L.scalarTestTarget D m K σ) (L.scalarTestTarget D m E τ)
    (Spec.map (CommRingCat.ofHom (L.functionScalarInclusion D m K E)))
    (L.functionScalarSchemeIso D m K σ).hom (L.functionScalarSchemeIso D m E τ).hom
    (L.intermediateTargetTestPoints_left D m K E)
    (L.scalarTestTarget_left D m K σ) (L.scalarTestTarget_left D m E τ)
    (L.functionScalarInclusion_spec D m K E σ τ h) X

/-- Inverse scalar restriction uses derived ordinary inverse field compatibility. -/
theorem scalarTestTarget_restriction_inverse (σ : K ≃ₐ[κ] K) (τ : E ≃ₐ[κ] E)
    (h : ∀ a, τ (algebraMap K E a) = algebraMap K E (σ a)) (X : Over (Spec (.of E)))
    (p : X ⟶ AffineEtaleReduction.affine (A := E) (L.extendedComponentGroup D m E → E)) :
    L.intermediateTargetTestPoints D m K E (ScalarFiber.shiftedTest (TensorScalarComponent.fieldIso τ.symm) X)
      (L.scalarTestTarget D m E τ.symm X p) =
    ScalarFiber.preIsoPoints (AffineEtaleReduction.affine (A := K) (L.extendedComponentGroup D m K → K))
      (FieldTestTower.restrictionTwistIso σ.symm τ.symm (SemilinearTower.inverse_compatible σ τ h) X)
      (L.scalarTestTarget D m K σ.symm (FieldTestTower.restrictTest X)
        (L.intermediateTargetTestPoints D m K E X p)) :=
  L.scalarTestTarget_restriction D m K E σ.symm τ.symm
    (SemilinearTower.inverse_compatible σ τ h) X p

/-- Whole Pi point maps commute with source and TARGET restriction. -/
theorem intermediateTestPoints_pi (X : Over (Spec (.of E)))
    (p : X ⟶ L.extendedGeometricGroup D m E) :
    L.intermediateTargetTestPoints D m K E X (p ≫ L.functionGroupMap D m E) =
      L.intermediateTestPoints D m K E X p ≫ L.functionGroupMap D m K := by
  apply Over.OverMorphism.ext
  rw [intermediateTargetTestPoints_left]
  change (p.left ≫ (L.functionGroupMap D m E).left) ≫ _ =
    (L.intermediateTestPoints D m K E X p).left ≫ (L.functionGroupMap D m K).left
  rw [intermediateTestPoints_left, Category.assoc]
  have hs : (L.functionGroupMap D m E).left ≫
      Spec.map (CommRingCat.ofHom (L.functionScalarInclusion D m K E)) =
      Spec.map (CommRingCat.ofHom (L.geometricScalarInclusion D m K E)) ≫
        (L.functionGroupMap D m K).left := by
    change Spec.map (CommRingCat.ofHom (L.functionCoordinateMap D m E).toRingHom) ≫ _ =
      _ ≫ Spec.map (CommRingCat.ofHom (L.functionCoordinateMap D m K).toRingHom)
    rw [← Spec.map_comp, ← Spec.map_comp]
    exact congrArg (fun f => Spec.map (CommRingCat.ofHom f))
      (L.scalarInclusion_comparison D m K E).symm
  rw [hs, Category.assoc]

/-- Finite actor/whole coefficient twist retained after field restriction. -/
theorem scalarTestTarget_restriction_finiteActor (σ : K ≃ₐ[κ] K) (τ : E ≃ₐ[κ] E)
    (h : ∀ a, τ (algebraMap K E a) = algebraMap K E (σ a)) (X : Over (Spec (.of E)))
    (p : X ⟶ AffineEtaleReduction.affine (A := E) (L.extendedComponentGroup D m E → E)) :
    (L.intermediateTargetTestPoints D m K E
      (ScalarFiber.shiftedTest (TensorScalarComponent.fieldIso τ) X)
      (L.scalarTestTarget D m E τ X p)).left =
    p.left ≫ Spec.map (CommRingCat.ofHom (L.functionScalarInclusion D m K E)) ≫
      Spec.map (CommRingCat.ofHom (FiniteFunctionGroup.coefficientTwist
        (C := L.extendedComponentGroup D m K) σ.toRingEquiv).toRingHom) ≫
      (L.finiteActorIso D m K (L.finiteRestriction D m K σ.symm)).hom.left := by
  let q : FieldTestTower.restrictTest X ⟶
      AffineEtaleReduction.affine (A := K) (L.extendedComponentGroup D m K → K) :=
    L.intermediateTargetTestPoints D m K E X p
  let r := L.scalarTestTarget D m K σ (FieldTestTower.restrictTest X) q
  let i := Spec.map (CommRingCat.ofHom (L.functionScalarInclusion D m K E))
  let t := Spec.map (CommRingCat.ofHom (FiniteFunctionGroup.coefficientTwist
    (C := L.extendedComponentGroup D m K) σ.toRingEquiv).toRingHom)
  let a := (L.finiteActorIso D m K (L.finiteRestriction D m K σ.symm)).hom.left
  have h0 := congrArg (fun z => z.left) (L.scalarTestTarget_restriction D m K E σ τ h X p)
  change _ = 𝟙 X.left ≫ r.left at h0
  have h1 := L.scalarTestTarget_finiteActor D m K σ (FieldTestTower.restrictTest X) q
  have h2 := congrArg (fun g => g ≫ t ≫ a) (L.intermediateTargetTestPoints_left D m K E X p)
  exact h0.trans ((Category.id_comp r.left).trans
    (h1.trans (h2.trans (Category.assoc p.left i (t ≫ a)))))

/-- Complete scalar/restriction Pi square on every scheme test. -/
theorem scalarTest_restriction_pi (σ : K ≃ₐ[κ] K) (τ : E ≃ₐ[κ] E)
    (h : ∀ a, τ (algebraMap K E a) = algebraMap K E (σ a)) (X : Over (Spec (.of E)))
    (p : X ⟶ L.extendedGeometricGroup D m E) :
    L.intermediateTargetTestPoints D m K E
      (ScalarFiber.shiftedTest (TensorScalarComponent.fieldIso τ) X)
      (L.scalarTestTarget D m E τ X (p ≫ L.functionGroupMap D m E)) =
    ScalarFiber.preIsoPoints (AffineEtaleReduction.affine (A := K) (L.extendedComponentGroup D m K → K))
      (FieldTestTower.restrictionTwistIso σ τ h X)
      (L.scalarTestSource D m K σ (FieldTestTower.restrictTest X)
        (L.intermediateTestPoints D m K E X p) ≫ L.functionGroupMap D m K) := by
  let e := ScalarFiber.preIsoPoints
    (AffineEtaleReduction.affine (A := K) (L.extendedComponentGroup D m K → K))
    (FieldTestTower.restrictionTwistIso σ τ h X)
  let q : FieldTestTower.restrictTest X ⟶ L.extendedGeometricGroup D m K :=
    L.intermediateTestPoints D m K E X p
  have h0 := L.scalarTestTarget_restriction D m K E σ τ h X
    (p ≫ L.functionGroupMap D m E)
  have h1 := congrArg
    (fun z => e (L.scalarTestTarget D m K σ (FieldTestTower.restrictTest X) z))
    (L.intermediateTestPoints_pi D m K E X p)
  have h2 := congrArg (fun z => e z)
    (L.scalarTest_pi D m K σ (FieldTestTower.restrictTest X) q)
  exact h0.trans (h1.trans h2)

section ThreeFields
variable (T : Type u) [Field T] [Algebra (AlgebraicClosure κ) T] [Algebra K T] [Algebra E T]
  [IsScalarTower (AlgebraicClosure κ) K T] [IsScalarTower (AlgebraicClosure κ) E T] [IsScalarTower K E T]
local instance fieldTestTKappaAlgebra : Algebra κ T :=
  ((algebraMap (AlgebraicClosure κ) T).comp (algebraMap κ (AlgebraicClosure κ))).toAlgebra
local instance fieldTestTKappaTower : IsScalarTower κ (AlgebraicClosure κ) T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
local instance fieldTestTSourceRight : Algebra T (L.geometricComponentRing D m ⊗[AlgebraicClosure κ] T) := Algebra.TensorProduct.rightAlgebra
local instance fieldTestTSourceGroup : GrpObj (L.extendedGeometricGroup D m T) := L.extendedGeometricGroupObject D m T
local instance fieldTestTFieldCommRing : CommRing (L.residueFieldAlgebra D m T) :=
  L.residueFieldCommRing D m T
local instance fieldTestTFieldRight : Algebra T (L.residueFieldAlgebra D m T) := L.residueFieldAlgebraAlgebra D m T
local instance fieldTestTFieldGroup : GrpObj (L.fieldResidueObject D m T) := L.residueFieldGroup D m T
local instance fieldTestTTargetRight : Algebra T (L.componentFieldAlgebra D m T) := L.componentFieldAlgebraAlgebra D m T
local instance fieldTestTTargetModule : Module T (L.componentFieldAlgebra D m T) := by
  letI : Algebra T (L.componentFieldAlgebra D m T) := L.componentFieldAlgebraAlgebra D m T
  exact Algebra.toModule
local instance fieldTestTTargetGroup : GrpObj (AffineEtaleReduction.affine (A := T) (L.componentFieldAlgebra D m T)) :=
  L.componentFieldGroup D m T
local instance fieldTestTClassGroup : Group (L.extendedComponentGroup D m T) := L.extendedComponentGroupStructure D m T
local instance fieldTestTClassFinite : Finite (L.extendedComponentGroup D m T) := L.extendedComponentGroup_finite D m T
local instance fieldTestTClassFintype : Fintype (L.extendedComponentGroup D m T) := Fintype.ofFinite _
local instance fieldTestTClassDecidable : DecidableEq (L.extendedComponentGroup D m T) := Classical.decEq _

local instance fieldTestTFunctionAlgebra : Algebra T (L.extendedComponentGroup D m T → T) :=
  Function.algebra (L.extendedComponentGroup D m T) T

local instance fieldTestTOwnFieldGroup : GrpObj
    (AffineEtaleReduction.affine (A := T) (L.extendedComponentGroup D m T → T)) :=
  L.functionTargetGroup D m T

local instance fieldTestTResidueGroup : GrpObj
    (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) :=
  L.componentResidueGroupObject D m

local instance fieldTestKTTower : IsScalarTower κ K T :=
  IsScalarTower.of_algebraMap_eq (fun a => by
    change algebraMap (AlgebraicClosure κ) T (algebraMap κ (AlgebraicClosure κ) a) =
      algebraMap K T (algebraMap (AlgebraicClosure κ) K (algebraMap κ (AlgebraicClosure κ) a))
    exact IsScalarTower.algebraMap_apply (AlgebraicClosure κ) K T _)
local instance fieldTestETTower : IsScalarTower κ E T :=
  IsScalarTower.of_algebraMap_eq (fun a => by
    change algebraMap (AlgebraicClosure κ) T (algebraMap κ (AlgebraicClosure κ) a) =
      algebraMap E T (algebraMap (AlgebraicClosure κ) E (algebraMap κ (AlgebraicClosure κ) a))
    exact IsScalarTower.algebraMap_apply (AlgebraicClosure κ) E T _)

/-- Same entire scalar inclusions have three-field coherence. -/
theorem geometricScalarInclusion_comp :
    (L.geometricScalarInclusion D m E T).comp
      (L.geometricScalarInclusion D m K E) =
    L.geometricScalarInclusion D m K T :=
  SemilinearTower.inclusion_comp (k := AlgebraicClosure κ) (K := K) (E := E) (T := T)

/-- All function coefficients derive three-field inclusion from same recovery. -/
theorem functionScalarInclusion_comp :
    (L.functionScalarInclusion D m E T).comp
      (L.functionScalarInclusion D m K E) =
    L.functionScalarInclusion D m K T := by
  apply RingHom.ext
  intro f
  obtain ⟨z, rfl⟩ := (L.componentRecovery D m K).surjective f
  change L.functionScalarInclusion D m E T
    (L.functionScalarInclusion D m K E (L.componentRecovery D m K z)) = _
  rw [functionScalarInclusion_recovery, functionScalarInclusion_recovery,
    functionScalarInclusion_recovery]
  exact congrArg (L.componentRecovery D m T)
    (congrArg (fun j => j z) (SemilinearTower.inclusion_comp (k := κ) (K := K) (E := E) (T := T)
      (B := L.invariantComponentAlgebra D m)))

/-- Entire projection commutes through all three fields. -/
theorem intermediateSourceTestPoints_three_projection :
    Spec.map (CommRingCat.ofHom (L.geometricScalarInclusion D m E T)) ≫
      Spec.map (CommRingCat.ofHom (L.geometricScalarInclusion D m K E)) =
    Spec.map (CommRingCat.ofHom (L.geometricScalarInclusion D m K T)) := by
  rw [← Spec.map_comp]
  exact congrArg (fun j => Spec.map (CommRingCat.ofHom j)) (L.geometricScalarInclusion_comp D m K E T)

/-- Every whole group point has direct/iterated three-field recovery equality. -/
theorem intermediateSourceTestPoints_three_fields (X : Over (Spec (.of T)))
    (p : X ⟶ L.extendedGeometricGroup D m T) :
    L.intermediateTestPoints D m K T X p =
      ScalarFiber.preIsoPoints (L.extendedGeometricGroup D m K) (FieldTestTower.tripleRestrictionIso (K := K) (E := E) X)
        (L.intermediateTestPoints D m K E (FieldTestTower.restrictTest X)
          (L.intermediateTestPoints D m E T X p)) :=
  FieldTestTower.points_three_fields (L.extendedGeometricGroup D m K) (L.extendedGeometricGroup D m E) (L.extendedGeometricGroup D m T)
    (L.intermediateTestPoints D m K E) (L.intermediateTestPoints D m E T) (L.intermediateTestPoints D m K T)
    (Spec.map (CommRingCat.ofHom (L.geometricScalarInclusion D m K E)))
    (Spec.map (CommRingCat.ofHom (L.geometricScalarInclusion D m E T)))
    (Spec.map (CommRingCat.ofHom (L.geometricScalarInclusion D m K T)))
    (L.intermediateTestPoints_left D m K E) (L.intermediateTestPoints_left D m E T) (L.intermediateTestPoints_left D m K T)
    (L.intermediateSourceTestPoints_three_projection D m K E T) X p

/-- Entire source MulEquiv families retain three-field coherence. -/
theorem intermediateSourceTestPoints_three_equiv (X : Over (Spec (.of T))) :
    L.intermediateTestPoints D m K T X =
      (L.intermediateTestPoints D m E T X).trans
        ((L.intermediateTestPoints D m K E (FieldTestTower.restrictTest X)).trans
          (ScalarFiber.preIsoPoints (L.extendedGeometricGroup D m K) (FieldTestTower.tripleRestrictionIso (K := K) (E := E) X))) := by
  apply MulEquiv.ext
  exact L.intermediateSourceTestPoints_three_fields D m K E T X

/-- Entire target projection commutes through all three fields. -/
theorem intermediateTargetTestPoints_three_projection :
    Spec.map (CommRingCat.ofHom (L.functionScalarInclusion D m E T)) ≫
      Spec.map (CommRingCat.ofHom (L.functionScalarInclusion D m K E)) =
    Spec.map (CommRingCat.ofHom (L.functionScalarInclusion D m K T)) := by
  rw [← Spec.map_comp]
  exact congrArg (fun j => Spec.map (CommRingCat.ofHom j)) (L.functionScalarInclusion_comp D m K E T)

/-- Every whole target group point has direct/iterated three-field recovery equality. -/
theorem intermediateTargetTestPoints_three_fields (X : Over (Spec (.of T)))
    (p : X ⟶ AffineEtaleReduction.affine (A := T) (L.extendedComponentGroup D m T → T)) :
    L.intermediateTargetTestPoints D m K T X p =
      ScalarFiber.preIsoPoints (AffineEtaleReduction.affine (A := K) (L.extendedComponentGroup D m K → K)) (FieldTestTower.tripleRestrictionIso (K := K) (E := E) X)
        (L.intermediateTargetTestPoints D m K E (FieldTestTower.restrictTest X)
          (L.intermediateTargetTestPoints D m E T X p)) :=
  FieldTestTower.points_three_fields (AffineEtaleReduction.affine (A := K) (L.extendedComponentGroup D m K → K)) (AffineEtaleReduction.affine (A := E) (L.extendedComponentGroup D m E → E)) (AffineEtaleReduction.affine (A := T) (L.extendedComponentGroup D m T → T))
    (L.intermediateTargetTestPoints D m K E) (L.intermediateTargetTestPoints D m E T) (L.intermediateTargetTestPoints D m K T)
    (Spec.map (CommRingCat.ofHom (L.functionScalarInclusion D m K E)))
    (Spec.map (CommRingCat.ofHom (L.functionScalarInclusion D m E T)))
    (Spec.map (CommRingCat.ofHom (L.functionScalarInclusion D m K T)))
    (L.intermediateTargetTestPoints_left D m K E) (L.intermediateTargetTestPoints_left D m E T) (L.intermediateTargetTestPoints_left D m K T)
    (L.intermediateTargetTestPoints_three_projection D m K E T) X p

/-- Entire target MulEquiv families retain three-field coherence. -/
theorem intermediateTargetTestPoints_three_equiv (X : Over (Spec (.of T))) :
    L.intermediateTargetTestPoints D m K T X =
      (L.intermediateTargetTestPoints D m E T X).trans
        ((L.intermediateTargetTestPoints D m K E (FieldTestTower.restrictTest X)).trans
          (ScalarFiber.preIsoPoints (AffineEtaleReduction.affine (A := K) (L.extendedComponentGroup D m K → K)) (FieldTestTower.tripleRestrictionIso (K := K) (E := E) X))) := by
  apply MulEquiv.ext
  exact L.intermediateTargetTestPoints_three_fields D m K E T X

/-- Adjacent compatible scalars retain full three-field point recovery. -/
theorem scalarTestSource_restriction_three_fields
    (σ : K ≃ₐ[κ] K) (τ : E ≃ₐ[κ] E) (υ : T ≃ₐ[κ] T)
    (hKE : ∀ a, τ (algebraMap K E a) = algebraMap K E (σ a))
    (hET : ∀ a, υ (algebraMap E T a) = algebraMap E T (τ a)) (X : Over (Spec (.of T)))
    (p : X ⟶ L.extendedGeometricGroup D m T) :
    L.intermediateTestPoints D m K T (ScalarFiber.shiftedTest (TensorScalarComponent.fieldIso υ) X)
      (L.scalarTestSource D m T υ X p) =
    ScalarFiber.preIsoPoints (L.extendedGeometricGroup D m K)
      (FieldTestTower.restrictionTwistIso σ υ (FieldTestTower.compatible_three_fields σ τ υ hKE hET) X)
      (L.scalarTestSource D m K σ (FieldTestTower.restrictTest X)
        (ScalarFiber.preIsoPoints (L.extendedGeometricGroup D m K) (FieldTestTower.tripleRestrictionIso (K := K) (E := E) X)
          (L.intermediateTestPoints D m K E (FieldTestTower.restrictTest X)
            (L.intermediateTestPoints D m E T X p)))) := by
  rw [← L.intermediateSourceTestPoints_three_fields D m K E T X p]
  exact L.scalarTestSource_restriction D m K T σ υ
    (FieldTestTower.compatible_three_fields σ τ υ hKE hET) X p

/-- Adjacent compatible scalars retain full three-field target point recovery. -/
theorem scalarTestTarget_restriction_three_fields
    (σ : K ≃ₐ[κ] K) (τ : E ≃ₐ[κ] E) (υ : T ≃ₐ[κ] T)
    (hKE : ∀ a, τ (algebraMap K E a) = algebraMap K E (σ a))
    (hET : ∀ a, υ (algebraMap E T a) = algebraMap E T (τ a)) (X : Over (Spec (.of T)))
    (p : X ⟶ AffineEtaleReduction.affine (A := T) (L.extendedComponentGroup D m T → T)) :
    L.intermediateTargetTestPoints D m K T (ScalarFiber.shiftedTest (TensorScalarComponent.fieldIso υ) X)
      (L.scalarTestTarget D m T υ X p) =
    ScalarFiber.preIsoPoints (AffineEtaleReduction.affine (A := K) (L.extendedComponentGroup D m K → K))
      (FieldTestTower.restrictionTwistIso σ υ (FieldTestTower.compatible_three_fields σ τ υ hKE hET) X)
      (L.scalarTestTarget D m K σ (FieldTestTower.restrictTest X)
        (ScalarFiber.preIsoPoints (AffineEtaleReduction.affine (A := K) (L.extendedComponentGroup D m K → K)) (FieldTestTower.tripleRestrictionIso (K := K) (E := E) X)
          (L.intermediateTargetTestPoints D m K E (FieldTestTower.restrictTest X)
            (L.intermediateTargetTestPoints D m E T X p)))) := by
  rw [← L.intermediateTargetTestPoints_three_fields D m K E T X p]
  exact L.scalarTestTarget_restriction D m K T σ υ
    (FieldTestTower.compatible_three_fields σ τ υ hKE hET) X p

/-- Three-field direct/iterated recovery retains entire Pi point maps. -/
theorem intermediateTestPoints_three_pi (X : Over (Spec (.of T)))
    (p : X ⟶ L.extendedGeometricGroup D m T) :
    L.intermediateTargetTestPoints D m K T X (p ≫ L.functionGroupMap D m T) =
    ScalarFiber.preIsoPoints (AffineEtaleReduction.affine (A := K) (L.extendedComponentGroup D m K → K))
      (FieldTestTower.tripleRestrictionIso (K := K) (E := E) X)
      (L.intermediateTestPoints D m K E (FieldTestTower.restrictTest X)
        (L.intermediateTestPoints D m E T X p) ≫ L.functionGroupMap D m K) := by
  let e := ScalarFiber.preIsoPoints
    (AffineEtaleReduction.affine (A := K) (L.extendedComponentGroup D m K → K))
    (FieldTestTower.tripleRestrictionIso (K := K) (E := E) X)
  let q : FieldTestTower.restrictTest X ⟶ L.extendedGeometricGroup D m E :=
    L.intermediateTestPoints D m E T X p
  have h0 := L.intermediateTargetTestPoints_three_fields D m K E T X
    (p ≫ L.functionGroupMap D m T)
  have h1 := congrArg
    (fun z => e (L.intermediateTargetTestPoints D m K E (FieldTestTower.restrictTest X) z))
    (L.intermediateTestPoints_pi D m E T X p)
  have h2 := congrArg (fun z => e z)
    (L.intermediateTestPoints_pi D m K E (FieldTestTower.restrictTest X) q)
  exact h0.trans (h1.trans h2)

section Reflections
variable [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
/-- Same whole canonical A-reflection target point has three-field recovery coherence. -/
theorem intermediateTargetTestPoints_three_reflection (j : ℕ) (hj : j ∈ L.residualIndices D) :
    letI : Algebra A (AlgebraicClosure κ) := ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    let X := 𝟙_ (Over (Spec (.of T)))
    let p := L.extendedGeometricPointMap D m T (L.reflectionGeometricGroupPoint D m j A
      (Algebra.ofId A _) (L.reflectionRepresentative D j hj)) ≫ L.functionGroupMap D m T
    L.intermediateTargetTestPoints D m K T X p =
      ScalarFiber.preIsoPoints (AffineEtaleReduction.affine (A := K) (L.extendedComponentGroup D m K → K))
        (FieldTestTower.tripleRestrictionIso (K := K) (E := E) X)
        (L.intermediateTargetTestPoints D m K E (FieldTestTower.restrictTest X)
          (L.intermediateTargetTestPoints D m E T X p)) := by
  letI : Algebra A (AlgebraicClosure κ) := ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  exact L.intermediateTargetTestPoints_three_fields D m K E T _ _
end Reflections
end ThreeFields
end LocalDensityMass.BasedLattice
