import LocalDensityMass.Foundations.FlatDescent.SemilinearTensorTowers
import LocalDensityMass.Foundations.AffineGeometry.Coordinates.ComparisonTowerCoordinates
import LocalDensityMass.Foundations.FiniteGroups.SemilinearCoordinates

/-! Compatible field automorphisms intertwine the same scalar inclusions,
Pi recoveries, congruence actions and canonical reflection classes. -/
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
local instance nativeEquivariantRingCommRing : CommRing (L.geometricComponentRing D m) := by
  letI : Algebra A (AlgebraicClosure κ) := ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  exact Algebra.TensorProduct.instCommRing
local instance nativeEquivariantRingAlgebra : Algebra (AlgebraicClosure κ) (L.geometricComponentRing D m) :=
  L.geometricComponentRingAlgebra D m
local instance nativeEquivariantResidueCommRing : CommRing (L.componentResidueRing D m) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  exact Algebra.TensorProduct.instCommRing
local instance nativeEquivariantResidueAlgebra : Algebra κ (L.componentResidueRing D m) :=
  L.componentResidueRingAlgebra D m
variable (K : Type u) [Field K] [Algebra (AlgebraicClosure κ) K]
local instance nativeEquivariantKKappaAlgebra : Algebra κ K :=
  ((algebraMap (AlgebraicClosure κ) K).comp (algebraMap κ (AlgebraicClosure κ))).toAlgebra
local instance nativeEquivariantKKappaTower : IsScalarTower κ (AlgebraicClosure κ) K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
local instance nativeEquivariantKSourceRight : Algebra K (L.geometricComponentRing D m ⊗[AlgebraicClosure κ] K) := Algebra.TensorProduct.rightAlgebra
local instance nativeEquivariantKSourceGroup : GrpObj (L.extendedGeometricGroup D m K) := L.extendedGeometricGroupObject D m K
local instance nativeEquivariantKFieldCommRing : CommRing (L.residueFieldAlgebra D m K) :=
  L.nativeCoordinateFieldResidueRing D m K
local instance nativeEquivariantKFieldRight : Algebra K (L.residueFieldAlgebra D m K) := L.residueFieldAlgebraAlgebra D m K
local instance nativeEquivariantKFieldGroup : GrpObj (L.fieldResidueObject D m K) := L.residueFieldGroup D m K
local instance nativeEquivariantKTargetRight : Algebra K (L.componentFieldAlgebra D m K) := L.componentFieldAlgebraAlgebra D m K
local instance nativeEquivariantKTargetModule : Module K (L.componentFieldAlgebra D m K) := by
  letI : Algebra K (L.componentFieldAlgebra D m K) := L.componentFieldAlgebraAlgebra D m K
  exact Algebra.toModule
local instance nativeEquivariantKTargetGroup : GrpObj (AffineEtaleReduction.affine (A := K) (L.componentFieldAlgebra D m K)) :=
  L.componentFieldGroup D m K
local instance nativeEquivariantKClassGroup : Group (L.extendedComponentGroup D m K) := L.extendedComponentGroupStructure D m K
local instance nativeEquivariantKClassFinite : Finite (L.extendedComponentGroup D m K) := L.extendedComponentGroup_finite D m K
local instance nativeEquivariantKClassFintype : Fintype (L.extendedComponentGroup D m K) := Fintype.ofFinite _
local instance nativeEquivariantKClassDecidable : DecidableEq (L.extendedComponentGroup D m K) := Classical.decEq _

local instance nativeEquivariantKFunctionAlgebra : Algebra K (L.extendedComponentGroup D m K → K) :=
  Function.algebra (L.extendedComponentGroup D m K) K

local instance nativeEquivariantKOwnFieldGroup : GrpObj
    (AffineEtaleReduction.affine (A := K) (L.extendedComponentGroup D m K → K)) :=
  L.functionTargetGroup D m K

local instance nativeEquivariantKResidueGroup : GrpObj
    (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) :=
  L.componentResidueGroupObject D m

variable (E : Type u) [Field E] [Algebra (AlgebraicClosure κ) E]
  [Algebra K E] [IsScalarTower (AlgebraicClosure κ) K E]
local instance nativeEquivariantEKappaAlgebra : Algebra κ E :=
  ((algebraMap (AlgebraicClosure κ) E).comp (algebraMap κ (AlgebraicClosure κ))).toAlgebra
local instance nativeEquivariantEKappaTower : IsScalarTower κ (AlgebraicClosure κ) E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
local instance nativeEquivariantESourceRight : Algebra E (L.geometricComponentRing D m ⊗[AlgebraicClosure κ] E) := Algebra.TensorProduct.rightAlgebra
local instance nativeEquivariantESourceGroup : GrpObj (L.extendedGeometricGroup D m E) := L.extendedGeometricGroupObject D m E
local instance nativeEquivariantEFieldCommRing : CommRing (L.residueFieldAlgebra D m E) :=
  L.nativeCoordinateFieldResidueRing D m E
local instance nativeEquivariantEFieldRight : Algebra E (L.residueFieldAlgebra D m E) := L.residueFieldAlgebraAlgebra D m E
local instance nativeEquivariantEFieldGroup : GrpObj (L.fieldResidueObject D m E) := L.residueFieldGroup D m E
local instance nativeEquivariantETargetRight : Algebra E (L.componentFieldAlgebra D m E) := L.componentFieldAlgebraAlgebra D m E
local instance nativeEquivariantETargetModule : Module E (L.componentFieldAlgebra D m E) := by
  letI : Algebra E (L.componentFieldAlgebra D m E) := L.componentFieldAlgebraAlgebra D m E
  exact Algebra.toModule
local instance nativeEquivariantETargetGroup : GrpObj (AffineEtaleReduction.affine (A := E) (L.componentFieldAlgebra D m E)) :=
  L.componentFieldGroup D m E
local instance nativeEquivariantEClassGroup : Group (L.extendedComponentGroup D m E) := L.extendedComponentGroupStructure D m E
local instance nativeEquivariantEClassFinite : Finite (L.extendedComponentGroup D m E) := L.extendedComponentGroup_finite D m E
local instance nativeEquivariantEClassFintype : Fintype (L.extendedComponentGroup D m E) := Fintype.ofFinite _
local instance nativeEquivariantEClassDecidable : DecidableEq (L.extendedComponentGroup D m E) := Classical.decEq _

local instance nativeEquivariantEFunctionAlgebra : Algebra E (L.extendedComponentGroup D m E → E) :=
  Function.algebra (L.extendedComponentGroup D m E) E

local instance nativeEquivariantEOwnFieldGroup : GrpObj
    (AffineEtaleReduction.affine (A := E) (L.extendedComponentGroup D m E → E)) :=
  L.functionTargetGroup D m E

local instance nativeEquivariantEResidueGroup : GrpObj
    (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) :=
  L.componentResidueGroupObject D m

local instance nativeEquivariantKETower : IsScalarTower κ K E :=
  IsScalarTower.of_algebraMap_eq (fun a => by
    change algebraMap (AlgebraicClosure κ) E (algebraMap κ (AlgebraicClosure κ) a) =
      algebraMap K E (algebraMap (AlgebraicClosure κ) K (algebraMap κ (AlgebraicClosure κ) a))
    exact IsScalarTower.algebraMap_apply (AlgebraicClosure κ) K E _)
local instance nativeEquivariantKFieldModule : Module K (L.residueFieldAlgebra D m K) := by
  letI : Algebra K (L.residueFieldAlgebra D m K) := L.residueFieldAlgebraAlgebra D m K
  exact Algebra.toModule
local instance nativeEquivariantIteratedFieldCommRing :
    CommRing (L.residueFieldAlgebra D m K ⊗[K] E) :=
  Algebra.TensorProduct.instCommRing
local instance nativeEquivariantIteratedFieldRight :
    Algebra E (L.residueFieldAlgebra D m K ⊗[K] E) :=
  Algebra.TensorProduct.rightAlgebra
local instance nativeEquivariantKGeoModule : Module K (L.geometricComponentRing D m ⊗[AlgebraicClosure κ] K) := by
  letI : Algebra K (L.geometricComponentRing D m ⊗[AlgebraicClosure κ] K) := Algebra.TensorProduct.rightAlgebra
  exact Algebra.toModule
local instance nativeEquivariantIteratedFunctionRight : Algebra E
    ((L.extendedComponentGroup D m K → K) ⊗[K] E) := Algebra.TensorProduct.rightAlgebra
local instance nativeEquivariantIteratedSourceRight : Algebra E
    ((L.geometricComponentRing D m ⊗[AlgebraicClosure κ] K) ⊗[K] E) := Algebra.TensorProduct.rightAlgebra

/-- Same function scalar inclusion, through the already proved tower recovery. -/
def functionScalarInclusion :
    (L.extendedComponentGroup D m K → K) →+* (L.extendedComponentGroup D m E → E) :=
  (L.functionTowerEquiv D m K E).toAlgHom.toRingHom.comp
    (Algebra.TensorProduct.includeLeftRingHom (R := K) : (L.extendedComponentGroup D m K → K) →+*
      (L.extendedComponentGroup D m K → K) ⊗[K] E)

omit [IsScalarTower (AlgebraicClosure κ) K E] in
/-- Every function value retains its class transition and field scalar. -/
theorem functionScalarInclusion_apply (f : L.extendedComponentGroup D m K → K)
    (c : L.extendedComponentGroup D m E) :
    L.functionScalarInclusion D m K E f c =
      algebraMap K E (f ((L.componentClassTransition D m K E).symm c)) := by
  change L.functionTowerEquiv D m K E (f ⊗ₜ[K] (1 : E)) c = _
  rw [functionTowerEquiv_tmul, one_mul]

/-- The entire old/new Pi recovery square supplies the scalar inclusion square. -/
theorem functionScalarInclusion_recovery (z : L.componentFieldAlgebra D m K) :
    L.functionScalarInclusion D m K E (L.componentRecovery D m K z) =
      L.componentRecovery D m E (SemilinearTower.inclusion (E := E) z) := by
  have h := congrArg (fun f => f (z ⊗ₜ[K] (1 : E)))
    (L.functionTower_recovery_square D m K E)
  exact h

/-- Compatible field automorphisms commute on the whole function algebra. -/
theorem functionScalarInclusion_equivariant (σ : K ≃ₐ[κ] K) (τ : E ≃ₐ[κ] E)
    (h : ∀ a, τ (algebraMap K E a) = algebraMap K E (σ a)) :
    (L.functionScalarRingEquiv D m E τ).toRingHom.comp
      (L.functionScalarInclusion D m K E) =
    (L.functionScalarInclusion D m K E).comp
      (L.functionScalarRingEquiv D m K σ).toRingHom :=
  SemilinearTower.recovered_natural
    (L.componentRecovery D m K).toRingEquiv
    (L.componentRecovery D m E).toRingEquiv
    (L.functionScalarInclusion D m K E)
    (L.functionScalarInclusion_recovery D m K E) σ τ h

/-- Same scalar inclusion through the retained geometric tensor tower. -/
def geometricScalarInclusion :
    L.geometricComponentRing D m ⊗[AlgebraicClosure κ] K →+*
      L.geometricComponentRing D m ⊗[AlgebraicClosure κ] E :=
  (L.geometricTowerEquiv D m K E).toRingHom.comp
    (Algebra.TensorProduct.includeLeftRingHom (R := K) :
      L.geometricComponentRing D m ⊗[AlgebraicClosure κ] K →+*
        (L.geometricComponentRing D m ⊗[AlgebraicClosure κ] K) ⊗[K] E)

/-- All residue coefficients retain the same source recovery square. -/
theorem geometricScalarInclusion_recovery (z : L.residueFieldAlgebra D m K) :
    L.geometricScalarInclusion D m K E (L.residueRecovery D m K z) =
      L.residueRecovery D m E (SemilinearTower.inclusion (E := E) z) :=
  AlgHom.congr_fun (L.residueRecovery_tower D m K E) (z ⊗ₜ[K] (1 : E))

/-- Entire scalar square uses the recovered source automorphisms. -/
theorem geometricScalarInclusion_equivariant (σ : K ≃ₐ[κ] K) (τ : E ≃ₐ[κ] E)
    (h : ∀ a, τ (algebraMap K E a) = algebraMap K E (σ a)) :
    (L.scalarRingEquiv D m E τ).toRingHom.comp
      (L.geometricScalarInclusion D m K E) =
    (L.geometricScalarInclusion D m K E).comp
      (L.scalarRingEquiv D m K σ).toRingHom :=
  SemilinearTower.recovered_natural
    (L.residueRecovery D m K).toRingEquiv
    (L.residueRecovery D m E).toRingEquiv
    (L.geometricScalarInclusion D m K E)
    (L.geometricScalarInclusion_recovery D m K E) σ τ h

/-- Whole Pi comparison square retains both scalar inclusions. -/
theorem scalarInclusion_comparison :
    (L.geometricScalarInclusion D m K E).comp
      (L.functionCoordinateMap D m K).toRingHom =
    (L.functionCoordinateMap D m E).toRingHom.comp
      (L.functionScalarInclusion D m K E) := by
  apply RingHom.ext
  intro f
  exact congrArg (fun g => g (f ⊗ₜ[K] (1 : E)))
    (L.functionCoordinateMap_tower D m K E)

/-- The function inclusion has its full semilinear Spec square. -/
theorem functionScalarInclusion_spec (σ : K ≃ₐ[κ] K) (τ : E ≃ₐ[κ] E)
    (h : ∀ a, τ (algebraMap K E a) = algebraMap K E (σ a)) :
    (L.functionScalarSchemeIso D m E τ).hom ≫
      Spec.map (CommRingCat.ofHom (L.functionScalarInclusion D m K E)) =
    Spec.map (CommRingCat.ofHom (L.functionScalarInclusion D m K E)) ≫
      (L.functionScalarSchemeIso D m K σ).hom := by
  change Spec.map (CommRingCat.ofHom (L.functionScalarRingEquiv D m E τ).toRingHom) ≫ _ =
    _ ≫ Spec.map (CommRingCat.ofHom (L.functionScalarRingEquiv D m K σ).toRingHom)
  rw [← Spec.map_comp, ← Spec.map_comp]
  exact congrArg (fun f => Spec.map (CommRingCat.ofHom f))
    (L.functionScalarInclusion_equivariant D m K E σ τ h)

/-- Full source scheme map commutes with compatible field automorphisms. -/
theorem geometricScalarInclusion_spec (σ : K ≃ₐ[κ] K) (τ : E ≃ₐ[κ] E)
    (h : ∀ a, τ (algebraMap K E a) = algebraMap K E (σ a)) :
    (L.scalarSchemeIso D m E τ).hom ≫
      Spec.map (CommRingCat.ofHom (L.geometricScalarInclusion D m K E)) =
    Spec.map (CommRingCat.ofHom (L.geometricScalarInclusion D m K E)) ≫
      (L.scalarSchemeIso D m K σ).hom := by
  rw [scalarSchemeIso_spec, scalarSchemeIso_spec,
    ← Spec.map_comp, ← Spec.map_comp]
  exact congrArg (fun f => Spec.map (CommRingCat.ofHom f))
    (L.geometricScalarInclusion_equivariant D m K E σ τ h)

/-- The same class transition intertwines the congruence actions. -/
theorem scalarClassMulEquiv_tower (σ : K ≃ₐ[κ] K) (τ : E ≃ₐ[κ] E)
    (h : ∀ a, τ (algebraMap K E a) = algebraMap K E (σ a))
    (c : L.extendedComponentGroup D m K) :
    L.componentClassTransition D m K E (L.scalarClassMulEquiv D m K σ c) =
      L.scalarClassMulEquiv D m E τ (L.componentClassTransition D m K E c) := by
  apply (L.componentClassTransition D m K E).symm.injective
  rw [MulEquiv.symm_apply_apply]
  apply SemilinearRecovery.functions_detect (E := K)
  intro f
  have hv := congrArg (fun g : (L.extendedComponentGroup D m K → K) →+*
      (L.extendedComponentGroup D m E → E) =>
        g f (L.componentClassTransition D m K E c))
    (L.functionScalarInclusion_equivariant D m K E σ τ h)
  change L.functionScalarRingEquiv D m E τ
      (L.functionScalarInclusion D m K E f) (L.componentClassTransition D m K E c) =
    L.functionScalarInclusion D m K E
      (L.functionScalarRingEquiv D m K σ f) (L.componentClassTransition D m K E c) at hv
  rw [functionScalarRingEquiv_apply, functionScalarInclusion_apply,
    functionScalarInclusion_apply, MulEquiv.symm_apply_apply,
    functionScalarRingEquiv_apply, h] at hv
  exact (σ.injective ((algebraMap K E).injective hv)).symm

/-- True left actions use inverse scalars; their compatibility is derived, not supplied. -/
theorem galoisComponentAction_tower (σ : K ≃ₐ[κ] K) (τ : E ≃ₐ[κ] E)
    (h : ∀ a, τ (algebraMap K E a) = algebraMap K E (σ a))
    (c : L.extendedComponentGroup D m K) :
    L.componentClassTransition D m K E ((L.schemeGaloisComponentAction D m K).smul σ c) =
      (L.schemeGaloisComponentAction D m E).smul τ (L.componentClassTransition D m K E c) :=
  L.scalarClassMulEquiv_tower D m K E σ.symm τ.symm
    (SemilinearTower.inverse_compatible σ τ h) c

/-- All intermediate point classes intertwine the scalar point maps. -/
theorem scalarPoints_tower_classes (σ : K ≃ₐ[κ] K) (τ : E ≃ₐ[κ] E)
    (h : ∀ a, τ (algebraMap K E a) = algebraMap K E (σ a))
    (p : ComponentPointGroup.Points (L.extendedGeometricGroup D m K)) :
    ComponentPointGroup.projection _ (L.scalarPoints D m E τ
      (L.extendedGeometricTowerPointMap D m K E p)) =
    ComponentPointGroup.projection _ (L.extendedGeometricTowerPointMap D m K E
      (L.scalarPoints D m K σ p)) := by
  rw [← scalarClassMulEquiv_projection, ← componentClassTransition_projection,
    ← L.scalarClassMulEquiv_tower D m K E σ τ h,
    scalarClassMulEquiv_projection, componentClassTransition_projection]

section Reflections
variable [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
omit [Algebra K E] [IsScalarTower (AlgebraicClosure κ) K E] in
/-- Restriction compatibility retains the same fixed canonical A-reflection class. -/
theorem galoisComponentAction_tower_reflection (σ : K ≃ₐ[κ] K)
    (j : ℕ) (hj : j ∈ L.residualIndices D) :
    L.componentClassTransition D m K E ((L.schemeGaloisComponentAction D m K).smul σ
      (L.extendedReflectionComponentElement D m K j hj)) =
      L.extendedReflectionComponentElement D m E j hj := by
  change L.componentClassTransition D m K E
    (L.scalarClassMulEquiv D m K σ.symm
      (L.extendedReflectionComponentElement D m K j hj)) = _
  rw [scalarClassMulEquiv_reflection, componentClassTransition_reflection]
end Reflections
end LocalDensityMass.BasedLattice
