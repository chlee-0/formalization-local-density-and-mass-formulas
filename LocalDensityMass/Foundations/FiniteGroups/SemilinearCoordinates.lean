import LocalDensityMass.Foundations.FiniteGroups.SemilinearRecoveryCoordinates
import LocalDensityMass.Foundations.FiniteGroups.SemilinearClasses

/-! Kappa-semilinear point/class and function coordinates preserve
whole Pi maps, scalar family laws and same canonical reflection values. -/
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
local instance nativeScalarCoordinateRingCommRing : CommRing (L.geometricComponentRing D m) := by
  letI : Algebra A (AlgebraicClosure κ) := ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  exact Algebra.TensorProduct.instCommRing
local instance nativeScalarCoordinateRingAlgebra : Algebra (AlgebraicClosure κ) (L.geometricComponentRing D m) :=
  L.geometricComponentRingAlgebra D m
local instance nativeScalarCoordinateResidueCommRing : CommRing (L.componentResidueRing D m) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  exact Algebra.TensorProduct.instCommRing
local instance nativeScalarCoordinateResidueAlgebra : Algebra κ (L.componentResidueRing D m) :=
  L.componentResidueRingAlgebra D m
local instance nativeScalarCoordinateResidueSMul : SMul κ (L.componentResidueRing D m) := Algebra.toSMul
local instance nativeScalarCoordinateResidueModule : Module κ (L.componentResidueRing D m) := Algebra.toModule
variable (E : Type u) [Field E] [Algebra (AlgebraicClosure κ) E]
local instance nativeScalarCoordinateKappaAlgebra : Algebra κ E :=
  ((algebraMap (AlgebraicClosure κ) E).comp (algebraMap κ (AlgebraicClosure κ))).toAlgebra
local instance nativeScalarCoordinateKappaTower : IsScalarTower κ (AlgebraicClosure κ) E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
local instance nativeScalarCoordinateSourceRight : Algebra E (L.geometricComponentRing D m ⊗[AlgebraicClosure κ] E) := Algebra.TensorProduct.rightAlgebra
local instance nativeScalarCoordinateSourceGroup : GrpObj (L.extendedGeometricGroup D m E) := L.extendedGeometricGroupObject D m E
local instance nativeScalarCoordinateFieldCommRing : CommRing (L.residueFieldAlgebra D m E) :=
  L.residueFieldCommRing D m E
local instance nativeScalarCoordinateFieldRight : Algebra E (L.residueFieldAlgebra D m E) := L.residueFieldAlgebraAlgebra D m E
local instance nativeScalarCoordinateFieldSMul : SMul E (L.residueFieldAlgebra D m E) := Algebra.toSMul
local instance nativeScalarCoordinateFieldModule : Module E (L.residueFieldAlgebra D m E) := Algebra.toModule
local instance nativeScalarCoordinateFieldGroup : GrpObj (L.fieldResidueObject D m E) := L.residueFieldGroup D m E
local instance nativeScalarCoordinateTargetCommRing : CommRing (L.componentFieldAlgebra D m E) :=
  L.componentFieldCommRing D m E
local instance nativeScalarCoordinateTargetRight : Algebra E (L.componentFieldAlgebra D m E) := L.componentFieldAlgebraAlgebra D m E
local instance nativeScalarCoordinateTargetSMul : SMul E (L.componentFieldAlgebra D m E) := Algebra.toSMul
local instance nativeScalarCoordinateTargetModule : Module E (L.componentFieldAlgebra D m E) := by
  letI : Algebra E (L.componentFieldAlgebra D m E) := L.componentFieldAlgebraAlgebra D m E
  exact Algebra.toModule
local instance nativeScalarCoordinateTargetGroup : GrpObj (AffineEtaleReduction.affine (A := E) (L.componentFieldAlgebra D m E)) :=
  L.componentFieldGroup D m E
local instance nativeScalarCoordinateClassGroup : Group (L.extendedComponentGroup D m E) := L.extendedComponentGroupStructure D m E
local instance nativeScalarCoordinateClassFinite : Finite (L.extendedComponentGroup D m E) := L.extendedComponentGroup_finite D m E
local instance nativeScalarCoordinateClassFintype : Fintype (L.extendedComponentGroup D m E) := Fintype.ofFinite _
local instance nativeScalarCoordinateClassDecidable : DecidableEq (L.extendedComponentGroup D m E) := Classical.decEq _

local instance nativeScalarFunctionAlgebra : Algebra E (L.extendedComponentGroup D m E → E) :=
  Function.algebra (L.extendedComponentGroup D m E) E

local instance nativeScalarCoordinateOwnFieldGroup : GrpObj
    (AffineEtaleReduction.affine (A := E) (L.extendedComponentGroup D m E → E)) :=
  L.functionTargetGroup D m E

local instance nativeScalarCoordinateResidueGroup : GrpObj
    (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) :=
  L.componentResidueGroupObject D m

local instance nativeScalarCoordinateTensorCommRing : CommRing (L.componentResidueRing D m ⊗[κ] E) :=
  Algebra.TensorProduct.instCommRing
local instance nativeScalarCoordinateTensorRight : Algebra E (L.componentResidueRing D m ⊗[κ] E) :=
  Algebra.TensorProduct.rightAlgebra

/-- Same residue recovery gives the full semilinear ring automorphism. -/
def scalarRingEquiv (τ : E ≃ₐ[κ] E) :
    L.geometricComponentRing D m ⊗[AlgebraicClosure κ] E ≃+*
      L.geometricComponentRing D m ⊗[AlgebraicClosure κ] E :=
  SemilinearRecovery.conjugate (L.residueRecovery D m E).toRingEquiv
    (TensorScalarComponent.ringEquiv (L.componentResidueRing D m) τ)

/-- Function scalar map, through same Pi target recovery. -/
def functionScalarRingEquiv (τ : E ≃ₐ[κ] E) :
    (L.extendedComponentGroup D m E → E) ≃+* (L.extendedComponentGroup D m E → E) :=
  SemilinearRecovery.conjugate (L.componentRecovery D m E).toRingEquiv
    (TensorScalarComponent.ringEquiv (L.invariantComponentAlgebra D m) τ)

/-- Entire recovered source scheme automorphism is Spec of its ring map. -/
theorem scalarSchemeIso_spec (τ : E ≃ₐ[κ] E) :
    (L.scalarSchemeIso D m E τ).hom =
    Spec.map (CommRingCat.ofHom (L.scalarRingEquiv D m E τ).toRingHom) :=
  SemilinearRecovery.conjugate_spec (L.residueRecovery D m E) _

/-- Every residue coefficient retains its field twist. -/
theorem scalarRingEquiv_recovery (τ : E ≃ₐ[κ] E)
    (s : L.componentResidueRing D m) (a : E) :
    L.scalarRingEquiv D m E τ (L.residueRecovery D m E (s ⊗ₜ[κ] a)) =
      L.residueRecovery D m E (s ⊗ₜ[κ] τ a) :=
  SemilinearRecovery.conjugate_apply_recovery
    (L.residueRecovery D m E).toRingEquiv
    (TensorScalarComponent.ringEquiv (L.componentResidueRing D m) τ) (s ⊗ₜ[κ] a)

/-- Every invariant Pi coefficient is retained by the same whole scalar recovery. -/
theorem functionScalarRingEquiv_recovery (τ : E ≃ₐ[κ] E)
    (b : L.invariantComponentAlgebra D m) (a : E) :
    L.functionScalarRingEquiv D m E τ (L.componentRecovery D m E (b ⊗ₜ[κ] a)) =
      L.componentRecovery D m E (b ⊗ₜ[κ] τ a) :=
by
  change L.componentRecovery D m E
    (TensorScalarComponent.ringEquiv (L.invariantComponentAlgebra D m) τ
      ((L.componentRecovery D m E).symm
        (L.componentRecovery D m E (b ⊗ₜ[κ] a)))) = _
  rw [AlgEquiv.symm_apply_apply]
  rfl

/-- Whole Pi algebra diagram, derived from the scalar map. -/
theorem functionCoordinateMap_scalar (τ : E ≃ₐ[κ] E) :
    (L.scalarRingEquiv D m E τ).toRingHom.comp
      (L.functionCoordinateMap D m E).toRingHom =
    (L.functionCoordinateMap D m E).toRingHom.comp
      (L.functionScalarRingEquiv D m E τ).toRingHom :=
  SemilinearRecovery.conjugate_natural
    (L.componentRecovery D m E).toRingEquiv
    (L.residueRecovery D m E).toRingEquiv
    (L.fieldComponentCoordinateMap D m E).toRingHom
    (L.functionCoordinateMap D m E).toRingHom _ _
    (L.functionCoordinateMap_square D m E)
    (SemilinearRecovery.tensor_natural (L.residueComponentCoordinateMap D m) τ)

/-- The entire point law retains all coordinates. -/
theorem scalarPoints_coordinates (τ : E ≃ₐ[κ] E)
    (p : ComponentPointGroup.Points (L.extendedGeometricGroup D m E))
    (z : L.geometricComponentRing D m ⊗[AlgebraicClosure κ] E) :
    ComponentAffine.fieldPointCoordinates (L.scalarPoints D m E τ p) z =
      τ.symm (ComponentAffine.fieldPointCoordinates p (L.scalarRingEquiv D m E τ z)) := by
  apply SemilinearRecovery.point_coordinates
  rw [← scalarSchemeIso_spec]
  exact L.scalarPoints_left D m E τ p

/-- Every function evaluates at its point component label. -/
theorem functionCoordinateMap_evaluation
    (p : ComponentPointGroup.Points (L.extendedGeometricGroup D m E))
    (f : L.extendedComponentGroup D m E → E) :
    ComponentAffine.fieldPointCoordinates p (L.functionCoordinateMap D m E f) =
      f (ComponentPointGroup.projection _ p) := by
  have h := congrArg (fun φ : (L.extendedComponentGroup D m E → E) →ₐ[E] E => φ f)
    (L.functionGroupMap_point D m E p)
  change ComponentAffine.fieldPointCoordinates
    (p ≫ AffineEtaleReduction.affineMap (L.functionCoordinateMap D m E)) f =
      f (ComponentPointGroup.projection _ p) at h
  exact (congrArg (fun φ : (L.extendedComponentGroup D m E → E) →ₐ[E] E => φ f)
    (ComponentAffine.fieldPointCoordinates_postcompose p (L.functionCoordinateMap D m E))).symm.trans h

/-- All scalar-function coefficients use the descended class MulEquiv. -/
theorem functionScalarRingEquiv_apply (τ : E ≃ₐ[κ] E)
    (f : L.extendedComponentGroup D m E → E) (c : L.extendedComponentGroup D m E) :
    L.functionScalarRingEquiv D m E τ f c =
      τ (f (L.scalarClassMulEquiv D m E τ c)) := by
  refine Quotient.inductionOn c ?_
  intro p
  have h := L.scalarPoints_coordinates D m E τ p (L.functionCoordinateMap D m E f)
  have hθ := congrArg (fun φ => φ f) (L.functionCoordinateMap_scalar D m E τ)
  change L.scalarRingEquiv D m E τ (L.functionCoordinateMap D m E f) =
    L.functionCoordinateMap D m E (L.functionScalarRingEquiv D m E τ f) at hθ
  rw [hθ, functionCoordinateMap_evaluation, functionCoordinateMap_evaluation] at h
  change L.functionScalarRingEquiv D m E τ f (ComponentPointGroup.projection _ p) =
    τ (f (ComponentPointGroup.projection _ (L.scalarPoints D m E τ p)))
  simpa only [AlgEquiv.apply_symm_apply] using (congrArg τ h).symm

/-- Target scalar scheme iso from the same full Pi tensor map. -/
def functionScalarSchemeIso (τ : E ≃ₐ[κ] E) :
    Spec (.of (L.extendedComponentGroup D m E → E)) ≅ Spec (.of (L.extendedComponentGroup D m E → E)) :=
  Scheme.Spec.mapIso (L.functionScalarRingEquiv D m E τ).toCommRingCatIso.op

/-- Entire Pi scheme square, not just rational point equality. -/
theorem functionGroupMap_scalar (τ : E ≃ₐ[κ] E) :
    (L.scalarSchemeIso D m E τ).hom ≫ (L.functionGroupMap D m E).left =
    (L.functionGroupMap D m E).left ≫ (L.functionScalarSchemeIso D m E τ).hom := by
  rw [scalarSchemeIso_spec]
  change Spec.map (CommRingCat.ofHom (L.scalarRingEquiv D m E τ).toRingHom) ≫
    Spec.map (CommRingCat.ofHom (L.functionCoordinateMap D m E).toRingHom) =
    Spec.map (CommRingCat.ofHom (L.functionCoordinateMap D m E).toRingHom) ≫
    Spec.map (CommRingCat.ofHom (L.functionScalarRingEquiv D m E τ).toRingHom)
  rw [← Spec.map_comp, ← Spec.map_comp]
  exact congrArg (fun f => Spec.map (CommRingCat.ofHom f)) (L.functionCoordinateMap_scalar D m E τ)

/-- Field coefficients keep the entire semilinear structure law. -/
theorem scalarRingEquiv_coeff (τ : E ≃ₐ[κ] E) (a : E) :
    L.scalarRingEquiv D m E τ
      (algebraMap E (L.geometricComponentRing D m ⊗[AlgebraicClosure κ] E) a) =
    algebraMap E (L.geometricComponentRing D m ⊗[AlgebraicClosure κ] E) (τ a) :=
  SemilinearRecovery.conjugate_coeff (L.residueRecovery D m E) _ τ
    (fun a => by change (1 : L.componentResidueRing D m) ⊗ₜ[κ] τ a = _; rfl) a

theorem functionScalarRingEquiv_coeff (τ : E ≃ₐ[κ] E) (a : E) :
    L.functionScalarRingEquiv D m E τ
      (algebraMap E (L.extendedComponentGroup D m E → E) a) =
    algebraMap E (L.extendedComponentGroup D m E → E) (τ a) :=
by
  funext c
  rw [functionScalarRingEquiv_apply]
  rfl

theorem scalarSchemeIso_projection (τ : E ≃ₐ[κ] E) :
    (L.scalarSchemeIso D m E τ).hom ≫ (L.extendedGeometricGroup D m E).hom =
      (L.extendedGeometricGroup D m E).hom ≫ (TensorScalarComponent.fieldIso τ).hom := by
  rw [scalarSchemeIso_spec]
  exact SemilinearRecovery.scheme_projection _ τ (L.scalarRingEquiv_coeff D m E τ)

theorem functionScalarSchemeIso_projection (τ : E ≃ₐ[κ] E) :
    (L.functionScalarSchemeIso D m E τ).hom ≫
      (AffineEtaleReduction.affine (A := E) (L.extendedComponentGroup D m E → E)).hom =
    (AffineEtaleReduction.affine (A := E) (L.extendedComponentGroup D m E → E)).hom ≫
      (TensorScalarComponent.fieldIso τ).hom :=
by
  exact SemilinearRecovery.conjugate_projection (L.componentRecovery D m E)
    (TensorScalarComponent.ringEquiv (L.invariantComponentAlgebra D m) τ) τ
    (fun a => by change (1 : L.invariantComponentAlgebra D m) ⊗ₜ[κ] τ a = _; rfl)

/-- Whole same function scalar family has its identity. -/
theorem functionScalarRingEquiv_refl :
    L.functionScalarRingEquiv D m E (AlgEquiv.refl : E ≃ₐ[κ] E) = RingEquiv.refl _ := by
  change SemilinearRecovery.conjugate (L.componentRecovery D m E).toRingEquiv
    (TensorScalarComponent.ringEquiv (L.invariantComponentAlgebra D m) (AlgEquiv.refl : E ≃ₐ[κ] E)) = _
  rw [TensorScalarComponent.ringEquiv_refl, SemilinearRecovery.conjugate_refl]

/-- Entire covariant scalar composition retains recovered function coordinates. -/
theorem functionScalarRingEquiv_trans (σ τ : E ≃ₐ[κ] E) :
    L.functionScalarRingEquiv D m E (σ.trans τ) =
      (L.functionScalarRingEquiv D m E σ).trans (L.functionScalarRingEquiv D m E τ) := by
  change SemilinearRecovery.conjugate (L.componentRecovery D m E).toRingEquiv
    (TensorScalarComponent.ringEquiv (L.invariantComponentAlgebra D m) (σ.trans τ)) = _
  rw [TensorScalarComponent.ringEquiv_trans, SemilinearRecovery.conjugate_trans]
  rfl

/-- Class identity, reflected from the whole function scalar identity. -/
theorem scalarClassMulEquiv_refl (c : L.extendedComponentGroup D m E) :
    L.scalarClassMulEquiv D m E (AlgEquiv.refl : E ≃ₐ[κ] E) c = c := by
  apply SemilinearRecovery.functions_detect (E := E)
  intro f
  have h := L.functionScalarRingEquiv_apply D m E (AlgEquiv.refl : E ≃ₐ[κ] E) f c
  rw [functionScalarRingEquiv_refl] at h
  exact h.symm

/-- Scalar point-descended class family has same contravariant composition. -/
theorem scalarClassMulEquiv_trans (σ τ : E ≃ₐ[κ] E)
    (c : L.extendedComponentGroup D m E) :
    L.scalarClassMulEquiv D m E (σ.trans τ) c =
      L.scalarClassMulEquiv D m E σ (L.scalarClassMulEquiv D m E τ c) := by
  apply SemilinearRecovery.functions_detect (E := E)
  intro f
  have h := congrArg (fun e : (L.extendedComponentGroup D m E → E) ≃+*
      (L.extendedComponentGroup D m E → E) => e f c)
    (L.functionScalarRingEquiv_trans D m E σ τ)
  simp only [RingEquiv.trans_apply] at h
  rw [functionScalarRingEquiv_apply, functionScalarRingEquiv_apply,
    functionScalarRingEquiv_apply] at h
  exact σ.injective (τ.injective h)

/-- Left action on component group, with all laws proved internally. -/
def schemeGaloisComponentAction :
    MulDistribMulAction (E ≃ₐ[κ] E) (L.extendedComponentGroup D m E) where
  smul τ c := L.scalarClassMulEquiv D m E τ.symm c
  one_smul := L.scalarClassMulEquiv_refl D m E
  mul_smul σ τ c := by
    change L.scalarClassMulEquiv D m E ((τ.trans σ).symm) c = _
    have h : (τ.trans σ).symm = σ.symm.trans τ.symm := by
      ext a
      exact AlgEquiv.symm_trans_apply τ σ a
    rw [h, scalarClassMulEquiv_trans]
    rfl
  smul_one τ := (L.scalarClassMulEquiv D m E τ.symm).map_one
  smul_mul τ c d := (L.scalarClassMulEquiv D m E τ.symm).map_mul c d

theorem scheme_galoisComponentAction_smul (τ : E ≃ₐ[κ] E)
    (c : L.extendedComponentGroup D m E) :
    letI := L.schemeGaloisComponentAction D m E
    τ • c = L.scalarClassMulEquiv D m E τ.symm c := rfl

section Reflections
variable [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
local instance nativeSemilinearOldDecidable : DecidableEq (L.geometricComponents D m) := Classical.decEq _

/-- The same invariant reflection function recovers its characteristic function. -/
theorem reflectionFunction_recovery (j : ℕ) (hj : j ∈ L.residualIndices D) :
    L.componentRecovery D m E ((L.invariantReflectionFunction D m j hj) ⊗ₜ[κ] 1) =
      Pi.single (M := fun _ : L.extendedComponentGroup D m E => E) (L.extendedReflectionComponentElement D m E j hj) 1 := by
  funext c
  rw [componentRecovery_tmul, one_mul]
  change algebraMap (AlgebraicClosure κ) E
    (Pi.single (M := fun _ : L.geometricComponents D m => AlgebraicClosure κ) (L.canonicalSourceReflectionClass D m j hj) (1 : AlgebraicClosure κ)
      (L.geometricComponentsFieldEquiv D m E (L.extendedComponentClassesEquiv D m E c))) = _
  have heq : L.geometricComponentsFieldEquiv D m E (L.extendedComponentClassesEquiv D m E c) =
      L.canonicalSourceReflectionClass D m j hj ↔ c = L.extendedReflectionComponentElement D m E j hj := by
    constructor
    · intro h
      apply (L.extendedComponentClassesEquiv D m E).injective
      apply (L.geometricComponentsFieldEquiv D m E).injective
      rw [extendedReflectionComponentElement_class]
      exact h
    · intro h
      rw [h, extendedReflectionComponentElement_class]
  by_cases hc : c = L.extendedReflectionComponentElement D m E j hj
  · simp only [Pi.single_apply, if_pos hc, if_pos (heq.mpr hc), map_one]
  · simp only [Pi.single_apply, if_neg hc, if_neg (mt heq.mp hc), map_zero]

/-- Every residue automorphism fixes the same canonical reflected class. -/
theorem scalarClassMulEquiv_reflection (τ : E ≃ₐ[κ] E)
    (j : ℕ) (hj : j ∈ L.residualIndices D) :
    L.scalarClassMulEquiv D m E τ (L.extendedReflectionComponentElement D m E j hj) =
      L.extendedReflectionComponentElement D m E j hj := by
  have h := L.functionScalarRingEquiv_recovery D m E τ (L.invariantReflectionFunction D m j hj) 1
  rw [map_one, reflectionFunction_recovery] at h
  have hv := congrArg (fun f : L.extendedComponentGroup D m E → E =>
    f (L.extendedReflectionComponentElement D m E j hj)) h
  change L.functionScalarRingEquiv D m E τ
    (Pi.single (M := fun _ : L.extendedComponentGroup D m E => E) (L.extendedReflectionComponentElement D m E j hj) 1)
    (L.extendedReflectionComponentElement D m E j hj) =
      Pi.single (M := fun _ : L.extendedComponentGroup D m E => E) (L.extendedReflectionComponentElement D m E j hj) 1
        (L.extendedReflectionComponentElement D m E j hj) at hv
  rw [functionScalarRingEquiv_apply] at hv
  by_contra hn
  simp only [Pi.single_apply, if_neg hn, map_zero] at hv
  exact zero_ne_one hv

/-- All function values at the same canonical reflection retain their precise scalar twist. -/
theorem functionScalarRingEquiv_reflection (τ : E ≃ₐ[κ] E)
    (j : ℕ) (hj : j ∈ L.residualIndices D) (f : L.extendedComponentGroup D m E → E) :
    L.functionScalarRingEquiv D m E τ f (L.extendedReflectionComponentElement D m E j hj) =
      τ (f (L.extendedReflectionComponentElement D m E j hj)) := by
  rw [functionScalarRingEquiv_apply, scalarClassMulEquiv_reflection]
theorem scheme_galoisComponentAction_reflection (τ : E ≃ₐ[κ] E)
    (j : ℕ) (hj : j ∈ L.residualIndices D) :
    letI := L.schemeGaloisComponentAction D m E
    τ • L.extendedReflectionComponentElement D m E j hj =
      L.extendedReflectionComponentElement D m E j hj :=
  L.scalarClassMulEquiv_reflection D m E τ.symm j hj

end Reflections
end LocalDensityMass.BasedLattice
