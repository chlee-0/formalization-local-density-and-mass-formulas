import LocalDensityMass.Foundations.Representations.SemilinearSchemeActions
import LocalDensityMass.Foundations.FiniteGroups.SemilinearFieldTestTowersScheme
import LocalDensityMass.Foundations.FiniteGroups.SemilinearTestCoherenceScheme

/-! Source/TARGET semilinear actions on arbitrary schemes, with field-fibre group maps, Pi, terminal normalization and field change. -/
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
local instance schemeActionRingCommRing : CommRing (L.geometricComponentRing D m) := by
  letI : Algebra A (AlgebraicClosure κ) := ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  exact Algebra.TensorProduct.instCommRing
local instance schemeActionRingAlgebra : Algebra (AlgebraicClosure κ) (L.geometricComponentRing D m) :=
  L.geometricComponentRingAlgebra D m
local instance schemeActionResidueCommRing : CommRing (L.componentResidueRing D m) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  exact Algebra.TensorProduct.instCommRing
local instance schemeActionResidueAlgebra : Algebra κ (L.componentResidueRing D m) :=
  L.componentResidueRingAlgebra D m
variable (K : Type u) [Field K] [Algebra (AlgebraicClosure κ) K]
local instance schemeActionKKappaAlgebra : Algebra κ K :=
  ((algebraMap (AlgebraicClosure κ) K).comp (algebraMap κ (AlgebraicClosure κ))).toAlgebra
local instance schemeActionKKappaTower : IsScalarTower κ (AlgebraicClosure κ) K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
local instance schemeActionKSourceRight : Algebra K (L.geometricComponentRing D m ⊗[AlgebraicClosure κ] K) := Algebra.TensorProduct.rightAlgebra
local instance schemeActionKSourceGroup : GrpObj (L.extendedGeometricGroup D m K) := L.extendedGeometricGroupObject D m K
local instance schemeActionKFieldCommRing : CommRing (L.residueFieldAlgebra D m K) :=
  L.residueFieldCommRing D m K
local instance schemeActionKFieldRight : Algebra K (L.residueFieldAlgebra D m K) := L.residueFieldAlgebraAlgebra D m K
local instance schemeActionKFieldGroup : GrpObj (L.fieldResidueObject D m K) := L.residueFieldGroup D m K
local instance schemeActionKTargetRight : Algebra K (L.componentFieldAlgebra D m K) := L.componentFieldAlgebraAlgebra D m K
local instance schemeActionKTargetModule : Module K (L.componentFieldAlgebra D m K) := by
  letI : Algebra K (L.componentFieldAlgebra D m K) := L.componentFieldAlgebraAlgebra D m K
  exact Algebra.toModule
local instance schemeActionKTargetGroup : GrpObj (AffineEtaleReduction.affine (A := K) (L.componentFieldAlgebra D m K)) :=
  L.componentFieldGroup D m K
local instance schemeActionKClassGroup : Group (L.extendedComponentGroup D m K) := L.extendedComponentGroupStructure D m K
local instance schemeActionKClassFinite : Finite (L.extendedComponentGroup D m K) := L.extendedComponentGroup_finite D m K
local instance schemeActionKClassFintype : Fintype (L.extendedComponentGroup D m K) := Fintype.ofFinite _
local instance schemeActionKClassDecidable : DecidableEq (L.extendedComponentGroup D m K) := Classical.decEq _

local instance schemeActionKFunctionAlgebra : Algebra K (L.extendedComponentGroup D m K → K) :=
  Function.algebra (L.extendedComponentGroup D m K) K

local instance schemeActionKOwnFieldGroup : GrpObj
    (AffineEtaleReduction.affine (A := K) (L.extendedComponentGroup D m K → K)) :=
  L.functionTargetGroup D m K

local instance schemeActionKResidueGroup : GrpObj
    (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) :=
  L.componentResidueGroupObject D m

variable (E : Type u) [Field E] [Algebra (AlgebraicClosure κ) E]
  [Algebra K E] [IsScalarTower (AlgebraicClosure κ) K E]
local instance schemeActionEKappaAlgebra : Algebra κ E :=
  ((algebraMap (AlgebraicClosure κ) E).comp (algebraMap κ (AlgebraicClosure κ))).toAlgebra
local instance schemeActionEKappaTower : IsScalarTower κ (AlgebraicClosure κ) E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
local instance schemeActionESourceRight : Algebra E (L.geometricComponentRing D m ⊗[AlgebraicClosure κ] E) := Algebra.TensorProduct.rightAlgebra
local instance schemeActionESourceGroup : GrpObj (L.extendedGeometricGroup D m E) := L.extendedGeometricGroupObject D m E
local instance schemeActionEFieldCommRing : CommRing (L.residueFieldAlgebra D m E) :=
  L.residueFieldCommRing D m E
local instance schemeActionEFieldRight : Algebra E (L.residueFieldAlgebra D m E) := L.residueFieldAlgebraAlgebra D m E
local instance schemeActionEFieldGroup : GrpObj (L.fieldResidueObject D m E) := L.residueFieldGroup D m E
local instance schemeActionETargetRight : Algebra E (L.componentFieldAlgebra D m E) := L.componentFieldAlgebraAlgebra D m E
local instance schemeActionETargetModule : Module E (L.componentFieldAlgebra D m E) := by
  letI : Algebra E (L.componentFieldAlgebra D m E) := L.componentFieldAlgebraAlgebra D m E
  exact Algebra.toModule
local instance schemeActionETargetGroup : GrpObj (AffineEtaleReduction.affine (A := E) (L.componentFieldAlgebra D m E)) :=
  L.componentFieldGroup D m E
local instance schemeActionEClassGroup : Group (L.extendedComponentGroup D m E) := L.extendedComponentGroupStructure D m E
local instance schemeActionEClassFinite : Finite (L.extendedComponentGroup D m E) := L.extendedComponentGroup_finite D m E
local instance schemeActionEClassFintype : Fintype (L.extendedComponentGroup D m E) := Fintype.ofFinite _
local instance schemeActionEClassDecidable : DecidableEq (L.extendedComponentGroup D m E) := Classical.decEq _

local instance schemeActionEFunctionAlgebra : Algebra E (L.extendedComponentGroup D m E → E) :=
  Function.algebra (L.extendedComponentGroup D m E) E

local instance schemeActionEOwnFieldGroup : GrpObj
    (AffineEtaleReduction.affine (A := E) (L.extendedComponentGroup D m E → E)) :=
  L.functionTargetGroup D m E

local instance schemeActionEResidueGroup : GrpObj
    (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) :=
  L.componentResidueGroupObject D m

local instance schemeActionKETower : IsScalarTower κ K E :=
  IsScalarTower.of_algebraMap_eq (fun a => by
    change algebraMap (AlgebraicClosure κ) E (algebraMap κ (AlgebraicClosure κ) a) =
      algebraMap K E (algebraMap (AlgebraicClosure κ) K (algebraMap κ (AlgebraicClosure κ) a))
    exact IsScalarTower.algebraMap_apply (AlgebraicClosure κ) K E _)
local instance schemeActionKFieldModule : Module K (L.residueFieldAlgebra D m K) := by
  letI : Algebra K (L.residueFieldAlgebra D m K) := L.residueFieldAlgebraAlgebra D m K
  exact Algebra.toModule
local instance schemeActionKGeoModule : Module K (L.geometricComponentRing D m ⊗[AlgebraicClosure κ] K) := by
  letI : Algebra K (L.geometricComponentRing D m ⊗[AlgebraicClosure κ] K) := Algebra.TensorProduct.rightAlgebra
  exact Algebra.toModule
local instance schemeActionIteratedFunctionRight : Algebra E
    ((L.extendedComponentGroup D m K → K) ⊗[K] E) := Algebra.TensorProduct.rightAlgebra
local instance schemeActionIteratedSourceRight : Algebra E
    ((L.geometricComponentRing D m ⊗[AlgebraicClosure κ] K) ⊗[K] E) := Algebra.TensorProduct.rightAlgebra

local instance schemeActionRingGroup : GrpObj
    (AffineEtaleReduction.affine (A := AlgebraicClosure κ) (L.geometricComponentRing D m)) := by
  letI : Algebra A (AlgebraicClosure κ) := ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  exact GroupFiberNeighborhood.tensorGroup (A := A) (L.geometricDilatationStage D m).carrier (AlgebraicClosure κ)
local instance schemeActionGeometricGroup : GrpObj (L.geometricModelGroup D m) :=
  L.geometricGroupObject D m

/-- Semilinear source action on every whole underlying scheme test. -/
def semilinearSourceSchemeAction (S : Scheme.{u}) :
    MulAction (E ≃ₐ[κ] E) (S ⟶ (L.extendedGeometricGroup D m E).left) :=
  SemilinearSchemeAction.action (L.extendedGeometricGroup D m E).left (L.scalarSchemeIso D m E)
    (L.scalarSchemeIso_refl_hom D m E) (L.scalarSchemeIso_trans_hom D m E) S

/-- The global action is exactly the retained group map on its proper shifted test. -/
theorem semilinearSourceSchemeAction_test (σ : E ≃ₐ[κ] E) (X : Over (Spec (.of E)))
    (p : X ⟶ L.extendedGeometricGroup D m E) :
    letI := L.semilinearSourceSchemeAction D m E X.left
    σ • p.left = (L.scalarTestSource D m E σ.symm X p).left :=
  (L.scalarTestSource_left D m E σ.symm X p).symm

/-- The same source action retains every scheme-test morphism. -/
theorem semilinearSourceSchemeAction_natural {S T : Scheme.{u}}
    (q : S ⟶ T) (σ : E ≃ₐ[κ] E) (p : T ⟶ (L.extendedGeometricGroup D m E).left) :
    letI := L.semilinearSourceSchemeAction D m E S
    letI := L.semilinearSourceSchemeAction D m E T
    σ • (q ≫ p) = q ≫ (σ • p) :=
  SemilinearSchemeAction.action_natural (L.extendedGeometricGroup D m E).left (L.scalarSchemeIso D m E)
    (L.scalarSchemeIso_refl_hom D m E) (L.scalarSchemeIso_trans_hom D m E) q σ p

/-- The retained group unit maps to the unit in the proper scalar-shifted fibre. -/
theorem semilinearSourceSchemeAction_one (σ : E ≃ₐ[κ] E) (X : Over (Spec (.of E))) :
    letI := L.semilinearSourceSchemeAction D m E X.left
    σ • (1 : X ⟶ L.extendedGeometricGroup D m E).left =
      (1 : ScalarFiber.shiftedTest (TensorScalarComponent.fieldIso σ.symm) X ⟶ L.extendedGeometricGroup D m E).left := by
  rw [semilinearSourceSchemeAction_test, map_one]

/-- Entire retained group products are preserved in their shifted test. -/
theorem semilinearSourceSchemeAction_mul (σ : E ≃ₐ[κ] E) (X : Over (Spec (.of E)))
    (p q : X ⟶ L.extendedGeometricGroup D m E) :
    letI := L.semilinearSourceSchemeAction D m E X.left
    σ • (p*q).left =
      ((L.scalarTestSource D m E σ.symm X p) * (L.scalarTestSource D m E σ.symm X q)).left := by
  rw [semilinearSourceSchemeAction_test, map_mul]

/-- Both scalar projections retain the field twist of the source action. -/
theorem semilinearSourceSchemeAction_projection (σ : E ≃ₐ[κ] E) (X : Over (Spec (.of E)))
    (p : X ⟶ L.extendedGeometricGroup D m E) :
    letI := L.semilinearSourceSchemeAction D m E X.left
    (σ • p.left) ≫ (L.extendedGeometricGroup D m E).hom = X.hom ≫ (TensorScalarComponent.fieldIso σ.symm).hom := by
  rw [semilinearSourceSchemeAction_test]
  exact L.scalarTestSource_projection D m E σ.symm X p

/-- Semilinear target action on every whole underlying scheme test. -/
def semilinearTargetSchemeAction (S : Scheme.{u}) :
    MulAction (E ≃ₐ[κ] E) (S ⟶ (AffineEtaleReduction.affine (A := E) (L.extendedComponentGroup D m E → E)).left) :=
  SemilinearSchemeAction.action (AffineEtaleReduction.affine (A := E) (L.extendedComponentGroup D m E → E)).left (L.functionScalarSchemeIso D m E)
    (L.functionScalarSchemeIso_refl_hom D m E) (L.functionScalarSchemeIso_trans_hom D m E) S

/-- The global action is exactly the retained target group map on its proper shifted test. -/
theorem semilinearTargetSchemeAction_test (σ : E ≃ₐ[κ] E) (X : Over (Spec (.of E)))
    (p : X ⟶ AffineEtaleReduction.affine (A := E) (L.extendedComponentGroup D m E → E)) :
    letI := L.semilinearTargetSchemeAction D m E X.left
    σ • p.left = (L.scalarTestTarget D m E σ.symm X p).left :=
  (L.scalarTestTarget_left D m E σ.symm X p).symm

/-- The same target action retains every scheme-test morphism. -/
theorem semilinearTargetSchemeAction_natural {S T : Scheme.{u}}
    (q : S ⟶ T) (σ : E ≃ₐ[κ] E) (p : T ⟶ (AffineEtaleReduction.affine (A := E) (L.extendedComponentGroup D m E → E)).left) :
    letI := L.semilinearTargetSchemeAction D m E S
    letI := L.semilinearTargetSchemeAction D m E T
    σ • (q ≫ p) = q ≫ (σ • p) :=
  SemilinearSchemeAction.action_natural (AffineEtaleReduction.affine (A := E) (L.extendedComponentGroup D m E → E)).left (L.functionScalarSchemeIso D m E)
    (L.functionScalarSchemeIso_refl_hom D m E) (L.functionScalarSchemeIso_trans_hom D m E) q σ p

/-- The retained target group unit maps to the unit in the proper scalar-shifted fibre. -/
theorem semilinearTargetSchemeAction_one (σ : E ≃ₐ[κ] E) (X : Over (Spec (.of E))) :
    letI := L.semilinearTargetSchemeAction D m E X.left
    σ • (1 : X ⟶ AffineEtaleReduction.affine (A := E) (L.extendedComponentGroup D m E → E)).left =
      (1 : ScalarFiber.shiftedTest (TensorScalarComponent.fieldIso σ.symm) X ⟶ AffineEtaleReduction.affine (A := E) (L.extendedComponentGroup D m E → E)).left := by
  rw [semilinearTargetSchemeAction_test, map_one]

/-- Entire retained target group products are preserved in their shifted test. -/
theorem semilinearTargetSchemeAction_mul (σ : E ≃ₐ[κ] E) (X : Over (Spec (.of E)))
    (p q : X ⟶ AffineEtaleReduction.affine (A := E) (L.extendedComponentGroup D m E → E)) :
    letI := L.semilinearTargetSchemeAction D m E X.left
    σ • (p*q).left =
      ((L.scalarTestTarget D m E σ.symm X p) * (L.scalarTestTarget D m E σ.symm X q)).left := by
  rw [semilinearTargetSchemeAction_test, map_mul]

/-- Both scalar projections retain the field twist of the target action. -/
theorem semilinearTargetSchemeAction_projection (σ : E ≃ₐ[κ] E) (X : Over (Spec (.of E)))
    (p : X ⟶ AffineEtaleReduction.affine (A := E) (L.extendedComponentGroup D m E → E)) :
    letI := L.semilinearTargetSchemeAction D m E X.left
    (σ • p.left) ≫ (AffineEtaleReduction.affine (A := E) (L.extendedComponentGroup D m E → E)).hom = X.hom ≫ (TensorScalarComponent.fieldIso σ.symm).hom := by
  rw [semilinearTargetSchemeAction_test]
  exact L.scalarTestTarget_projection D m E σ.symm X p

/-- Entire Pi equivariance under the source/TARGET actions on all schemes. -/
theorem semilinearSchemeAction_pi (S : Scheme.{u}) (σ : E ≃ₐ[κ] E)
    (p : S ⟶ (L.extendedGeometricGroup D m E).left) :
    letI := L.semilinearSourceSchemeAction D m E S
    letI := L.semilinearTargetSchemeAction D m E S
    σ • (p ≫ (L.functionGroupMap D m E).left) =
      (σ • p) ≫ (L.functionGroupMap D m E).left := by
  change (p ≫ (L.functionGroupMap D m E).left) ≫
    (L.functionScalarSchemeIso D m E σ.symm).hom =
    (p ≫ (L.scalarSchemeIso D m E σ.symm).hom) ≫ (L.functionGroupMap D m E).left
  rw [Category.assoc, ← functionGroupMap_scalar, Category.assoc]

/-- The whole target action is the same finite actor plus the inverse coefficient twist. -/
theorem semilinearTargetSchemeAction_finiteActor (S : Scheme.{u}) (σ : E ≃ₐ[κ] E)
    (p : S ⟶ (AffineEtaleReduction.affine (A := E) (L.extendedComponentGroup D m E → E)).left) :
    letI := L.semilinearTargetSchemeAction D m E S
    σ • p = p ≫ Spec.map (CommRingCat.ofHom (FiniteFunctionGroup.coefficientTwist
      (C := L.extendedComponentGroup D m E) σ.symm.toRingEquiv).toRingHom) ≫
      (L.finiteActorIso D m E (L.finiteRestriction D m E σ)).hom.left := by
  change p ≫ Spec.map (CommRingCat.ofHom (L.functionScalarRingEquiv D m E σ.symm).toRingHom) = _
  rw [functionScalarRingEquiv_finiteActor, AlgEquiv.symm_symm]
  change p ≫ Spec.map (CommRingCat.ofHom ((FiniteFunctionGroup.coefficientTwist
    (C := L.extendedComponentGroup D m E) σ.symm.toRingEquiv).toRingHom.comp
      (L.finiteActorAlgebra D m E (L.finiteRestriction D m E σ)).toRingHom)) = _
  rw [CommRingCat.ofHom_comp, Spec.map_comp]
  rfl

/-- Terminal TARGET scalar points retain identity. -/
theorem scalarTargetPoints_refl
    (p : ComponentPointGroup.Points (AffineEtaleReduction.affine (A := E) (L.extendedComponentGroup D m E → E))) :
    L.scalarTargetPoints D m E (AlgEquiv.refl : E ≃ₐ[κ] E) p = p := by
  apply Over.OverMorphism.ext
  rw [scalarTargetPoints_left, TensorScalarComponent.fieldIso_refl,
    functionScalarSchemeIso_refl_hom]
  simp only [Iso.refl_inv, Category.id_comp]
  exact Category.comp_id p.left

/-- Entire terminal TARGET points retain contravariant scalar composition. -/
theorem scalarTargetPoints_trans (σ τ : E ≃ₐ[κ] E)
    (p : ComponentPointGroup.Points (AffineEtaleReduction.affine (A := E) (L.extendedComponentGroup D m E → E))) :
    L.scalarTargetPoints D m E (σ.trans τ) p =
      L.scalarTargetPoints D m E σ (L.scalarTargetPoints D m E τ p) := by
  apply Over.OverMorphism.ext
  rw [scalarTargetPoints_left, scalarTargetPoints_left, scalarTargetPoints_left,
    TensorScalarComponent.fieldIso_trans, functionScalarSchemeIso_trans_hom]
  simp only [Iso.trans_inv, Category.assoc]

/-- Left action on the retained TARGET point group, after terminal normalization. -/
def galoisTargetPointAction :
    MulDistribMulAction (E ≃ₐ[κ] E)
      (ComponentPointGroup.Points (AffineEtaleReduction.affine (A := E) (L.extendedComponentGroup D m E → E))) where
  smul σ p := L.scalarTargetPoints D m E σ.symm p
  one_smul := L.scalarTargetPoints_refl D m E
  mul_smul σ τ p := by
    change L.scalarTargetPoints D m E ((τ.trans σ).symm) p = _
    have h : (τ.trans σ).symm = σ.symm.trans τ.symm := by
      ext a
      exact AlgEquiv.symm_trans_apply τ σ a
    rw [h, scalarTargetPoints_trans]
    rfl
  smul_one σ := (L.scalarTargetPoints D m E σ.symm).map_one
  smul_mul σ p q := (L.scalarTargetPoints D m E σ.symm).map_mul p q

/-- Terminal test normalization identifies the same source action, on whole points. -/
theorem semilinearSourceSchemeAction_terminal (σ : E ≃ₐ[κ] E)
    (p : ComponentPointGroup.Points (L.extendedGeometricGroup D m E)) :
    letI := L.semilinearSourceSchemeAction D m E (𝟙_ (Over (Spec (.of E)))).left
    letI := L.galoisPointAction D m E
    (σ • p).left = (TensorScalarComponent.fieldIso σ.symm).inv ≫ (σ • p.left) :=
  L.scalarPoints_left D m E σ.symm p

/-- Same whole target action is recovered by the canonical terminal test iso. -/
theorem semilinearTargetSchemeAction_terminal (σ : E ≃ₐ[κ] E)
    (p : ComponentPointGroup.Points (AffineEtaleReduction.affine (A := E) (L.extendedComponentGroup D m E → E))) :
    letI := L.semilinearTargetSchemeAction D m E (𝟙_ (Over (Spec (.of E)))).left
    letI := L.galoisTargetPointAction D m E
    (σ • p).left = (TensorScalarComponent.fieldIso σ.symm).inv ≫ (σ • p.left) :=
  L.scalarTargetPoints_left D m E σ.symm p

/-- Entire terminal Pi is equivariant for both retained group actions. -/
theorem galoisTargetPointAction_pi (σ : E ≃ₐ[κ] E)
    (p : ComponentPointGroup.Points (L.extendedGeometricGroup D m E)) :
    letI := L.galoisPointAction D m E
    letI := L.galoisTargetPointAction D m E
    σ • (p ≫ L.functionGroupMap D m E) =
      (σ • p) ≫ L.functionGroupMap D m E :=
  L.scalarTargetPoints_pi D m E σ.symm p

/-- Every Pi coefficient keeps its left class action label. -/
theorem scheme_galoisTargetPointAction_pi (σ : E ≃ₐ[κ] E)
    (p : ComponentPointGroup.Points (L.extendedGeometricGroup D m E))
    (f : L.extendedComponentGroup D m E → E) :
    letI := L.galoisTargetPointAction D m E
    ComponentAffine.fieldPointCoordinates (σ • (p ≫ L.functionGroupMap D m E)) f =
      f ((L.schemeGaloisComponentAction D m E).smul σ (ComponentPointGroup.projection _ p)) :=
  L.scheme_scalarTargetPoints_pi D m E σ.symm p f

/-- Whole source action commutes with the field inclusion on every underlying test. -/
theorem semilinearSourceSchemeAction_field (σ : K ≃ₐ[κ] K) (τ : E ≃ₐ[κ] E)
    (h : ∀ a, τ (algebraMap K E a) = algebraMap K E (σ a)) (S : Scheme.{u})
    (p : S ⟶ (L.extendedGeometricGroup D m E).left) :
    letI := L.semilinearSourceSchemeAction D m K S
    letI := L.semilinearSourceSchemeAction D m E S
    (τ • p) ≫ Spec.map (CommRingCat.ofHom (L.geometricScalarInclusion D m K E)) =
      σ • ((p ≫ Spec.map (CommRingCat.ofHom (L.geometricScalarInclusion D m K E))) : S ⟶ (L.extendedGeometricGroup D m K).left) := by
  change (p ≫ (L.scalarSchemeIso D m E τ.symm).hom) ≫ _ =
    (p ≫ _) ≫ (L.scalarSchemeIso D m K σ.symm).hom
  rw [Category.assoc, L.geometricScalarInclusion_spec D m K E σ.symm τ.symm
    (SemilinearTower.inverse_compatible σ τ h), Category.assoc]

/-- Whole target action commutes with the field inclusion on every underlying test. -/
theorem semilinearTargetSchemeAction_field (σ : K ≃ₐ[κ] K) (τ : E ≃ₐ[κ] E)
    (h : ∀ a, τ (algebraMap K E a) = algebraMap K E (σ a)) (S : Scheme.{u})
    (p : S ⟶ (AffineEtaleReduction.affine (A := E) (L.extendedComponentGroup D m E → E)).left) :
    letI := L.semilinearTargetSchemeAction D m K S
    letI := L.semilinearTargetSchemeAction D m E S
    (τ • p) ≫ Spec.map (CommRingCat.ofHom (L.functionScalarInclusion D m K E)) =
      σ • ((p ≫ Spec.map (CommRingCat.ofHom (L.functionScalarInclusion D m K E))) : S ⟶ (AffineEtaleReduction.affine (A := K) (L.extendedComponentGroup D m K → K)).left) := by
  change (p ≫ (L.functionScalarSchemeIso D m E τ.symm).hom) ≫ _ =
    (p ≫ _) ≫ (L.functionScalarSchemeIso D m K σ.symm).hom
  rw [Category.assoc, L.functionScalarInclusion_spec D m K E σ.symm τ.symm
    (SemilinearTower.inverse_compatible σ τ h), Category.assoc]

local instance schemeActionTargetTensorGroup : GrpObj (AffineEtaleReduction.affine (A := E)
    ((L.extendedComponentGroup D m K → K) ⊗[K] E)) :=
  GroupFiberNeighborhood.tensorGroup (A := K) (L.extendedComponentGroup D m K → K) E

/-- Target point extension hom, through same canonical tower/group inverse. -/
def targetTowerPointMap :
    ComponentPointGroup.Points (AffineEtaleReduction.affine (A := K) (L.extendedComponentGroup D m K → K)) →*
      ComponentPointGroup.Points (AffineEtaleReduction.affine (A := E) (L.extendedComponentGroup D m E → E)) := by
  letI : IsMonHom (L.functionTowerIso D m K E).symm.hom :=
    show IsMonHom (L.functionTowerIso D m K E).inv from L.functionTowerIso_inv_isMonHom D m K E
  exact (ScalarFiber.postIsoPoints (L.functionTowerIso D m K E).symm (𝟙_ _)).toMonoidHom.comp
    (ComponentClassField.extendPoint (k := K) (K := E))

/-- Entire intermediate projection of the target point extension hom. -/
theorem targetTowerPointMap_projection
    (p : ComponentPointGroup.Points (AffineEtaleReduction.affine (A := K) (L.extendedComponentGroup D m K → K))) :
    (L.targetTowerPointMap D m K E p).left ≫
      Spec.map (CommRingCat.ofHom (L.functionScalarInclusion D m K E)) =
    GroupFiberNeighborhood.scalarBaseMap (A := K) E ≫ p.left := by
  have hi : (L.functionTowerIso D m K E).hom.left ≫
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom (R := K) :
        (L.extendedComponentGroup D m K → K) →+* (L.extendedComponentGroup D m K → K) ⊗[K] E)) =
      Spec.map (CommRingCat.ofHom (L.functionScalarInclusion D m K E)) := by
    change Spec.map (CommRingCat.ofHom (L.functionTowerEquiv D m K E).toAlgHom.toRingHom) ≫ _ = _
    rw [← Spec.map_comp]
    rfl
  rw [← hi]
  change ((ComponentClassField.extendPoint (k := K) (K := E) p).left ≫
    (L.functionTowerIso D m K E).inv.left) ≫ (L.functionTowerIso D m K E).hom.left ≫ _ = _
  rw [← Category.assoc]
  change ((ComponentClassField.extendPoint (k := K) (K := E) p ≫ (L.functionTowerIso D m K E).inv) ≫
    (L.functionTowerIso D m K E).hom).left ≫ _ = _
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact ComponentClassField.extendPoint_fst p

/-- All target function coefficients retain the base-field inclusion values. -/
theorem targetTowerPointMap_coordinates
    (p : ComponentPointGroup.Points (AffineEtaleReduction.affine (A := K) (L.extendedComponentGroup D m K → K)))
    (f : L.extendedComponentGroup D m K → K) :
    ComponentAffine.fieldPointCoordinates (L.targetTowerPointMap D m K E p)
      (L.functionScalarInclusion D m K E f) =
    algebraMap K E (ComponentAffine.fieldPointCoordinates p f) := by
  have hv : CommRingCat.ofHom
      ((ComponentAffine.fieldPointCoordinates (L.targetTowerPointMap D m K E p)).toRingHom.comp
        (L.functionScalarInclusion D m K E)) =
    CommRingCat.ofHom ((algebraMap K E).comp (ComponentAffine.fieldPointCoordinates p).toRingHom) := by
    apply Spec.map_injective
    change Spec.map (CommRingCat.ofHom (L.functionScalarInclusion D m K E) ≫
      CommRingCat.ofHom (ComponentAffine.fieldPointCoordinates (L.targetTowerPointMap D m K E p)).toRingHom) =
      Spec.map (CommRingCat.ofHom (ComponentAffine.fieldPointCoordinates p).toRingHom ≫ CommRingCat.ofHom (algebraMap K E))
    rw [Spec.map_comp, Spec.map_comp, ComponentAffine.fieldPointCoordinates_spec, ComponentAffine.fieldPointCoordinates_spec]
    exact L.targetTowerPointMap_projection D m K E p
  exact congrArg (fun g : CommRingCat.of (L.extendedComponentGroup D m K → K) ⟶ CommRingCat.of E => g f) hv

/-- Same true target group point extension intertwines the left actions. -/
theorem galoisTargetPointAction_tower (σ : K ≃ₐ[κ] K) (τ : E ≃ₐ[κ] E)
    (h : ∀ a, τ (algebraMap K E a) = algebraMap K E (σ a))
    (p : ComponentPointGroup.Points (AffineEtaleReduction.affine (A := K) (L.extendedComponentGroup D m K → K))) :
    letI := L.galoisTargetPointAction D m K
    letI := L.galoisTargetPointAction D m E
    τ • L.targetTowerPointMap D m K E p =
      L.targetTowerPointMap D m K E (σ • p) := by
  apply (L.intermediateTargetTestPoints D m K E (𝟙_ _)).injective
  apply Over.OverMorphism.ext
  rw [intermediateTargetTestPoints_left, intermediateTargetTestPoints_left]
  let i := Spec.map (CommRingCat.ofHom (L.functionScalarInclusion D m K E))
  let q := L.targetTowerPointMap D m K E p
  change (L.scalarTargetPoints D m E τ.symm q).left ≫ i =
    (L.targetTowerPointMap D m K E (L.scalarTargetPoints D m K σ.symm p)).left ≫ i
  calc
    (L.scalarTargetPoints D m E τ.symm q).left ≫ i =
      (TensorScalarComponent.fieldIso τ.symm).inv ≫ q.left ≫
        (L.functionScalarSchemeIso D m E τ.symm).hom ≫ i := by
      rw [scalarTargetPoints_left]; simp only [Category.assoc]
    _ = (TensorScalarComponent.fieldIso τ.symm).inv ≫ q.left ≫ i ≫
        (L.functionScalarSchemeIso D m K σ.symm).hom := by
      rw [L.functionScalarInclusion_spec D m K E σ.symm τ.symm
        (SemilinearTower.inverse_compatible σ τ h)]
    _ = ((TensorScalarComponent.fieldIso τ.symm).inv ≫ GroupFiberNeighborhood.scalarBaseMap (A := K) E) ≫
        p.left ≫ (L.functionScalarSchemeIso D m K σ.symm).hom := by
      rw [← Category.assoc q.left i _, targetTowerPointMap_projection]
      simp only [Category.assoc]
    _ = GroupFiberNeighborhood.scalarBaseMap (A := K) E ≫
        (L.scalarTargetPoints D m K σ.symm p).left := by
      rw [SemilinearTowerPoint.inverse_field_square σ.symm τ.symm (SemilinearTower.inverse_compatible σ τ h),
        scalarTargetPoints_left]
      simp only [Category.assoc]
    _ = (L.targetTowerPointMap D m K E (L.scalarTargetPoints D m K σ.symm p)).left ≫ i :=
      (L.targetTowerPointMap_projection D m K E _).symm

/-- Entire Pi point extension square for same source/TARGET groups. -/
theorem targetTowerPointMap_pi
    (p : ComponentPointGroup.Points (L.extendedGeometricGroup D m K)) :
    L.targetTowerPointMap D m K E (p ≫ L.functionGroupMap D m K) =
      L.extendedGeometricTowerPointMap D m K E p ≫ L.functionGroupMap D m E := by
  apply (L.intermediateTargetTestPoints D m K E (𝟙_ _)).injective
  rw [intermediateTestPoints_pi]
  apply Over.OverMorphism.ext
  rw [intermediateTargetTestPoints_left]
  change (L.targetTowerPointMap D m K E (p ≫ L.functionGroupMap D m K)).left ≫ _ =
    (L.intermediateTestPoints D m K E (𝟙_ _) (L.extendedGeometricTowerPointMap D m K E p)).left ≫
      (L.functionGroupMap D m K).left
  rw [targetTowerPointMap_projection, intermediateTestPoints_left,
    extendedGeometricTowerPointMap_projection]
  rw [Over.comp_left, Category.assoc]

section ThreeFields
variable (T : Type u) [Field T] [Algebra (AlgebraicClosure κ) T] [Algebra K T] [Algebra E T]
  [IsScalarTower (AlgebraicClosure κ) K T] [IsScalarTower (AlgebraicClosure κ) E T] [IsScalarTower K E T]
local instance schemeActionTKappaAlgebra : Algebra κ T :=
  ((algebraMap (AlgebraicClosure κ) T).comp (algebraMap κ (AlgebraicClosure κ))).toAlgebra
local instance schemeActionTKappaTower : IsScalarTower κ (AlgebraicClosure κ) T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
local instance schemeActionTSourceRight : Algebra T (L.geometricComponentRing D m ⊗[AlgebraicClosure κ] T) := Algebra.TensorProduct.rightAlgebra
local instance schemeActionTSourceGroup : GrpObj (L.extendedGeometricGroup D m T) := L.extendedGeometricGroupObject D m T
local instance schemeActionTFieldCommRing : CommRing (L.residueFieldAlgebra D m T) :=
  L.residueFieldCommRing D m T
local instance schemeActionTFieldRight : Algebra T (L.residueFieldAlgebra D m T) := L.residueFieldAlgebraAlgebra D m T
local instance schemeActionTFieldGroup : GrpObj (L.fieldResidueObject D m T) := L.residueFieldGroup D m T
local instance schemeActionTTargetRight : Algebra T (L.componentFieldAlgebra D m T) := L.componentFieldAlgebraAlgebra D m T
local instance schemeActionTTargetModule : Module T (L.componentFieldAlgebra D m T) := by
  letI : Algebra T (L.componentFieldAlgebra D m T) := L.componentFieldAlgebraAlgebra D m T
  exact Algebra.toModule
local instance schemeActionTTargetGroup : GrpObj (AffineEtaleReduction.affine (A := T) (L.componentFieldAlgebra D m T)) :=
  L.componentFieldGroup D m T
local instance schemeActionTClassGroup : Group (L.extendedComponentGroup D m T) := L.extendedComponentGroupStructure D m T
local instance schemeActionTClassFinite : Finite (L.extendedComponentGroup D m T) := L.extendedComponentGroup_finite D m T
local instance schemeActionTClassFintype : Fintype (L.extendedComponentGroup D m T) := Fintype.ofFinite _
local instance schemeActionTClassDecidable : DecidableEq (L.extendedComponentGroup D m T) := Classical.decEq _

local instance schemeActionTFunctionAlgebra : Algebra T (L.extendedComponentGroup D m T → T) :=
  Function.algebra (L.extendedComponentGroup D m T) T

local instance schemeActionTOwnFieldGroup : GrpObj
    (AffineEtaleReduction.affine (A := T) (L.extendedComponentGroup D m T → T)) :=
  L.functionTargetGroup D m T

local instance schemeActionTResidueGroup : GrpObj
    (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) :=
  L.componentResidueGroupObject D m

local instance schemeActionKTTower : IsScalarTower κ K T :=
  IsScalarTower.of_algebraMap_eq (fun a => by
    change algebraMap (AlgebraicClosure κ) T (algebraMap κ (AlgebraicClosure κ) a) =
      algebraMap K T (algebraMap (AlgebraicClosure κ) K (algebraMap κ (AlgebraicClosure κ) a))
    exact IsScalarTower.algebraMap_apply (AlgebraicClosure κ) K T _)
local instance schemeActionETTower : IsScalarTower κ E T :=
  IsScalarTower.of_algebraMap_eq (fun a => by
    change algebraMap (AlgebraicClosure κ) T (algebraMap κ (AlgebraicClosure κ) a) =
      algebraMap E T (algebraMap (AlgebraicClosure κ) E (algebraMap κ (AlgebraicClosure κ) a))
    exact IsScalarTower.algebraMap_apply (AlgebraicClosure κ) E T _)

/-- Whole left action retains both projections through three fields. -/
theorem semilinearSourceSchemeAction_three_fields
    (σ : K ≃ₐ[κ] K) (τ : E ≃ₐ[κ] E) (υ : T ≃ₐ[κ] T)
    (hKE : ∀ a, τ (algebraMap K E a) = algebraMap K E (σ a))
    (hET : ∀ a, υ (algebraMap E T a) = algebraMap E T (τ a)) (S : Scheme.{u})
    (p : S ⟶ (L.extendedGeometricGroup D m T).left) :
    letI := L.semilinearSourceSchemeAction D m K S
    letI := L.semilinearSourceSchemeAction D m T S
    (υ • p) ≫ Spec.map (CommRingCat.ofHom (L.geometricScalarInclusion D m E T)) ≫
      Spec.map (CommRingCat.ofHom (L.geometricScalarInclusion D m K E)) =
    σ • ((p ≫ Spec.map (CommRingCat.ofHom (L.geometricScalarInclusion D m K T))) : S ⟶ (L.extendedGeometricGroup D m K).left) := by
  rw [L.intermediateSourceTestPoints_three_projection D m K E T]
  exact L.semilinearSourceSchemeAction_field D m K T σ υ
    (FieldTestTower.compatible_three_fields σ τ υ hKE hET) S p

/-- Whole target left action retains both projections through three fields. -/
theorem semilinearTargetSchemeAction_three_fields
    (σ : K ≃ₐ[κ] K) (τ : E ≃ₐ[κ] E) (υ : T ≃ₐ[κ] T)
    (hKE : ∀ a, τ (algebraMap K E a) = algebraMap K E (σ a))
    (hET : ∀ a, υ (algebraMap E T a) = algebraMap E T (τ a)) (S : Scheme.{u})
    (p : S ⟶ (AffineEtaleReduction.affine (A := T) (L.extendedComponentGroup D m T → T)).left) :
    letI := L.semilinearTargetSchemeAction D m K S
    letI := L.semilinearTargetSchemeAction D m T S
    (υ • p) ≫ Spec.map (CommRingCat.ofHom (L.functionScalarInclusion D m E T)) ≫
      Spec.map (CommRingCat.ofHom (L.functionScalarInclusion D m K E)) =
    σ • ((p ≫ Spec.map (CommRingCat.ofHom (L.functionScalarInclusion D m K T))) : S ⟶ (AffineEtaleReduction.affine (A := K) (L.extendedComponentGroup D m K → K)).left) := by
  rw [L.intermediateTargetTestPoints_three_projection D m K E T]
  exact L.semilinearTargetSchemeAction_field D m K T σ υ
    (FieldTestTower.compatible_three_fields σ τ υ hKE hET) S p

/-- Whole target point extension composes through the same three-field groups. -/
theorem targetTowerPointMap_comp
    (p : ComponentPointGroup.Points (AffineEtaleReduction.affine (A := K) (L.extendedComponentGroup D m K → K))) :
    L.targetTowerPointMap D m K T p =
      L.targetTowerPointMap D m E T (L.targetTowerPointMap D m K E p) := by
  apply (L.intermediateTargetTestPoints D m K T (𝟙_ _)).injective
  apply Over.OverMorphism.ext
  rw [intermediateTargetTestPoints_left, intermediateTargetTestPoints_left]
  rw [L.targetTowerPointMap_projection D m K T p]
  rw [← L.intermediateTargetTestPoints_three_projection D m K E T, ← Category.assoc,
    targetTowerPointMap_projection, Category.assoc, targetTowerPointMap_projection,
    ← Category.assoc, ComponentFieldGroup.scalarBaseMap_tower]

/-- Genuine terminal TARGET group action is coherent with direct/iterated field extension. -/
theorem galoisTargetPointAction_three_fields
    (σ : K ≃ₐ[κ] K) (τ : E ≃ₐ[κ] E) (υ : T ≃ₐ[κ] T)
    (hKE : ∀ a, τ (algebraMap K E a) = algebraMap K E (σ a))
    (hET : ∀ a, υ (algebraMap E T a) = algebraMap E T (τ a))
    (p : ComponentPointGroup.Points (AffineEtaleReduction.affine (A := K) (L.extendedComponentGroup D m K → K))) :
    letI := L.galoisTargetPointAction D m K
    letI := L.galoisTargetPointAction D m T
    υ • L.targetTowerPointMap D m K T p =
      L.targetTowerPointMap D m E T (L.targetTowerPointMap D m K E (σ • p)) := by
  rw [L.galoisTargetPointAction_tower D m K T σ υ
    (FieldTestTower.compatible_three_fields σ τ υ hKE hET)]
  exact L.targetTowerPointMap_comp D m K E T _
end ThreeFields

section Reflections
variable [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
/-- Every scalar fixes the same whole canonical reflected TARGET point under the left group action. -/
theorem galoisTargetPointAction_reflection (σ : E ≃ₐ[κ] E) (j : ℕ) (hj : j ∈ L.residualIndices D) :
    letI : Algebra A (AlgebraicClosure κ) := ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    letI := L.galoisTargetPointAction D m E
    let p := L.extendedGeometricPointMap D m E (L.reflectionGeometricGroupPoint D m j A
      (Algebra.ofId A _) (L.reflectionRepresentative D j hj)) ≫ L.functionGroupMap D m E
    σ • p = p :=
  L.scalarTargetPoints_reflection D m E σ.symm j hj
/-- Whole target field extension retains the same canonical reflected point. -/
theorem targetTowerPointMap_reflection (j : ℕ) (hj : j ∈ L.residualIndices D) :
    letI : Algebra A (AlgebraicClosure κ) := ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    let p := L.reflectionGeometricGroupPoint D m j A (Algebra.ofId A _) (L.reflectionRepresentative D j hj)
    L.targetTowerPointMap D m K E
      (L.extendedGeometricPointMap D m K p ≫ L.functionGroupMap D m K) =
      L.extendedGeometricPointMap D m E p ≫ L.functionGroupMap D m E := by
  letI : Algebra A (AlgebraicClosure κ) := ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  dsimp only
  rw [targetTowerPointMap_pi, extendedGeometricTowerPointMap_extendPoint]
end Reflections
end LocalDensityMass.BasedLattice
