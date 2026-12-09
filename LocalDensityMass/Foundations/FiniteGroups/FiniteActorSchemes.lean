import LocalDensityMass.Foundations.FiniteGroups.FiniteFunctionGroupActors
import LocalDensityMass.Foundations.FiniteGroups.FiniteRestrictionTowers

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
local instance finiteActorRingCommRing : CommRing (L.geometricComponentRing D m) := by
  letI : Algebra A (AlgebraicClosure κ) := ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  exact Algebra.TensorProduct.instCommRing
local instance finiteActorRingAlgebra : Algebra (AlgebraicClosure κ) (L.geometricComponentRing D m) :=
  L.geometricComponentRingAlgebra D m
local instance finiteActorResidueCommRing : CommRing (L.componentResidueRing D m) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  exact Algebra.TensorProduct.instCommRing
local instance finiteActorResidueAlgebra : Algebra κ (L.componentResidueRing D m) :=
  L.componentResidueRingAlgebra D m
variable (E : Type u) [Field E] [Algebra (AlgebraicClosure κ) E]
local instance finiteActorKappaAlgebra : Algebra κ E :=
  ((algebraMap (AlgebraicClosure κ) E).comp (algebraMap κ (AlgebraicClosure κ))).toAlgebra
local instance finiteActorKappaTower : IsScalarTower κ (AlgebraicClosure κ) E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
local instance finiteActorSourceRight : Algebra E (L.geometricComponentRing D m ⊗[AlgebraicClosure κ] E) := Algebra.TensorProduct.rightAlgebra
local instance finiteActorSourceGroup : GrpObj (L.extendedGeometricGroup D m E) := L.extendedGeometricGroupObject D m E
local instance finiteActorFieldCommRing : CommRing (L.residueFieldAlgebra D m E) :=
  L.residueFieldCommRing D m E
local instance finiteActorFieldRight : Algebra E (L.residueFieldAlgebra D m E) := L.residueFieldAlgebraAlgebra D m E
local instance finiteActorFieldGroup : GrpObj (L.fieldResidueObject D m E) := L.residueFieldGroup D m E
local instance finiteActorTargetRight : Algebra E (L.componentFieldAlgebra D m E) := L.componentFieldAlgebraAlgebra D m E
local instance finiteActorTargetModule : Module E (L.componentFieldAlgebra D m E) := by
  letI : Algebra E (L.componentFieldAlgebra D m E) := L.componentFieldAlgebraAlgebra D m E
  exact Algebra.toModule
local instance finiteActorTargetGroup : GrpObj (AffineEtaleReduction.affine (A := E) (L.componentFieldAlgebra D m E)) :=
  L.componentFieldGroup D m E
local instance finiteActorClassGroup : Group (L.extendedComponentGroup D m E) := L.extendedComponentGroupStructure D m E
local instance finiteActorClassFinite : Finite (L.extendedComponentGroup D m E) := L.extendedComponentGroup_finite D m E
local instance finiteActorClassFintype : Fintype (L.extendedComponentGroup D m E) := Fintype.ofFinite _
local instance finiteActorClassDecidable : DecidableEq (L.extendedComponentGroup D m E) := Classical.decEq _

local instance finiteActorFunctionAlgebra : Algebra E (L.extendedComponentGroup D m E → E) :=
  Function.algebra (L.extendedComponentGroup D m E) E

local instance finiteActorOwnFieldGroup : GrpObj
    (AffineEtaleReduction.affine (A := E) (L.extendedComponentGroup D m E → E)) :=
  L.functionTargetGroup D m E

local instance finiteActorResidueGroup : GrpObj
    (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) :=
  L.componentResidueGroupObject D m

/-- Same finite actor as an E-linear function-algebra automorphism. -/
def finiteActorAlgebra
    (γ : L.componentNormalField D m ≃ₐ[κ] L.componentNormalField D m) :
    (L.extendedComponentGroup D m E → E) ≃ₐ[E] (L.extendedComponentGroup D m E → E) :=
  FiniteFunctionGroup.actorAlgebra (L.schemeFiniteGaloisComponentRepresentation D m E γ)

/-- Target group automorphism, constructed from the full Hopf diagrams. -/
def finiteActorIso
    (γ : L.componentNormalField D m ≃ₐ[κ] L.componentNormalField D m) :
    AffineEtaleReduction.affine (A := E) (L.extendedComponentGroup D m E → E) ≅
      AffineEtaleReduction.affine (A := E) (L.extendedComponentGroup D m E → E) :=
  FiniteFunctionGroup.actorIso (L.schemeFiniteGaloisComponentRepresentation D m E γ)

theorem finiteActorIso_isMonHom
    (γ : L.componentNormalField D m ≃ₐ[κ] L.componentNormalField D m) :
    IsMonHom (L.finiteActorIso D m E γ).hom :=
  FiniteFunctionGroup.actorIso_isMonHom _

theorem finiteActorIso_inv_isMonHom
    (γ : L.componentNormalField D m ≃ₐ[κ] L.componentNormalField D m) :
    IsMonHom (L.finiteActorIso D m E γ).inv :=
  FiniteFunctionGroup.actorIso_inv_isMonHom _

/-- Every scheme test has the genuine finite-actor target point MulEquiv. -/
def finiteActorPoints
    (γ : L.componentNormalField D m ≃ₐ[κ] L.componentNormalField D m)
    (X : Over (Spec (.of E))) :
    (X ⟶ AffineEtaleReduction.affine (A := E) (L.extendedComponentGroup D m E → E)) ≃*
      (X ⟶ AffineEtaleReduction.affine (A := E) (L.extendedComponentGroup D m E → E)) :=
  FiniteFunctionGroup.actorPoints (L.schemeFiniteGaloisComponentRepresentation D m E γ) X

theorem finiteActorPoints_left
    (γ : L.componentNormalField D m ≃ₐ[κ] L.componentNormalField D m)
    (X : Over (Spec (.of E)))
    (p : X ⟶ AffineEtaleReduction.affine (A := E) (L.extendedComponentGroup D m E → E)) :
    (L.finiteActorPoints D m E γ X p).left =
      p.left ≫ Spec.map (CommRingCat.ofHom (L.finiteActorAlgebra D m E γ).toRingHom) := rfl

theorem finiteActorPoints_coordinates
    (γ : L.componentNormalField D m ≃ₐ[κ] L.componentNormalField D m)
    (X : Over (Spec (.of E)))
    (p : X ⟶ AffineEtaleReduction.affine (A := E) (L.extendedComponentGroup D m E → E)) :
    NaiveOrthogonal.affineOverHomEquiv (L.extendedComponentGroup D m E → E) X
      (L.finiteActorPoints D m E γ X p) =
    (NaiveOrthogonal.affineOverHomEquiv (L.extendedComponentGroup D m E → E) X p).comp
      (L.finiteActorAlgebra D m E γ).toAlgHom :=
  FiniteFunctionGroup.actorPoints_coordinates (L.schemeFiniteGaloisComponentRepresentation D m E γ) X p

theorem finiteActorIso_one :
    (L.finiteActorIso D m E 1).hom = 𝟙 _ := by
  change (FiniteFunctionGroup.actorIso (L.schemeFiniteGaloisComponentRepresentation D m E 1)).hom = _
  rw [map_one]
  exact FiniteFunctionGroup.actorIso_one

theorem finiteActorIso_mul
    (γ δ : L.componentNormalField D m ≃ₐ[κ] L.componentNormalField D m) :
    (L.finiteActorIso D m E (γ*δ)).hom =
      (L.finiteActorIso D m E δ).hom ≫ (L.finiteActorIso D m E γ).hom := by
  change (FiniteFunctionGroup.actorIso (L.schemeFiniteGaloisComponentRepresentation D m E (γ*δ))).hom = _
  rw [map_mul]
  exact FiniteFunctionGroup.actorIso_mul _ _

/-- Same finite representation realized on all target test point groups. -/
def finiteActorPointRepresentation (X : Over (Spec (.of E))) :
    (L.componentNormalField D m ≃ₐ[κ] L.componentNormalField D m) →*
      MulAut (X ⟶ AffineEtaleReduction.affine (A := E) (L.extendedComponentGroup D m E → E)) :=
  (FiniteFunctionGroup.actorPointRepresentation X).comp (L.schemeFiniteGaloisComponentRepresentation D m E)

/-- Inverse scalar convention determines the finite actor in every semilinear coefficient. -/
theorem finiteActorAlgebra_scalar_class (τ : E ≃ₐ[κ] E)
    (c : L.extendedComponentGroup D m E) :
    L.schemeFiniteGaloisComponentRepresentation D m E (L.finiteRestriction D m E τ.symm) c =
      L.scalarClassMulEquiv D m E τ c := by
  letI := L.schemeGaloisComponentAction D m E
  have h := L.finiteGaloisComponentRepresentation_factor D m E τ.symm c
  rw [scheme_galoisComponentAction_smul, AlgEquiv.symm_symm] at h
  exact h

/-- Entire recovered scalar map equals the inverse finite actor plus field twist. -/
theorem functionScalarRingEquiv_finiteActor (τ : E ≃ₐ[κ] E) :
    L.functionScalarRingEquiv D m E τ =
      (L.finiteActorAlgebra D m E (L.finiteRestriction D m E τ.symm)).toRingEquiv.trans
        (FiniteFunctionGroup.coefficientTwist τ.toRingEquiv) := by
  apply RingEquiv.ext
  intro f
  funext c
  rw [functionScalarRingEquiv_apply]
  change τ (f (L.scalarClassMulEquiv D m E τ c)) =
    τ (f (L.schemeFiniteGaloisComponentRepresentation D m E (L.finiteRestriction D m E τ.symm) c))
  rw [finiteActorAlgebra_scalar_class]

/-- Whole Pi ring diagram with the same finite actor and field twist. -/
theorem functionCoordinateMap_finiteActor (τ : E ≃ₐ[κ] E) :
    (L.scalarRingEquiv D m E τ).toRingHom.comp
      (L.functionCoordinateMap D m E).toRingHom =
    (L.functionCoordinateMap D m E).toRingHom.comp
      ((L.finiteActorAlgebra D m E (L.finiteRestriction D m E τ.symm)).toRingEquiv.trans
        (FiniteFunctionGroup.coefficientTwist τ.toRingEquiv)).toRingHom := by
  rw [← functionScalarRingEquiv_finiteActor]
  exact L.functionCoordinateMap_scalar D m E τ

/-- Entire scheme Pi square, retaining the E-linear actor and explicit coefficient twist. -/
theorem functionGroupMap_finiteActor (τ : E ≃ₐ[κ] E) :
    (L.scalarSchemeIso D m E τ).hom ≫ (L.functionGroupMap D m E).left =
      (L.functionGroupMap D m E).left ≫
        Spec.map (CommRingCat.ofHom (FiniteFunctionGroup.coefficientTwist
          (C := L.extendedComponentGroup D m E) τ.toRingEquiv).toRingHom) ≫
        (L.finiteActorIso D m E (L.finiteRestriction D m E τ.symm)).hom.left := by
  rw [functionGroupMap_scalar]
  change _ ≫ Spec.map (CommRingCat.ofHom (L.functionScalarRingEquiv D m E τ).toRingHom) = _
  rw [functionScalarRingEquiv_finiteActor]
  change _ ≫ Spec.map (CommRingCat.ofHom ((FiniteFunctionGroup.coefficientTwist
    (C := L.extendedComponentGroup D m E) τ.toRingEquiv).toRingHom.comp
      (L.finiteActorAlgebra D m E (L.finiteRestriction D m E τ.symm)).toRingHom)) = _
  rw [CommRingCat.ofHom_comp, Spec.map_comp]
  rfl

/-- The actor is over E. The coefficient twist retains precisely the base-field projection. -/
theorem finiteActorIso_projection
    (γ : L.componentNormalField D m ≃ₐ[κ] L.componentNormalField D m) :
    (L.finiteActorIso D m E γ).hom.left ≫
      (AffineEtaleReduction.affine (A := E) (L.extendedComponentGroup D m E → E)).hom =
    (AffineEtaleReduction.affine (A := E) (L.extendedComponentGroup D m E → E)).hom :=
  (L.finiteActorIso D m E γ).hom.w

/-- The coefficient twist retains the same field map in the full target projection. -/
theorem coefficientTwist_projection (τ : E ≃ₐ[κ] E) :
    Spec.map (CommRingCat.ofHom (FiniteFunctionGroup.coefficientTwist
      (C := L.extendedComponentGroup D m E) τ.toRingEquiv).toRingHom) ≫
      (AffineEtaleReduction.affine (A := E) (L.extendedComponentGroup D m E → E)).hom =
    (AffineEtaleReduction.affine (A := E) (L.extendedComponentGroup D m E → E)).hom ≫
      (TensorScalarComponent.fieldIso τ).hom :=
  SemilinearRecovery.scheme_projection _ τ (fun _ => rfl)

/-- Every point retains all Pi values under every finite target actor. -/
theorem finiteActorPoints_pi
    (γ : L.componentNormalField D m ≃ₐ[κ] L.componentNormalField D m)
    (p : ComponentPointGroup.Points (L.extendedGeometricGroup D m E))
    (f : L.extendedComponentGroup D m E → E) :
    ComponentAffine.fieldPointCoordinates (L.finiteActorPoints D m E γ (𝟙_ _)
      (p ≫ L.functionGroupMap D m E)) f =
    f (L.schemeFiniteGaloisComponentRepresentation D m E γ (ComponentPointGroup.projection _ p)) := by
  change ComponentAffine.fieldPointCoordinates ((p ≫ L.functionGroupMap D m E) ≫
    AffineEtaleReduction.affineMap (L.finiteActorAlgebra D m E γ).toAlgHom) f = _
  rw [ComponentAffine.fieldPointCoordinates_postcompose, functionGroupMap_point]
  rfl

/-- Every scheme test retains the whole Pi square with explicit field twist and finite actor. -/
theorem functionPoints_finiteActor (τ : E ≃ₐ[κ] E)
    (X : Over (Spec (.of E))) (p : X ⟶ L.extendedGeometricGroup D m E) :
    p.left ≫ (L.scalarSchemeIso D m E τ).hom ≫ (L.functionGroupMap D m E).left =
      (p.left ≫ (L.functionGroupMap D m E).left) ≫
        Spec.map (CommRingCat.ofHom (FiniteFunctionGroup.coefficientTwist
          (C := L.extendedComponentGroup D m E) τ.toRingEquiv).toRingHom) ≫
        (L.finiteActorIso D m E (L.finiteRestriction D m E τ.symm)).hom.left := by
  have h := congrArg (fun f => p.left ≫ f) (L.functionGroupMap_finiteActor D m E τ)
  simpa only [Category.assoc] using h

section Towers
variable (K : Type u) [Field K] [Algebra (AlgebraicClosure κ) K] [Algebra K E]
  [IsScalarTower (AlgebraicClosure κ) K E]
local instance finiteActorKappaK : Algebra κ K :=
  ((algebraMap (AlgebraicClosure κ) K).comp (algebraMap κ (AlgebraicClosure κ))).toAlgebra
local instance finiteActorRightK : Algebra K (L.geometricComponentRing D m ⊗[AlgebraicClosure κ] K) :=
  Algebra.TensorProduct.rightAlgebra
local instance finiteActorSourceGroupK : GrpObj (L.extendedGeometricGroup D m K) :=
  L.extendedGeometricGroupObject D m K
local instance finiteActorClassGroupK : Group (L.extendedComponentGroup D m K) :=
  L.extendedComponentGroupStructure D m K
local instance finiteActorClassFiniteK : Finite (L.extendedComponentGroup D m K) :=
  L.extendedComponentGroup_finite D m K
local instance finiteActorClassFintypeK : Fintype (L.extendedComponentGroup D m K) := Fintype.ofFinite _
local instance finiteActorClassDecidableK : DecidableEq (L.extendedComponentGroup D m K) := Classical.decEq _

omit [IsScalarTower (AlgebraicClosure κ) K E] in
/-- Every finite actor commutes with the entire scalar inclusion. -/
theorem finiteActorAlgebra_tower
    (γ : L.componentNormalField D m ≃ₐ[κ] L.componentNormalField D m) :
    (L.finiteActorAlgebra D m E γ).toRingHom.comp (L.functionScalarInclusion D m K E) =
      (L.functionScalarInclusion D m K E).comp (L.finiteActorAlgebra D m K γ).toRingHom := by
  apply RingHom.ext
  intro f
  funext c
  change L.functionScalarInclusion D m K E f
    (L.schemeFiniteGaloisComponentRepresentation D m E γ c) =
      L.functionScalarInclusion D m K E (L.finiteActorAlgebra D m K γ f) c
  rw [functionScalarInclusion_apply, functionScalarInclusion_apply]
  have h := L.finiteGaloisComponentRepresentation_tower D m K E γ
    ((L.componentClassTransition D m K E).symm c)
  rw [MulEquiv.apply_symm_apply] at h
  have hi := congrArg (L.componentClassTransition D m K E).symm h
  rw [MulEquiv.symm_apply_apply] at hi
  change algebraMap K E (f ((L.componentClassTransition D m K E).symm
    (L.schemeFiniteGaloisComponentRepresentation D m E γ c))) =
    algebraMap K E (f (L.schemeFiniteGaloisComponentRepresentation D m K γ
      ((L.componentClassTransition D m K E).symm c)))
  rw [hi]

omit [IsScalarTower (AlgebraicClosure κ) K E] in
/-- Complete contravariant Spec tower square for every finite actor, not just liftable ones. -/
theorem finiteActorIso_tower
    (γ : L.componentNormalField D m ≃ₐ[κ] L.componentNormalField D m) :
    (L.finiteActorIso D m E γ).hom.left ≫
      Spec.map (CommRingCat.ofHom (L.functionScalarInclusion D m K E)) =
    Spec.map (CommRingCat.ofHom (L.functionScalarInclusion D m K E)) ≫
      (L.finiteActorIso D m K γ).hom.left := by
  change Spec.map (CommRingCat.ofHom (L.finiteActorAlgebra D m E γ).toRingHom) ≫ _ =
    _ ≫ Spec.map (CommRingCat.ofHom (L.finiteActorAlgebra D m K γ).toRingHom)
  rw [← Spec.map_comp, ← Spec.map_comp]
  exact congrArg (fun f => Spec.map (CommRingCat.ofHom f))
    (L.finiteActorAlgebra_tower D m E K γ)
end Towers

section Reflections
variable [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
/-- Every finite actor fixes the whole canonical reflection target point. -/
theorem finiteActorPoints_reflection
    (γ : L.componentNormalField D m ≃ₐ[κ] L.componentNormalField D m)
    (j : ℕ) (hj : j ∈ L.residualIndices D) :
    letI : Algebra A (AlgebraicClosure κ) := ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    let p := L.extendedGeometricPointMap D m E (L.reflectionGeometricGroupPoint D m j A
      (Algebra.ofId A _) (L.reflectionRepresentative D j hj)) ≫ L.functionGroupMap D m E
    L.finiteActorPoints D m E γ (𝟙_ _) p = p := by
  letI : Algebra A (AlgebraicClosure κ) := ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  dsimp only
  apply SemilinearPointFamily.points_ext
  intro f
  change ComponentAffine.fieldPointCoordinates (_ ≫ AffineEtaleReduction.affineMap (L.finiteActorAlgebra D m E γ).toAlgHom) f = _
  rw [ComponentAffine.fieldPointCoordinates_postcompose, functionGroupMap_reflection]
  change f (L.schemeFiniteGaloisComponentRepresentation D m E γ
    (L.extendedReflectionComponentElement D m E j hj)) = f _
  rw [scheme_finiteGaloisComponentRepresentation_reflection]
end Reflections
end LocalDensityMass.BasedLattice
