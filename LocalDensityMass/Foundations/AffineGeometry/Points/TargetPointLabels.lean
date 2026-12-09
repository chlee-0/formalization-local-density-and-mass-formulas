import LocalDensityMass.Foundations.FiniteGroups.FiniteFunctionPointLabels
import LocalDensityMass.Foundations.FiniteGroups.TerminalFiniteFactor

/-! Class--terminal target point group equivalence, using function evaluations, with full Pi and Galois/finite actor laws. -/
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
local instance targetLabelRingCommRing : CommRing (L.geometricComponentRing D m) := by
  letI : Algebra A (AlgebraicClosure κ) := ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  exact Algebra.TensorProduct.instCommRing
local instance targetLabelRingAlgebra : Algebra (AlgebraicClosure κ) (L.geometricComponentRing D m) :=
  L.geometricComponentRingAlgebra D m
local instance targetLabelResidueCommRing : CommRing (L.componentResidueRing D m) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  exact Algebra.TensorProduct.instCommRing
local instance targetLabelResidueAlgebra : Algebra κ (L.componentResidueRing D m) :=
  L.componentResidueRingAlgebra D m
variable (E : Type u) [Field E] [Algebra (AlgebraicClosure κ) E]
local instance targetLabelKappaAlgebra : Algebra κ E :=
  ((algebraMap (AlgebraicClosure κ) E).comp (algebraMap κ (AlgebraicClosure κ))).toAlgebra
local instance targetLabelKappaTower : IsScalarTower κ (AlgebraicClosure κ) E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
local instance targetLabelSourceRight : Algebra E (L.geometricComponentRing D m ⊗[AlgebraicClosure κ] E) := Algebra.TensorProduct.rightAlgebra
local instance targetLabelSourceGroup : GrpObj (L.extendedGeometricGroup D m E) := L.extendedGeometricGroupObject D m E
local instance targetLabelFieldCommRing : CommRing (L.residueFieldAlgebra D m E) :=
  L.residueFieldCommRing D m E
local instance targetLabelFieldRight : Algebra E (L.residueFieldAlgebra D m E) := L.residueFieldAlgebraAlgebra D m E
local instance targetLabelFieldGroup : GrpObj (L.fieldResidueObject D m E) := L.residueFieldGroup D m E
local instance targetLabelTargetRight : Algebra E (L.componentFieldAlgebra D m E) := L.componentFieldAlgebraAlgebra D m E
local instance targetLabelTargetModule : Module E (L.componentFieldAlgebra D m E) := by
  letI : Algebra E (L.componentFieldAlgebra D m E) := L.componentFieldAlgebraAlgebra D m E
  exact Algebra.toModule
local instance targetLabelTargetGroup : GrpObj (AffineEtaleReduction.affine (A := E) (L.componentFieldAlgebra D m E)) :=
  L.componentFieldGroup D m E
local instance targetLabelClassGroup : Group (L.extendedComponentGroup D m E) := L.extendedComponentGroupStructure D m E
local instance targetLabelClassFinite : Finite (L.extendedComponentGroup D m E) := L.extendedComponentGroup_finite D m E
local instance targetLabelClassFintype : Fintype (L.extendedComponentGroup D m E) := Fintype.ofFinite _
local instance targetLabelClassDecidable : DecidableEq (L.extendedComponentGroup D m E) := Classical.decEq _

local instance targetLabelFunctionAlgebra : Algebra E (L.extendedComponentGroup D m E → E) :=
  Function.algebra (L.extendedComponentGroup D m E) E

local instance targetLabelOwnFieldGroup : GrpObj
    (AffineEtaleReduction.affine (A := E) (L.extendedComponentGroup D m E → E)) :=
  L.functionTargetGroup D m E

local instance targetLabelResidueGroup : GrpObj
    (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) :=
  L.componentResidueGroupObject D m

local instance targetLabelInvariantGroup : GrpObj
    (AffineEtaleReduction.affine (A := κ) (L.invariantComponentAlgebra D m)) :=
  L.componentTargetGroup D m

/-- Equivalence from components to every terminal TARGET point. -/
def targetPointClassEquiv : L.extendedComponentGroup D m E ≃*
    ComponentPointGroup.Points (AffineEtaleReduction.affine (A := E) (L.extendedComponentGroup D m E → E)) :=
  FiniteFunctionGroup.evaluationPointEquiv

/-- Full function evaluation of every component point. -/
theorem targetPointClassEquiv_coordinates (c : L.extendedComponentGroup D m E) :
    ComponentAffine.fieldPointCoordinates (L.targetPointClassEquiv D m E c) =
      Pi.evalAlgHom E (fun _ : L.extendedComponentGroup D m E => E) c :=
  FiniteFunctionGroup.evaluationPoint_coordinates c

/-- Every target point recovers its class and all function coefficients. -/
theorem targetPointClassEquiv_symm_coordinates
    (p : ComponentPointGroup.Points (AffineEtaleReduction.affine (A := E) (L.extendedComponentGroup D m E → E)))
    (f : L.extendedComponentGroup D m E → E) :
    ComponentAffine.fieldPointCoordinates p f = f ((L.targetPointClassEquiv D m E).symm p) :=
  FiniteFunctionGroup.evaluationPointEquiv_symm_coordinates p f

/-- Entire Pi point is evaluation at the same component projection. -/
theorem targetPointClassEquiv_pi
    (p : ComponentPointGroup.Points (L.extendedGeometricGroup D m E)) :
    L.targetPointClassEquiv D m E (ComponentPointGroup.projection _ p) =
      p ≫ L.functionGroupMap D m E := by
  apply SemilinearPointFamily.points_ext
  intro f
  rw [targetPointClassEquiv_coordinates, functionGroupMap_point]

/-- The inverse group equivalence recovers the entire component projection. -/
theorem targetPointClassEquiv_symm_pi
    (p : ComponentPointGroup.Points (L.extendedGeometricGroup D m E)) :
    (L.targetPointClassEquiv D m E).symm (p ≫ L.functionGroupMap D m E) =
      ComponentPointGroup.projection _ p := by
  rw [← targetPointClassEquiv_pi, MulEquiv.symm_apply_apply]

/-- Every retained finite scheme actor uses the same true component automorphism. -/
theorem targetPointClassEquiv_finiteActor
    (γ : L.componentNormalField D m ≃ₐ[κ] L.componentNormalField D m)
    (c : L.extendedComponentGroup D m E) :
    L.finiteActorPoints D m E γ (𝟙_ _) (L.targetPointClassEquiv D m E c) =
      L.targetPointClassEquiv D m E (L.schemeFiniteGaloisComponentRepresentation D m E γ c) :=
  FiniteFunctionGroup.evaluationPoint_actor _ c

/-- Left Galois actions on classes and true TARGET groups are equivariant. -/
theorem targetPointClassEquiv_galois (σ : E ≃ₐ[κ] E)
    (c : L.extendedComponentGroup D m E) :
    letI := L.schemeGaloisComponentAction D m E
    letI := L.galoisTargetPointAction D m E
    σ • L.targetPointClassEquiv D m E c = L.targetPointClassEquiv D m E (σ • c) := by
  rw [galoisTargetPointAction_finiteActor, targetPointClassEquiv_finiteActor,
    finiteGaloisComponentRepresentation_factor]

/-- The inverse retains Galois action on every point, not only Pi images. -/
theorem targetPointClassEquiv_symm_galois (σ : E ≃ₐ[κ] E)
    (p : ComponentPointGroup.Points (AffineEtaleReduction.affine (A := E) (L.extendedComponentGroup D m E → E))) :
    letI := L.schemeGaloisComponentAction D m E
    letI := L.galoisTargetPointAction D m E
    (L.targetPointClassEquiv D m E).symm (σ • p) =
      σ • (L.targetPointClassEquiv D m E).symm p := by
  letI := L.schemeGaloisComponentAction D m E
  letI := L.galoisTargetPointAction D m E
  apply (L.targetPointClassEquiv D m E).injective
  rw [MulEquiv.apply_symm_apply, ← targetPointClassEquiv_galois, MulEquiv.apply_symm_apply]

/-- All terminal TARGET points form a finite group, derived from labels. -/
theorem targetPoints_finite :
    Finite (ComponentPointGroup.Points (AffineEtaleReduction.affine (A := E) (L.extendedComponentGroup D m E → E))) :=
  Finite.of_surjective _ (L.targetPointClassEquiv D m E).surjective

/-- A full target point is Galois-fixed exactly when its label is fixed. -/
theorem targetPointClassEquiv_fixed_iff
    (p : ComponentPointGroup.Points (AffineEtaleReduction.affine (A := E) (L.extendedComponentGroup D m E → E))) :
    letI := L.schemeGaloisComponentAction D m E
    letI := L.galoisTargetPointAction D m E
    (∀ σ : E ≃ₐ[κ] E, σ • p = p) ↔
      ∀ σ : E ≃ₐ[κ] E, σ • (L.targetPointClassEquiv D m E).symm p =
        (L.targetPointClassEquiv D m E).symm p := by
  letI := L.schemeGaloisComponentAction D m E
  letI := L.galoisTargetPointAction D m E
  constructor
  · intro h σ
    rw [← targetPointClassEquiv_symm_galois, h σ]
  · intro h σ
    apply (L.targetPointClassEquiv D m E).symm.injective
    rw [targetPointClassEquiv_symm_galois, h σ]

/-- Galois-fixed point/component group comparison, using same representations. -/
def targetGaloisFixedEquiv :
    RepresentationFixedPoints.fixedSubgroup (L.schemeGaloisComponentRepresentation D m E) ≃*
      RepresentationFixedPoints.fixedSubgroup (L.galoisTargetPointRepresentation D m E) :=
  RepresentationFixedPoints.fixedEquiv _ _ (L.targetPointClassEquiv D m E)
    (L.targetPointClassEquiv_galois D m E)

/-- Fixed subgroup comparison for all finite actors, without choosing lifts. -/
def targetFiniteFixedEquiv :
    RepresentationFixedPoints.fixedSubgroup (L.schemeFiniteGaloisComponentRepresentation D m E) ≃*
      RepresentationFixedPoints.fixedSubgroup (L.finiteActorPointRepresentation D m E (𝟙_ _)) :=
  RepresentationFixedPoints.fixedEquiv _ _ (L.targetPointClassEquiv D m E)
    (L.targetPointClassEquiv_finiteActor D m E)

/-- Every fixed target point retains all function values at its fixed label. -/
theorem targetGaloisFixedEquiv_coordinates
    (c : RepresentationFixedPoints.fixedSubgroup (L.schemeGaloisComponentRepresentation D m E))
    (f : L.extendedComponentGroup D m E → E) :
    ComponentAffine.fieldPointCoordinates (L.targetGaloisFixedEquiv D m E c).val f = f c.val :=
  congrArg (fun φ => φ f) (L.targetPointClassEquiv_coordinates D m E c.val)

/-- Exact finite fixed-group cardinal comparison. No density/component-generation formula. -/
theorem targetGaloisFixedEquiv_card :
    Nat.card (RepresentationFixedPoints.fixedSubgroup (L.schemeGaloisComponentRepresentation D m E)) =
      Nat.card (RepresentationFixedPoints.fixedSubgroup (L.galoisTargetPointRepresentation D m E)) :=
  Nat.card_congr (L.targetGaloisFixedEquiv D m E).toEquiv
/-- All target points are images under the Pi point hom. -/
theorem functionPoints_surjective :
    Function.Surjective (L.functionPoints D m E (𝟙_ _)) := by
  intro q
  obtain ⟨c,hc⟩ := (L.targetPointClassEquiv D m E).surjective q
  obtain ⟨p,hp⟩ := Quotient.exists_rep c
  refine ⟨p, ?_⟩
  change p ≫ L.functionGroupMap D m E = q
  rw [← targetPointClassEquiv_pi]
  exact (congrArg (L.targetPointClassEquiv D m E) hp).trans hc

/-- The Pi point kernel is EXACTLY the retained component identity kernel. -/
theorem functionPoints_eq_one_iff
    (p : ComponentPointGroup.Points (L.extendedGeometricGroup D m E)) :
    L.functionPoints D m E (𝟙_ _) p = 1 ↔ ComponentPointGroup.projection _ p = 1 := by
  change p ≫ L.functionGroupMap D m E = 1 ↔ _
  rw [← targetPointClassEquiv_pi, ← (L.targetPointClassEquiv D m E).map_one]
  exact (L.targetPointClassEquiv D m E).injective.eq_iff

/-- Finite fixed TARGET point group, derived from the fixed component subgroup. -/
theorem targetGaloisFixedPoints_finite :
    Finite (RepresentationFixedPoints.fixedSubgroup (L.galoisTargetPointRepresentation D m E)) :=
  Finite.of_surjective _ (L.targetGaloisFixedEquiv D m E).surjective

section Towers
variable (K : Type u) [Field K] [Algebra (AlgebraicClosure κ) K]
  [Algebra K E] [IsScalarTower (AlgebraicClosure κ) K E]
local instance targetLabelKappaK : Algebra κ K :=
  ((algebraMap (AlgebraicClosure κ) K).comp (algebraMap κ (AlgebraicClosure κ))).toAlgebra
local instance targetLabelRightK : Algebra K (L.geometricComponentRing D m ⊗[AlgebraicClosure κ] K) :=
  Algebra.TensorProduct.rightAlgebra
local instance targetLabelSourceGroupK : GrpObj (L.extendedGeometricGroup D m K) :=
  L.extendedGeometricGroupObject D m K
local instance targetLabelClassGroupK : Group (L.extendedComponentGroup D m K) :=
  L.extendedComponentGroupStructure D m K
local instance targetLabelClassFiniteK : Finite (L.extendedComponentGroup D m K) :=
  L.extendedComponentGroup_finite D m K
local instance targetLabelClassFintypeK : Fintype (L.extendedComponentGroup D m K) := Fintype.ofFinite _
local instance targetLabelClassDecidableK : DecidableEq (L.extendedComponentGroup D m K) := Classical.decEq _
local instance targetLabelOwnFieldGroupK : GrpObj
    (AffineEtaleReduction.affine (A := K) (L.extendedComponentGroup D m K → K)) :=
  L.functionTargetGroup D m K


/-- True target point extension retains the same component transition on every label. -/
theorem targetPointClassEquiv_tower (c : L.extendedComponentGroup D m K) :
    L.targetTowerPointMap D m K E (L.targetPointClassEquiv D m K c) =
      L.targetPointClassEquiv D m E (L.componentClassTransition D m K E c) := by
  refine Quotient.inductionOn c ?_
  intro p
  change L.targetTowerPointMap D m K E
    (L.targetPointClassEquiv D m K (ComponentPointGroup.projection _ p)) =
    L.targetPointClassEquiv D m E
      (L.componentClassTransition D m K E (ComponentPointGroup.projection _ p))
  rw [targetPointClassEquiv_pi, targetTowerPointMap_pi,
    componentClassTransition_projection, targetPointClassEquiv_pi]

/-- Every extended target point recovers exactly its class transition. -/
theorem targetPointClassEquiv_symm_tower
    (p : ComponentPointGroup.Points (AffineEtaleReduction.affine (A := K) (L.extendedComponentGroup D m K → K))) :
    (L.targetPointClassEquiv D m E).symm (L.targetTowerPointMap D m K E p) =
      L.componentClassTransition D m K E ((L.targetPointClassEquiv D m K).symm p) := by
  apply (L.targetPointClassEquiv D m E).injective
  rw [MulEquiv.apply_symm_apply, ← targetPointClassEquiv_tower, MulEquiv.apply_symm_apply]
end Towers

section Reflections
variable [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
/-- Same reflection class evaluates to the whole canonical A-reflection TARGET point. -/
theorem targetPointClassEquiv_reflection (j : ℕ) (hj : j ∈ L.residualIndices D) :
    letI : Algebra A (AlgebraicClosure κ) := ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    L.targetPointClassEquiv D m E (L.extendedReflectionComponentElement D m E j hj) =
      L.extendedGeometricPointMap D m E (L.reflectionGeometricGroupPoint D m j A
        (Algebra.ofId A _) (L.reflectionRepresentative D j hj)) ≫ L.functionGroupMap D m E := by
  letI : Algebra A (AlgebraicClosure κ) := ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  exact L.targetPointClassEquiv_pi D m E _

/-- Canonical reflection class in the Galois-fixed component subgroup. -/
def fixedReflectionLabel (j : ℕ) (hj : j ∈ L.residualIndices D) :
    RepresentationFixedPoints.fixedSubgroup (L.schemeGaloisComponentRepresentation D m E) :=
  ⟨L.extendedReflectionComponentElement D m E j hj,
    fun σ => L.scheme_galoisComponentAction_reflection D m E σ j hj⟩

/-- The fixed subgroup equivalence preserves the whole canonical reflection TARGET point. -/
theorem targetGaloisFixedEquiv_reflection (j : ℕ) (hj : j ∈ L.residualIndices D) :
    letI : Algebra A (AlgebraicClosure κ) := ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    (L.targetGaloisFixedEquiv D m E (L.fixedReflectionLabel D m E j hj)).val =
      L.extendedGeometricPointMap D m E (L.reflectionGeometricGroupPoint D m j A
        (Algebra.ofId A _) (L.reflectionRepresentative D j hj)) ≫ L.functionGroupMap D m E :=
  L.targetPointClassEquiv_reflection D m E j hj
end Reflections
end LocalDensityMass.BasedLattice
