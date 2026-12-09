import LocalDensityMass.Foundations.FlatDescent.FiniteFunctionPointScalarRecovery
import LocalDensityMass.Foundations.Representations.SemilinearGroupSchemeActions

/-! The terminal TARGET action factors through the same
finite normal field and retained finite scheme actors, on every point. -/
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
local instance terminalFactorRingCommRing : CommRing (L.geometricComponentRing D m) := by
  letI : Algebra A (AlgebraicClosure κ) := ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  exact Algebra.TensorProduct.instCommRing
local instance terminalFactorRingAlgebra : Algebra (AlgebraicClosure κ) (L.geometricComponentRing D m) :=
  L.geometricComponentRingAlgebra D m
local instance terminalFactorResidueCommRing : CommRing (L.componentResidueRing D m) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  exact Algebra.TensorProduct.instCommRing
local instance terminalFactorResidueAlgebra : Algebra κ (L.componentResidueRing D m) :=
  L.componentResidueRingAlgebra D m
variable (E : Type u) [Field E] [Algebra (AlgebraicClosure κ) E]
local instance terminalFactorKappaAlgebra : Algebra κ E :=
  ((algebraMap (AlgebraicClosure κ) E).comp (algebraMap κ (AlgebraicClosure κ))).toAlgebra
local instance terminalFactorKappaTower : IsScalarTower κ (AlgebraicClosure κ) E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
local instance terminalFactorSourceRight : Algebra E (L.geometricComponentRing D m ⊗[AlgebraicClosure κ] E) := Algebra.TensorProduct.rightAlgebra
local instance terminalFactorSourceGroup : GrpObj (L.extendedGeometricGroup D m E) := L.extendedGeometricGroupObject D m E
local instance terminalFactorFieldCommRing : CommRing (L.residueFieldAlgebra D m E) :=
  L.residueFieldCommRing D m E
local instance terminalFactorFieldRight : Algebra E (L.residueFieldAlgebra D m E) := L.residueFieldAlgebraAlgebra D m E
local instance terminalFactorFieldGroup : GrpObj (L.fieldResidueObject D m E) := L.residueFieldGroup D m E
local instance terminalFactorTargetRight : Algebra E (L.componentFieldAlgebra D m E) := L.componentFieldAlgebraAlgebra D m E
local instance terminalFactorTargetModule : Module E (L.componentFieldAlgebra D m E) := by
  letI : Algebra E (L.componentFieldAlgebra D m E) := L.componentFieldAlgebraAlgebra D m E
  exact Algebra.toModule
local instance terminalFactorTargetGroup : GrpObj (AffineEtaleReduction.affine (A := E) (L.componentFieldAlgebra D m E)) :=
  L.componentFieldGroup D m E
local instance terminalFactorClassGroup : Group (L.extendedComponentGroup D m E) := L.extendedComponentGroupStructure D m E
local instance terminalFactorClassFinite : Finite (L.extendedComponentGroup D m E) := L.extendedComponentGroup_finite D m E
local instance terminalFactorClassFintype : Fintype (L.extendedComponentGroup D m E) := Fintype.ofFinite _
local instance terminalFactorClassDecidable : DecidableEq (L.extendedComponentGroup D m E) := Classical.decEq _

local instance terminalFactorFunctionAlgebra : Algebra E (L.extendedComponentGroup D m E → E) :=
  Function.algebra (L.extendedComponentGroup D m E) E

local instance terminalFactorOwnFieldGroup : GrpObj
    (AffineEtaleReduction.affine (A := E) (L.extendedComponentGroup D m E → E)) :=
  L.functionTargetGroup D m E

local instance terminalFactorResidueGroup : GrpObj
    (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) :=
  L.componentResidueGroupObject D m

local instance terminalFactorInvariantGroup : GrpObj
    (AffineEtaleReduction.affine (A := κ) (L.invariantComponentAlgebra D m)) :=
  L.componentTargetGroup D m

/-- Entire TARGET point coordinates retain the inverse field normalization. -/
theorem scalarTargetPoints_coordinates (τ : E ≃ₐ[κ] E)
    (p : ComponentPointGroup.Points (AffineEtaleReduction.affine (A := E) (L.extendedComponentGroup D m E → E)))
    (f : L.extendedComponentGroup D m E → E) :
    ComponentAffine.fieldPointCoordinates (L.scalarTargetPoints D m E τ p) f =
      τ.symm (ComponentAffine.fieldPointCoordinates p (L.functionScalarRingEquiv D m E τ f)) := by
  apply SemilinearRecovery.point_coordinates
  exact L.scalarTargetPoints_left D m E τ p

/-- Every terminal TARGET point has the same finite actor, with full coefficients. -/
theorem galoisTargetPointAction_finiteActor_coordinates (σ : E ≃ₐ[κ] E)
    (p : ComponentPointGroup.Points (AffineEtaleReduction.affine (A := E) (L.extendedComponentGroup D m E → E)))
    (f : L.extendedComponentGroup D m E → E) :
    letI := L.galoisTargetPointAction D m E
    ComponentAffine.fieldPointCoordinates (σ • p) f =
      ComponentAffine.fieldPointCoordinates p
        (L.finiteActorAlgebra D m E (L.finiteRestriction D m E σ) f) := by
  change ComponentAffine.fieldPointCoordinates (L.scalarTargetPoints D m E σ.symm p) f = _
  rw [scalarTargetPoints_coordinates, functionScalarRingEquiv_finiteActor]
  change σ.symm.symm (ComponentAffine.fieldPointCoordinates p
    (FiniteFunctionGroup.coefficientTwist σ.symm.toRingEquiv
      (L.finiteActorAlgebra D m E (L.finiteRestriction D m E σ.symm.symm) f))) = _
  have ht := FiniteFunctionGroup.point_coefficientTwist
    (ComponentAffine.fieldPointCoordinates p) σ.symm.toRingEquiv
    (L.finiteActorAlgebra D m E (L.finiteRestriction D m E σ.symm.symm) f)
  have hc := (congrArg (fun x : E => σ.symm.symm x) ht).trans
    (AlgEquiv.symm_apply_apply σ.symm _)
  simpa only [AlgEquiv.symm_symm] using hc

/-- Whole terminal group action equals the retained finite scheme actor on every point. -/
theorem galoisTargetPointAction_finiteActor (σ : E ≃ₐ[κ] E)
    (p : ComponentPointGroup.Points (AffineEtaleReduction.affine (A := E) (L.extendedComponentGroup D m E → E))) :
    letI := L.galoisTargetPointAction D m E
    σ • p = L.finiteActorPoints D m E (L.finiteRestriction D m E σ) (𝟙_ _) p := by
  apply SemilinearPointFamily.points_ext
  intro f
  rw [galoisTargetPointAction_finiteActor_coordinates]
  have h := ComponentAffine.fieldPointCoordinates_postcompose p
    (L.finiteActorAlgebra D m E (L.finiteRestriction D m E σ)).toAlgHom
  exact (congrArg (fun φ => φ f) h).symm

/-- Representation of the same terminal TARGET group action. -/
def galoisTargetPointRepresentation : (E ≃ₐ[κ] E) →* MulAut
    (ComponentPointGroup.Points (AffineEtaleReduction.affine (A := E) (L.extendedComponentGroup D m E → E))) := by
  letI := L.galoisTargetPointAction D m E
  exact MulDistribMulAction.toMulAut _ _

/-- Entire representation factors through the finite normal field and scheme actors. -/
theorem galoisTargetPointRepresentation_factor :
    L.galoisTargetPointRepresentation D m E =
      (L.finiteActorPointRepresentation D m E (𝟙_ _)).comp (L.finiteRestriction D m E) := by
  apply MonoidHom.ext
  intro σ
  apply MulEquiv.ext
  intro p
  exact L.galoisTargetPointAction_finiteActor D m E σ p

/-- Equal finite restrictions give equal entire TARGET point actions. -/
theorem galoisTargetPointAction_restriction_eq (σ τ : E ≃ₐ[κ] E)
    (h : L.finiteRestriction D m E σ = L.finiteRestriction D m E τ)
    (p : ComponentPointGroup.Points (AffineEtaleReduction.affine (A := E) (L.extendedComponentGroup D m E → E))) :
    letI := L.galoisTargetPointAction D m E
    σ • p = τ • p := by
  rw [galoisTargetPointAction_finiteActor, galoisTargetPointAction_finiteActor, h]

/-- Fixing all normal-field coefficients fixes every whole TARGET point. -/
theorem galoisTargetPointAction_fixed_coefficients (σ : E ≃ₐ[κ] E)
    (h : ∀ x : L.componentNormalField D m,
      σ (algebraMap (AlgebraicClosure κ) E (x : AlgebraicClosure κ)) =
        algebraMap (AlgebraicClosure κ) E (x : AlgebraicClosure κ))
    (p : ComponentPointGroup.Points (AffineEtaleReduction.affine (A := E) (L.extendedComponentGroup D m E → E))) :
    letI := L.galoisTargetPointAction D m E
    σ • p = p := by
  letI := L.galoisTargetPointAction D m E
  have he : L.finiteRestriction D m E σ = L.finiteRestriction D m E 1 := by
    rw [map_one]
    exact (L.finiteRestriction_eq_one_iff D m E σ).mpr h
  exact (L.galoisTargetPointAction_restriction_eq D m E σ 1 he p).trans (one_smul _ p)

/-- Entire Pi is equivariant for the same finite TARGET actor. -/
theorem galoisTargetFiniteActor_pi (σ : E ≃ₐ[κ] E)
    (p : ComponentPointGroup.Points (L.extendedGeometricGroup D m E)) :
    letI := L.galoisPointAction D m E
    L.finiteActorPoints D m E (L.finiteRestriction D m E σ) (𝟙_ _)
      (p ≫ L.functionGroupMap D m E) =
        (σ • p) ≫ L.functionGroupMap D m E := by
  rw [← galoisTargetPointAction_finiteActor]
  exact L.galoisTargetPointAction_pi D m E σ p

section Towers
variable (K : Type u) [Field K] [Algebra (AlgebraicClosure κ) K]
  [Algebra K E] [IsScalarTower (AlgebraicClosure κ) K E]
local instance terminalFactorKappaK : Algebra κ K :=
  ((algebraMap (AlgebraicClosure κ) K).comp (algebraMap κ (AlgebraicClosure κ))).toAlgebra
local instance terminalFactorRightK : Algebra K (L.geometricComponentRing D m ⊗[AlgebraicClosure κ] K) :=
  Algebra.TensorProduct.rightAlgebra
local instance terminalFactorSourceGroupK : GrpObj (L.extendedGeometricGroup D m K) :=
  L.extendedGeometricGroupObject D m K
local instance terminalFactorClassGroupK : Group (L.extendedComponentGroup D m K) :=
  L.extendedComponentGroupStructure D m K
local instance terminalFactorClassFiniteK : Finite (L.extendedComponentGroup D m K) :=
  L.extendedComponentGroup_finite D m K
local instance terminalFactorClassFintypeK : Fintype (L.extendedComponentGroup D m K) := Fintype.ofFinite _
local instance terminalFactorClassDecidableK : DecidableEq (L.extendedComponentGroup D m K) := Classical.decEq _
local instance terminalFactorOwnFieldGroupK : GrpObj
    (AffineEtaleReduction.affine (A := K) (L.extendedComponentGroup D m K → K)) :=
  L.functionTargetGroup D m K

/-- Every finite actor commutes with the TARGET point extension hom. -/
theorem finiteActorTargetPoint_tower
    (γ : L.componentNormalField D m ≃ₐ[κ] L.componentNormalField D m)
    (p : ComponentPointGroup.Points (AffineEtaleReduction.affine (A := K) (L.extendedComponentGroup D m K → K))) :
    L.finiteActorPoints D m E γ (𝟙_ _) (L.targetTowerPointMap D m K E p) =
      L.targetTowerPointMap D m K E (L.finiteActorPoints D m K γ (𝟙_ _) p) := by
  apply (L.intermediateTargetTestPoints D m K E (𝟙_ _)).injective
  apply Over.OverMorphism.ext
  rw [intermediateTargetTestPoints_left, intermediateTargetTestPoints_left,
    finiteActorPoints_left, targetTowerPointMap_projection,
    finiteActorPoints_left, Category.assoc]
  change (L.targetTowerPointMap D m K E p).left ≫
      (L.finiteActorIso D m E γ).hom.left ≫
        Spec.map (CommRingCat.ofHom (L.functionScalarInclusion D m K E)) = _
  rw [finiteActorIso_tower, ← Category.assoc, targetTowerPointMap_projection]
  rfl

/-- All coefficients of the finite actor tower use the base-field inclusion. -/
theorem finiteActorTargetPoint_tower_coordinates
    (γ : L.componentNormalField D m ≃ₐ[κ] L.componentNormalField D m)
    (p : ComponentPointGroup.Points (AffineEtaleReduction.affine (A := K) (L.extendedComponentGroup D m K → K)))
    (f : L.extendedComponentGroup D m K → K) :
    ComponentAffine.fieldPointCoordinates
      (L.finiteActorPoints D m E γ (𝟙_ _) (L.targetTowerPointMap D m K E p))
      (L.functionScalarInclusion D m K E f) =
    algebraMap K E (ComponentAffine.fieldPointCoordinates
      (L.finiteActorPoints D m K γ (𝟙_ _) p) f) := by
  rw [finiteActorTargetPoint_tower]
  exact L.targetTowerPointMap_coordinates D m K E _ f

variable (T : Type u) [Field T] [Algebra (AlgebraicClosure κ) T] [Algebra E T] [Algebra K T]
  [IsScalarTower (AlgebraicClosure κ) E T] [IsScalarTower (AlgebraicClosure κ) K T] [IsScalarTower K E T]
local instance terminalFactorKappaT : Algebra κ T :=
  ((algebraMap (AlgebraicClosure κ) T).comp (algebraMap κ (AlgebraicClosure κ))).toAlgebra
local instance terminalFactorRightT : Algebra T (L.geometricComponentRing D m ⊗[AlgebraicClosure κ] T) :=
  Algebra.TensorProduct.rightAlgebra
local instance terminalFactorSourceGroupT : GrpObj (L.extendedGeometricGroup D m T) :=
  L.extendedGeometricGroupObject D m T
local instance terminalFactorClassGroupT : Group (L.extendedComponentGroup D m T) :=
  L.extendedComponentGroupStructure D m T
local instance terminalFactorClassFiniteT : Finite (L.extendedComponentGroup D m T) :=
  L.extendedComponentGroup_finite D m T
local instance terminalFactorClassFintypeT : Fintype (L.extendedComponentGroup D m T) := Fintype.ofFinite _
local instance terminalFactorClassDecidableT : DecidableEq (L.extendedComponentGroup D m T) := Classical.decEq _
local instance terminalFactorOwnFieldGroupT : GrpObj
    (AffineEtaleReduction.affine (A := T) (L.extendedComponentGroup D m T → T)) :=
  L.functionTargetGroup D m T

/-- Every same finite actor respects whole direct and iterated three-field TARGET point recovery. -/
theorem finiteActorTargetPoint_three_fields
    (γ : L.componentNormalField D m ≃ₐ[κ] L.componentNormalField D m)
    (p : ComponentPointGroup.Points (AffineEtaleReduction.affine (A := K) (L.extendedComponentGroup D m K → K))) :
    L.finiteActorPoints D m T γ (𝟙_ _)
      (L.targetTowerPointMap D m E T (L.targetTowerPointMap D m K E p)) =
    L.targetTowerPointMap D m K T (L.finiteActorPoints D m K γ (𝟙_ _) p) := by
  rw [← L.targetTowerPointMap_comp D m K E T p]
  exact L.finiteActorTargetPoint_tower D m T K γ p

end Towers
end LocalDensityMass.BasedLattice
