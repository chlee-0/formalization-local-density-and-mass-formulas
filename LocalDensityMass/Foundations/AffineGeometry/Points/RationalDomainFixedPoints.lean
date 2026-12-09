import LocalDensityMass.Foundations.FlatDescent.RationalTargetPointDescent
import LocalDensityMass.Foundations.Representations.FiniteRepresentationFixedPoints

/-! Rational SOURCE fixed-point descent and Pi kernel correction.
Lang surjectivity remains an explicit separate obligation. -/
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
local instance rationalSourceRingCommRing : CommRing (L.geometricComponentRing D m) := by
  letI : Algebra A (AlgebraicClosure κ) := ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  exact Algebra.TensorProduct.instCommRing
local instance rationalSourceRingAlgebra : Algebra (AlgebraicClosure κ) (L.geometricComponentRing D m) :=
  L.geometricComponentRingAlgebra D m
local instance rationalSourceResidueCommRing : CommRing (L.componentResidueRing D m) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  exact Algebra.TensorProduct.instCommRing
local instance rationalSourceResidueAlgebra : Algebra κ (L.componentResidueRing D m) :=
  L.componentResidueRingAlgebra D m
variable (E : Type u) [Field E] [Algebra (AlgebraicClosure κ) E]
local instance rationalSourceKappaAlgebra : Algebra κ E :=
  ((algebraMap (AlgebraicClosure κ) E).comp (algebraMap κ (AlgebraicClosure κ))).toAlgebra
local instance rationalSourceKappaTower : IsScalarTower κ (AlgebraicClosure κ) E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
local instance rationalSourceSourceRight : Algebra E (L.geometricComponentRing D m ⊗[AlgebraicClosure κ] E) := Algebra.TensorProduct.rightAlgebra
local instance rationalSourceSourceGroup : GrpObj (L.extendedGeometricGroup D m E) := L.extendedGeometricGroupObject D m E
local instance rationalSourceFieldCommRing : CommRing (L.residueFieldAlgebra D m E) :=
  L.residueFieldCommRing D m E
local instance rationalSourceFieldRight : Algebra E (L.residueFieldAlgebra D m E) := L.residueFieldAlgebraAlgebra D m E
local instance rationalSourceFieldGroup : GrpObj (L.fieldResidueObject D m E) := L.residueFieldGroup D m E
local instance rationalSourceTargetRight : Algebra E (L.componentFieldAlgebra D m E) := L.componentFieldAlgebraAlgebra D m E
local instance rationalSourceTargetModule : Module E (L.componentFieldAlgebra D m E) := by
  letI : Algebra E (L.componentFieldAlgebra D m E) := L.componentFieldAlgebraAlgebra D m E
  exact Algebra.toModule
local instance rationalSourceTargetGroup : GrpObj (AffineEtaleReduction.affine (A := E) (L.componentFieldAlgebra D m E)) :=
  L.componentFieldGroup D m E
local instance rationalSourceClassGroup : Group (L.extendedComponentGroup D m E) := L.extendedComponentGroupStructure D m E
local instance rationalSourceClassFinite : Finite (L.extendedComponentGroup D m E) := L.extendedComponentGroup_finite D m E
local instance rationalSourceClassFintype : Fintype (L.extendedComponentGroup D m E) := Fintype.ofFinite _
local instance rationalSourceClassDecidable : DecidableEq (L.extendedComponentGroup D m E) := Classical.decEq _

local instance rationalSourceFunctionAlgebra : Algebra E (L.extendedComponentGroup D m E → E) :=
  Function.algebra (L.extendedComponentGroup D m E) E

local instance rationalSourceOwnFieldGroup : GrpObj
    (AffineEtaleReduction.affine (A := E) (L.extendedComponentGroup D m E → E)) :=
  L.functionTargetGroup D m E

local instance rationalSourceResidueGroup : GrpObj
    (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) :=
  L.componentResidueGroupObject D m

local instance rationalSourceInvariantGroup : GrpObj
    (AffineEtaleReduction.affine (A := κ) (L.invariantComponentAlgebra D m)) :=
  L.componentTargetGroup D m

local instance rationalSourceFieldModule : Module E (L.residueFieldAlgebra D m E) := by
  letI : Algebra E (L.residueFieldAlgebra D m E) := L.residueFieldAlgebraAlgebra D m E
  exact Algebra.toModule

/-- Left representation of the whole point group. No finite factor asserted. -/
def galoisSourcePointRepresentation : (E ≃ₐ[κ] E) →* MulAut
    (ComponentPointGroup.Points (L.extendedGeometricGroup D m E)) := by
  letI := L.galoisPointAction D m E
  exact MulDistribMulAction.toMulAut _ _

/-- Exact inverse-scalar convention retains the whole point map. -/
theorem galoisSourcePointRepresentation_apply (σ : E ≃ₐ[κ] E)
    (p : ComponentPointGroup.Points (L.extendedGeometricGroup D m E)) :
    L.galoisSourcePointRepresentation D m E σ p = L.scalarPoints D m E σ.symm p := rfl

/-- Same residue recovery preserves the entire field coordinate hom. -/
theorem residueRecoveryPoints_field_coordinates
    (q : ComponentPointGroup.Points (L.extendedGeometricGroup D m E)) :
    ComponentAffine.fieldPointCoordinates (L.residueRecoveryPoints D m E (𝟙_ _) q) =
      (ComponentAffine.fieldPointCoordinates q).comp (L.residueRecovery D m E).toAlgHom :=
  ComponentAffine.fieldPointCoordinates_postcompose q _

/-- Whole source recovery of a rational source extension. -/
theorem rationalSourcePointMap_recovery
    (p : ComponentPointGroup.Points (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m))) :
    L.residueRecoveryPoints D m E (𝟙_ _) (L.rationalSourcePointMap D m E p) =
      ComponentClassField.extendPoint (k := κ) (K := E) p :=
  (L.residueRecoveryPoints D m E (𝟙_ _)).apply_symm_apply _

/-- Faithful base-field extension detects entire κ-points. -/
theorem rationalSourcePointMap_injective : Function.Injective (L.rationalSourcePointMap D m E) := by
  intro p q h
  apply RationalPointScalar.extendPoint_injective (K := E)
  have hr := congrArg (L.residueRecoveryPoints D m E (𝟙_ _)) h
  rw [rationalSourcePointMap_recovery, rationalSourcePointMap_recovery] at hr
  exact hr

/-- Every κ-point is fixed by every left actor over any E. -/
theorem rationalSourcePointMap_fixed (σ : E ≃ₐ[κ] E)
    (p : ComponentPointGroup.Points (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m))) :
    L.galoisSourcePointRepresentation D m E σ (L.rationalSourcePointMap D m E p) =
      L.rationalSourcePointMap D m E p := by
  apply SemilinearPointFamily.points_ext
  intro z
  obtain ⟨w,rfl⟩ := (L.residueRecovery D m E).surjective z
  let f := (ComponentAffine.fieldPointCoordinates
    (L.galoisSourcePointRepresentation D m E σ (L.rationalSourcePointMap D m E p))).comp
    (L.residueRecovery D m E).toAlgHom
  let g := (ComponentAffine.fieldPointCoordinates (L.rationalSourcePointMap D m E p)).comp
    (L.residueRecovery D m E).toAlgHom
  induction w using TensorProduct.induction_on with
  | zero => exact (map_zero f).trans (map_zero g).symm
  | add x y hx hy =>
    exact (map_add f x y).trans ((congrArg₂ (· + ·) hx hy).trans (map_add g x y).symm)
  | tmul b a =>
    rw [galoisSourcePointRepresentation_apply, scalarPoints_coordinates,
      scalarRingEquiv_recovery, rationalSourcePointMap_coordinates,
      rationalSourcePointMap_coordinates, map_mul, AlgEquiv.symm_symm,
      AlgEquiv.apply_symm_apply, σ.commutes]

/-- Rational source hom into the fixed source subgroup. -/
def rationalSourceFixedMap :=
  (L.rationalSourcePointMap D m E).codRestrict
    (RepresentationFixedPoints.fixedSubgroup (L.galoisSourcePointRepresentation D m E))
    (fun p σ => L.rationalSourcePointMap_fixed D m E σ p)

/-- Every fixed point has fixed all residue coefficients. -/
theorem fixedSource_baseCoordinates
    (q : RepresentationFixedPoints.fixedSubgroup (L.galoisSourcePointRepresentation D m E))
    (b : L.componentResidueRing D m) (σ : E ≃ₐ[κ] E) :
    σ (RationalPointScalar.baseCoordinates (L.residueRecoveryPoints D m E (𝟙_ _) q.val) b) =
      RationalPointScalar.baseCoordinates (L.residueRecoveryPoints D m E (𝟙_ _) q.val) b := by
  change σ (ComponentAffine.fieldPointCoordinates (L.residueRecoveryPoints D m E (𝟙_ _) q.val)
    (b ⊗ₜ[κ] (1 : E))) =
    ComponentAffine.fieldPointCoordinates (L.residueRecoveryPoints D m E (𝟙_ _) q.val) (b ⊗ₜ[κ] (1 : E))
  rw [residueRecoveryPoints_field_coordinates]
  have h := congrArg (fun p => ComponentAffine.fieldPointCoordinates p
    (L.residueRecovery D m E (b ⊗ₜ[κ] (1 : E)))) (q.property σ)
  change ComponentAffine.fieldPointCoordinates (L.scalarPoints D m E σ.symm q.val)
    (L.residueRecovery D m E (b ⊗ₜ[κ] (1 : E))) = _ at h
  rw [scalarPoints_coordinates, scalarRingEquiv_recovery, map_one, AlgEquiv.symm_symm] at h
  exact h

section Closure
variable [IsAlgClosed E] [Algebra.IsAlgebraic κ E]
/-- Full coefficient descent constructs every rational source preimage of a fixed point. -/
theorem rationalSourceFixedMap_surjective : Function.Surjective (L.rationalSourceFixedMap D m E) := by
  intro q
  obtain ⟨p,hp⟩ := RationalPointScalar.fixed_coefficients_point_exists
    (L.residueRecoveryPoints D m E (𝟙_ _) q.val)
    (L.fixedSource_baseCoordinates D m E q)
  refine ⟨p, Subtype.ext ?_⟩
  apply (L.residueRecoveryPoints D m E (𝟙_ _)).injective
  change L.residueRecoveryPoints D m E (𝟙_ _) (L.rationalSourcePointMap D m E p) = _
  rw [rationalSourcePointMap_recovery]
  exact hp
end Closure

local instance rationalSourceClosureAlgebraic :
    @Algebra.IsAlgebraic κ (AlgebraicClosure κ) _ _ (rationalSourceKappaAlgebra (AlgebraicClosure κ)) := by
  have hAlg : rationalSourceKappaAlgebra (AlgebraicClosure κ) = (inferInstance : Algebra κ (AlgebraicClosure κ)) := by
    apply Algebra.algebra_ext
    intro a
    rfl
  rw [hAlg]
  exact AlgebraicClosure.isAlgebraic κ

/-- Same κ-rational group equals OLD-CLOSURE Galois-fixed points. -/
def rationalSourceClosureFixedEquiv :=
  MulEquiv.ofBijective (L.rationalSourceFixedMap D m (AlgebraicClosure κ))
    ⟨fun _ _ h => L.rationalSourcePointMap_injective D m (AlgebraicClosure κ) (congrArg Subtype.val h),
      L.rationalSourceFixedMap_surjective D m (AlgebraicClosure κ)⟩

/-- Whole-source Frobenius actor, with closure scalar values. -/
def frobeniusSourcePointActor :=
  L.galoisSourcePointRepresentation D m (AlgebraicClosure κ)
    (ClosureScalarLift.nativeAutomorphism (residueFrobenius (κ := κ)))

/-- Frobenius fixedness forces every source coefficient into κ. -/
theorem frobeniusFixedSource_baseCoordinates
    (q : RepresentationFixedPoints.automorphismFixedSubgroup (L.frobeniusSourcePointActor D m))
    (b : L.componentResidueRing D m) :
    letI : Algebra κ (AlgebraicClosure κ) := rationalSourceKappaAlgebra (AlgebraicClosure κ)
    letI : Module κ (AlgebraicClosure κ) := Algebra.toModule
    ∃ c : κ, algebraMap κ (AlgebraicClosure κ) c =
      RationalPointScalar.baseCoordinates (L.residueRecoveryPoints D m (AlgebraicClosure κ) (𝟙_ _) q.val) b := by
  letI : Algebra κ (AlgebraicClosure κ) := rationalSourceKappaAlgebra (AlgebraicClosure κ)
  letI : Module κ (AlgebraicClosure κ) := Algebra.toModule
  have h := congrArg (fun p => ComponentAffine.fieldPointCoordinates p
    (L.residueRecovery D m (AlgebraicClosure κ) (b ⊗ₜ[κ] (1 : AlgebraicClosure κ)))) q.property
  change ComponentAffine.fieldPointCoordinates (L.galoisSourcePointRepresentation D m (AlgebraicClosure κ)
    (ClosureScalarLift.nativeAutomorphism (residueFrobenius (κ := κ))) q.val) _ = _ at h
  rw [galoisSourcePointRepresentation_apply, scalarPoints_coordinates,
    scalarRingEquiv_recovery, map_one, AlgEquiv.symm_symm] at h
  change (ComponentAffine.fieldPointCoordinates q.val
    (L.residueRecovery D m (AlgebraicClosure κ) (b ⊗ₜ[κ] (1 : AlgebraicClosure κ)))) ^ Fintype.card κ = _ at h
  have hr := congrArg (fun φ => φ (b ⊗ₜ[κ] (1 : AlgebraicClosure κ)))
    (L.residueRecoveryPoints_field_coordinates D m (AlgebraicClosure κ) q.val)
  change RationalPointScalar.baseCoordinates (L.residueRecoveryPoints D m (AlgebraicClosure κ) (𝟙_ _) q.val) b = _ at hr
  rw [hr]
  exact FrobeniusDescent.pow_card_fixed κ _ h

/-- κ-source hom into the single-Frobenius fixed subgroup. -/
def rationalSourceFrobeniusFixedMap :=
  (L.rationalSourcePointMap D m (AlgebraicClosure κ)).codRestrict
    (RepresentationFixedPoints.automorphismFixedSubgroup (L.frobeniusSourcePointActor D m))
    (fun p => L.rationalSourcePointMap_fixed D m (AlgebraicClosure κ) _ p)

/-- Single Frobenius fixedness constructs the whole κ-point, with no Lang assumption. -/
theorem rationalSourceFrobeniusFixedMap_surjective :
    Function.Surjective (L.rationalSourceFrobeniusFixedMap D m) := by
  letI : Algebra κ (AlgebraicClosure κ) := rationalSourceKappaAlgebra (AlgebraicClosure κ)
  letI : Module κ (AlgebraicClosure κ) := Algebra.toModule
  intro q
  obtain ⟨p,hp⟩ := RationalPointScalar.fixed_coefficients_point_exists
    (L.residueRecoveryPoints D m (AlgebraicClosure κ) (𝟙_ _) q.val)
    (fun b σ => by
      obtain ⟨c,hc⟩ := L.frobeniusFixedSource_baseCoordinates D m q b
      rw [← hc, σ.commutes])
  refine ⟨p, Subtype.ext ?_⟩
  apply (L.residueRecoveryPoints D m (AlgebraicClosure κ) (𝟙_ _)).injective
  change L.residueRecoveryPoints D m (AlgebraicClosure κ) (𝟙_ _)
    (L.rationalSourcePointMap D m (AlgebraicClosure κ) p) = _
  rw [rationalSourcePointMap_recovery]
  exact hp

/-- Same rational group equals q-power Frobenius-fixed whole points. -/
def rationalSourceFrobeniusFixedEquiv :=
  MulEquiv.ofBijective (L.rationalSourceFrobeniusFixedMap D m)
    ⟨fun _ _ h => L.rationalSourcePointMap_injective D m (AlgebraicClosure κ) (congrArg Subtype.val h),
      L.rationalSourceFrobeniusFixedMap_surjective D m⟩

/-- Entire point of the fixed equivalence is the same scalar extension. -/
theorem rationalSourceFrobeniusFixedEquiv_apply
    (p : ComponentPointGroup.Points (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m))) :
    (L.rationalSourceFrobeniusFixedEquiv D m p).val = L.rationalSourcePointMap D m (AlgebraicClosure κ) p := rfl

end LocalDensityMass.BasedLattice
