import LocalDensityMass.Foundations.FlatDescent.RationalPointScalarDescent
import LocalDensityMass.Foundations.AffineGeometry.Points.TargetPointLabels

/-! Rational target group points descend from OLD-CLOSURE Galois-fixed
points through same invariant algebra and whole source recovery. -/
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
local instance rationalTargetRingCommRing : CommRing (L.geometricComponentRing D m) := by
  letI : Algebra A (AlgebraicClosure κ) := ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  exact Algebra.TensorProduct.instCommRing
local instance rationalTargetRingAlgebra : Algebra (AlgebraicClosure κ) (L.geometricComponentRing D m) :=
  L.geometricComponentRingAlgebra D m
local instance rationalTargetResidueCommRing : CommRing (L.componentResidueRing D m) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  exact Algebra.TensorProduct.instCommRing
local instance rationalTargetResidueAlgebra : Algebra κ (L.componentResidueRing D m) :=
  L.componentResidueRingAlgebra D m
variable (E : Type u) [Field E] [Algebra (AlgebraicClosure κ) E]
local instance rationalTargetKappaAlgebra : Algebra κ E :=
  ((algebraMap (AlgebraicClosure κ) E).comp (algebraMap κ (AlgebraicClosure κ))).toAlgebra
local instance rationalTargetKappaTower : IsScalarTower κ (AlgebraicClosure κ) E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
local instance rationalTargetSourceRight : Algebra E (L.geometricComponentRing D m ⊗[AlgebraicClosure κ] E) := Algebra.TensorProduct.rightAlgebra
local instance rationalTargetSourceGroup : GrpObj (L.extendedGeometricGroup D m E) := L.extendedGeometricGroupObject D m E
local instance rationalTargetFieldCommRing : CommRing (L.residueFieldAlgebra D m E) :=
  L.residueFieldCommRing D m E
local instance rationalTargetFieldRight : Algebra E (L.residueFieldAlgebra D m E) := L.residueFieldAlgebraAlgebra D m E
local instance rationalTargetFieldGroup : GrpObj (L.fieldResidueObject D m E) := L.residueFieldGroup D m E
local instance rationalTargetTargetRight : Algebra E (L.componentFieldAlgebra D m E) := L.componentFieldAlgebraAlgebra D m E
local instance rationalTargetTargetModule : Module E (L.componentFieldAlgebra D m E) := by
  letI : Algebra E (L.componentFieldAlgebra D m E) := L.componentFieldAlgebraAlgebra D m E
  exact Algebra.toModule
local instance rationalTargetTargetGroup : GrpObj (AffineEtaleReduction.affine (A := E) (L.componentFieldAlgebra D m E)) :=
  L.componentFieldGroup D m E
local instance rationalTargetClassGroup : Group (L.extendedComponentGroup D m E) := L.extendedComponentGroupStructure D m E
local instance rationalTargetClassFinite : Finite (L.extendedComponentGroup D m E) := L.extendedComponentGroup_finite D m E
local instance rationalTargetClassFintype : Fintype (L.extendedComponentGroup D m E) := Fintype.ofFinite _
local instance rationalTargetClassDecidable : DecidableEq (L.extendedComponentGroup D m E) := Classical.decEq _

local instance rationalTargetFunctionAlgebra : Algebra E (L.extendedComponentGroup D m E → E) :=
  Function.algebra (L.extendedComponentGroup D m E) E

local instance rationalTargetOwnFieldGroup : GrpObj
    (AffineEtaleReduction.affine (A := E) (L.extendedComponentGroup D m E → E)) :=
  L.functionTargetGroup D m E

local instance rationalTargetResidueGroup : GrpObj
    (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) :=
  L.componentResidueGroupObject D m

local instance rationalTargetInvariantGroup : GrpObj
    (AffineEtaleReduction.affine (A := κ) (L.invariantComponentAlgebra D m)) :=
  L.componentTargetGroup D m

/-- Point extension of same κ-target, through recovery. -/
def rationalTargetPointMap :
    ComponentPointGroup.Points (AffineEtaleReduction.affine (A := κ) (L.invariantComponentAlgebra D m)) →*
      ComponentPointGroup.Points (AffineEtaleReduction.affine (A := E) (L.extendedComponentGroup D m E → E)) :=
  (L.functionRecoveryPoints D m E (𝟙_ _)).symm.toMonoidHom.comp
    (ComponentClassField.extendPoint (k := κ) (K := E) (R := L.invariantComponentAlgebra D m))

/-- Entire recovered rational point equals the true scalar point extension. -/
theorem rationalTargetPointMap_recovery
    (p : ComponentPointGroup.Points (AffineEtaleReduction.affine (A := κ) (L.invariantComponentAlgebra D m))) :
    L.functionRecoveryPoints D m E (𝟙_ _) (L.rationalTargetPointMap D m E p) =
      ComponentClassField.extendPoint (k := κ) (K := E) p :=
  (L.functionRecoveryPoints D m E (𝟙_ _)).apply_symm_apply _

/-- Complete recovery point coefficients retain same function hom. -/
theorem functionRecoveryPoints_field_coordinates
    (q : ComponentPointGroup.Points (AffineEtaleReduction.affine (A := E) (L.extendedComponentGroup D m E → E))) :
    ComponentAffine.fieldPointCoordinates (L.functionRecoveryPoints D m E (𝟙_ _) q) =
      (ComponentAffine.fieldPointCoordinates q).comp (L.componentRecovery D m E).toAlgHom :=
  ComponentAffine.fieldPointCoordinates_postcompose q _

/-- All invariant and field coefficients of the rational target extension. -/
theorem rationalTargetPointMap_coordinates
    (p : ComponentPointGroup.Points (AffineEtaleReduction.affine (A := κ) (L.invariantComponentAlgebra D m)))
    (b : L.invariantComponentAlgebra D m) (a : E) :
    ComponentAffine.fieldPointCoordinates (L.rationalTargetPointMap D m E p)
      (L.componentRecovery D m E (b ⊗ₜ[κ] a)) =
        a * algebraMap κ E (ComponentAffine.fieldPointCoordinates p b) := by
  have h := L.functionRecoveryPoints_field_coordinates D m E (L.rationalTargetPointMap D m E p)
  rw [rationalTargetPointMap_recovery] at h
  have hv := congrArg (fun φ => φ (b ⊗ₜ[κ] a)) h
  exact hv.symm.trans (RationalPointScalar.extendPoint_tmul p b a)

/-- Both full recovery/inclusion projections of same rational target point. -/
theorem rationalTargetPointMap_projection
    (p : ComponentPointGroup.Points (AffineEtaleReduction.affine (A := κ) (L.invariantComponentAlgebra D m))) :
    (L.rationalTargetPointMap D m E p).left ≫
      (L.functionRecoveryIso D m E).hom.left ≫
        Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom :
          L.invariantComponentAlgebra D m →+* L.componentFieldAlgebra D m E)) =
      GroupFiberNeighborhood.scalarBaseMap (A := κ) E ≫ p.left := by
  have h := congrArg (fun q => q.left) (L.rationalTargetPointMap_recovery D m E p)
  change (L.rationalTargetPointMap D m E p).left ≫
    (L.functionRecoveryIso D m E).hom.left = _ at h
  rw [← Category.assoc, h]
  exact ComponentClassField.extendPoint_fst p

/-- Faithful scalars and same recovery detect whole rational target points. -/
theorem rationalTargetPointMap_injective : Function.Injective (L.rationalTargetPointMap D m E) := by
  intro p q h
  apply RationalPointScalar.extendPoint_injective (K := E)
  have hr := congrArg (L.functionRecoveryPoints D m E (𝟙_ _)) h
  rw [rationalTargetPointMap_recovery, rationalTargetPointMap_recovery] at hr
  exact hr

/-- Every κ-target rational point is fixed by the left action. -/
theorem rationalTargetPointMap_fixed (σ : E ≃ₐ[κ] E)
    (p : ComponentPointGroup.Points (AffineEtaleReduction.affine (A := κ) (L.invariantComponentAlgebra D m))) :
    letI := L.galoisTargetPointAction D m E
    σ • L.rationalTargetPointMap D m E p = L.rationalTargetPointMap D m E p := by
  apply SemilinearPointFamily.points_ext
  intro f
  obtain ⟨z,rfl⟩ := (L.componentRecovery D m E).surjective f
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b a =>
    change ComponentAffine.fieldPointCoordinates
      (L.scalarTargetPoints D m E σ.symm (L.rationalTargetPointMap D m E p))
      (L.componentRecovery D m E (b ⊗ₜ[κ] a)) = _
    rw [scalarTargetPoints_coordinates, functionScalarRingEquiv_recovery,
      rationalTargetPointMap_coordinates, rationalTargetPointMap_coordinates,
      map_mul, AlgEquiv.symm_symm, AlgEquiv.apply_symm_apply, σ.commutes]

/-- κ-point extension through same residue recovery groups. -/
def rationalSourcePointMap :
    ComponentPointGroup.Points (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) →*
      ComponentPointGroup.Points (L.extendedGeometricGroup D m E) :=
  (L.residueRecoveryPoints D m E (𝟙_ _)).symm.toMonoidHom.comp
    (ComponentClassField.extendPoint (k := κ) (K := E) (R := L.componentResidueRing D m))

/-- Every source/residue and field coefficient of same rational source extension. -/
theorem rationalSourcePointMap_coordinates
    (p : ComponentPointGroup.Points (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)))
    (b : L.componentResidueRing D m) (a : E) :
    ComponentAffine.fieldPointCoordinates (L.rationalSourcePointMap D m E p)
      (L.residueRecovery D m E (b ⊗ₜ[κ] a)) =
        a * algebraMap κ E (ComponentAffine.fieldPointCoordinates p b) := by
  have h : ComponentAffine.fieldPointCoordinates
      (L.residueRecoveryPoints D m E (𝟙_ _) (L.rationalSourcePointMap D m E p)) =
      (ComponentAffine.fieldPointCoordinates (L.rationalSourcePointMap D m E p)).comp
        (L.residueRecovery D m E).toAlgHom :=
    ComponentAffine.fieldPointCoordinates_postcompose _ _
  have hr : L.residueRecoveryPoints D m E (𝟙_ _) (L.rationalSourcePointMap D m E p) =
      ComponentClassField.extendPoint (k := κ) (K := E) p :=
    (L.residueRecoveryPoints D m E (𝟙_ _)).apply_symm_apply _
  rw [hr] at h
  exact (congrArg (fun φ => φ (b ⊗ₜ[κ] a)) h).symm.trans (RationalPointScalar.extendPoint_tmul p b a)

/-- Entire κ-Pi/Pi point square for rational source and target extensions. -/
theorem rationalPointMap_pi
    (p : ComponentPointGroup.Points (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m))) :
    L.rationalTargetPointMap D m E (L.residueComponentSchemePointsMap D m (𝟙_ _) p) =
      L.rationalSourcePointMap D m E p ≫ L.functionGroupMap D m E := by
  apply SemilinearPointFamily.points_ext
  intro f
  obtain ⟨z,rfl⟩ := (L.componentRecovery D m E).surjective f
  let q : ComponentPointGroup.Points
      (AffineEtaleReduction.affine (A := κ) (L.invariantComponentAlgebra D m)) :=
    L.residueComponentSchemePointsMap D m (𝟙_ _) p
  have hq : ComponentAffine.fieldPointCoordinates q =
      (ComponentAffine.fieldPointCoordinates p).comp (L.residueComponentCoordinateMap D m) :=
    ComponentAffine.fieldPointCoordinates_postcompose p (L.residueComponentCoordinateMap D m)
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b a =>
    have h0 := L.rationalTargetPointMap_coordinates D m E q b a
    have h1 := congrArg (fun φ => a * algebraMap κ E (φ b)) hq
    refine h0.trans (h1.trans ?_)
    change a * algebraMap κ E (ComponentAffine.fieldPointCoordinates p (L.residueComponentCoordinateMap D m b)) =
      ComponentAffine.fieldPointCoordinates (_ ≫ AffineEtaleReduction.affineMap (L.functionCoordinateMap D m E))
        (L.componentRecovery D m E (b ⊗ₜ[κ] a))
    rw [ComponentAffine.fieldPointCoordinates_postcompose]
    change _ = ComponentAffine.fieldPointCoordinates (L.rationalSourcePointMap D m E p)
      (L.functionCoordinateMap D m E (L.componentRecovery D m E (b ⊗ₜ[κ] a)))
    rw [functionCoordinateMap_square, fieldComponentCoordinateMap_tmul,
      rationalSourcePointMap_coordinates]

local instance rationalTargetPointGroup : Group
    (ComponentPointGroup.Points (AffineEtaleReduction.affine (A := E) (L.extendedComponentGroup D m E → E))) :=
  inferInstance
local instance rationalTargetFixedPointGroup : Group
    (RepresentationFixedPoints.fixedSubgroup (L.galoisTargetPointRepresentation D m E)) :=
  Subgroup.toGroup _

/-- Rational extension hom into the Galois-fixed target subgroup. -/
def rationalTargetFixedMap :=
  (L.rationalTargetPointMap D m E).codRestrict
    (RepresentationFixedPoints.fixedSubgroup (L.galoisTargetPointRepresentation D m E))
    (fun p σ => L.rationalTargetPointMap_fixed D m E σ p)

/-- Rational point extension detects equality also inside the fixed subgroup. -/
theorem rationalTargetFixedMap_injective : Function.Injective (L.rationalTargetFixedMap D m E) := by
  intro p q h
  exact L.rationalTargetPointMap_injective D m E (congrArg Subtype.val h)

/-- Complete recovered invariant coefficients of a Galois-fixed target point. -/
theorem fixedTarget_baseCoordinates
    (q : RepresentationFixedPoints.fixedSubgroup (L.galoisTargetPointRepresentation D m E))
    (b : L.invariantComponentAlgebra D m) (σ : E ≃ₐ[κ] E) :
    σ (RationalPointScalar.baseCoordinates (L.functionRecoveryPoints D m E (𝟙_ _) q.val) b) =
      RationalPointScalar.baseCoordinates (L.functionRecoveryPoints D m E (𝟙_ _) q.val) b := by
  change σ (ComponentAffine.fieldPointCoordinates (L.functionRecoveryPoints D m E (𝟙_ _) q.val)
    (b ⊗ₜ[κ] (1 : E))) =
    ComponentAffine.fieldPointCoordinates (L.functionRecoveryPoints D m E (𝟙_ _) q.val) (b ⊗ₜ[κ] (1 : E))
  rw [functionRecoveryPoints_field_coordinates]
  have h := congrArg (fun p => ComponentAffine.fieldPointCoordinates p
    (L.componentRecovery D m E (b ⊗ₜ[κ] (1 : E)))) (q.property σ)
  change ComponentAffine.fieldPointCoordinates (L.scalarTargetPoints D m E σ.symm q.val)
    (L.componentRecovery D m E (b ⊗ₜ[κ] (1 : E))) = _ at h
  rw [scalarTargetPoints_coordinates, functionScalarRingEquiv_recovery,
    map_one, AlgEquiv.symm_symm] at h
  exact h

section Closure
variable [IsAlgClosed E] [Algebra.IsAlgebraic κ E]
/-- OLD-CLOSURE fixedness constructs every κ-target rational point internally. -/
theorem rationalTargetFixedMap_surjective : Function.Surjective (L.rationalTargetFixedMap D m E) := by
  intro q
  obtain ⟨p,hp⟩ := RationalPointScalar.fixed_coefficients_point_exists
    (L.functionRecoveryPoints D m E (𝟙_ _) q.val)
    (L.fixedTarget_baseCoordinates D m E q)
  refine ⟨p, Subtype.ext ?_⟩
  apply (L.functionRecoveryPoints D m E (𝟙_ _)).injective
  change L.functionRecoveryPoints D m E (𝟙_ _) (L.rationalTargetPointMap D m E p) = _
  rw [rationalTargetPointMap_recovery]
  exact hp
end Closure

local instance rationalTargetClosureAlgebraic :
    @Algebra.IsAlgebraic κ (AlgebraicClosure κ) _ _
      (rationalTargetKappaAlgebra (AlgebraicClosure κ)) := by
  have hAlg : rationalTargetKappaAlgebra (AlgebraicClosure κ) = (inferInstance : Algebra κ (AlgebraicClosure κ)) := by
    apply Algebra.algebra_ext
    intro a
    rfl
  rw [hAlg]
  exact AlgebraicClosure.isAlgebraic κ

/-- Same κ-rational TARGET group equals the OLD-CLOSURE Galois-fixed target group. -/
def rationalTargetClosureFixedEquiv :
    ComponentPointGroup.Points (AffineEtaleReduction.affine (A := κ) (L.invariantComponentAlgebra D m)) ≃*
      RepresentationFixedPoints.fixedSubgroup (L.galoisTargetPointRepresentation D m (AlgebraicClosure κ)) :=
  MulEquiv.ofBijective (L.rationalTargetFixedMap D m (AlgebraicClosure κ))
    ⟨L.rationalTargetFixedMap_injective D m (AlgebraicClosure κ),
      L.rationalTargetFixedMap_surjective D m (AlgebraicClosure κ)⟩

/-- Forward OLD-CLOSURE fixed-point equivalence is the same rational extension map. -/
theorem rationalTargetClosureFixedEquiv_apply
    (p : ComponentPointGroup.Points (AffineEtaleReduction.affine (A := κ) (L.invariantComponentAlgebra D m))) :
    (L.rationalTargetClosureFixedEquiv D m p).val = L.rationalTargetPointMap D m (AlgebraicClosure κ) p := rfl

/-- Every old-closure fixed target point recovers all κ coefficients through the same inclusion. -/
theorem rationalTargetClosureFixedEquiv_symm_coordinates
    (q : RepresentationFixedPoints.fixedSubgroup (L.galoisTargetPointRepresentation D m (AlgebraicClosure κ)))
    (b : L.invariantComponentAlgebra D m) :
    letI : Algebra κ (AlgebraicClosure κ) := rationalTargetKappaAlgebra (AlgebraicClosure κ)
    letI : Module κ (AlgebraicClosure κ) := Algebra.toModule
    algebraMap κ (AlgebraicClosure κ)
      (ComponentAffine.fieldPointCoordinates ((L.rationalTargetClosureFixedEquiv D m).symm q) b) =
    ComponentAffine.fieldPointCoordinates q.val
      (L.componentRecovery D m (AlgebraicClosure κ) (b ⊗ₜ[κ] (1 : AlgebraicClosure κ))) := by
  letI : Algebra κ (AlgebraicClosure κ) := rationalTargetKappaAlgebra (AlgebraicClosure κ)
  letI : Module κ (AlgebraicClosure κ) := Algebra.toModule
  have h := congrArg Subtype.val ((L.rationalTargetClosureFixedEquiv D m).apply_symm_apply q)
  rw [rationalTargetClosureFixedEquiv_apply] at h
  have hv := L.rationalTargetPointMap_coordinates D m (AlgebraicClosure κ)
    ((L.rationalTargetClosureFixedEquiv D m).symm q) b 1
  rw [h, one_mul] at hv
  exact hv.symm

/-- Same κ-rational target group equals OWN OLD-CLOSURE fixed component group. -/
def rationalTargetClosureFixedClassesEquiv :=
  (L.rationalTargetClosureFixedEquiv D m).trans
    (L.targetGaloisFixedEquiv D m (AlgebraicClosure κ)).symm

/-- The κ-Pi point retains its same OLD-CLOSURE component label. -/
theorem rationalTargetClosureFixedClassesEquiv_pi
    (p : ComponentPointGroup.Points (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m))) :
    (L.rationalTargetClosureFixedClassesEquiv D m
      (L.residueComponentSchemePointsMap D m (𝟙_ _) p)).val =
        ComponentPointGroup.projection _ (L.rationalSourcePointMap D m (AlgebraicClosure κ) p) := by
  change (L.targetPointClassEquiv D m (AlgebraicClosure κ)).symm
    (L.rationalTargetPointMap D m (AlgebraicClosure κ)
      (L.residueComponentSchemePointsMap D m (𝟙_ _) p)) = _
  rw [rationalPointMap_pi, targetPointClassEquiv_symm_pi]

/-- κ-rational target points are finite, reflected by faithful extension to same target. -/
theorem rationalTargetPoints_finite :
    Finite (ComponentPointGroup.Points (AffineEtaleReduction.affine (A := κ) (L.invariantComponentAlgebra D m))) := by
  letI := L.targetPoints_finite D m (AlgebraicClosure κ)
  exact Finite.of_injective _ (L.rationalTargetPointMap_injective D m (AlgebraicClosure κ))

/-- Exact residue-rational/fixed-component cardinal comparison. No density formula. -/
theorem rationalTargetClosureFixedClassesEquiv_card :
    Nat.card (ComponentPointGroup.Points (AffineEtaleReduction.affine (A := κ) (L.invariantComponentAlgebra D m))) =
      Nat.card (RepresentationFixedPoints.fixedSubgroup
        (L.schemeGaloisComponentRepresentation D m (AlgebraicClosure κ))) :=
  Nat.card_congr (L.rationalTargetClosureFixedClassesEquiv D m).toEquiv

section Reflections
variable [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
/-- κ-point descended from same whole canonical A-reflection TARGET point. -/
def rationalReflectionTargetPoint (j : ℕ) (hj : j ∈ L.residualIndices D) :=
  (L.rationalTargetClosureFixedClassesEquiv D m).symm
    (L.fixedReflectionLabel D m (AlgebraicClosure κ) j hj)

/-- Entire OLD-CLOSURE extension of same κ-reflection point is the A-reflection point. -/
theorem rationalReflectionTargetPoint_extension (j : ℕ) (hj : j ∈ L.residualIndices D) :
    letI : Algebra A (AlgebraicClosure κ) := ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    L.rationalTargetPointMap D m (AlgebraicClosure κ) (L.rationalReflectionTargetPoint D m j hj) =
      L.extendedGeometricPointMap D m (AlgebraicClosure κ) (L.reflectionGeometricGroupPoint D m j A
        (Algebra.ofId A _) (L.reflectionRepresentative D j hj)) ≫ L.functionGroupMap D m (AlgebraicClosure κ) := by
  have h := congrArg Subtype.val ((L.rationalTargetClosureFixedEquiv D m).apply_symm_apply
    (L.targetGaloisFixedEquiv D m (AlgebraicClosure κ)
      (L.fixedReflectionLabel D m (AlgebraicClosure κ) j hj)))
  rw [rationalTargetClosureFixedEquiv_apply] at h
  exact h.trans (L.targetGaloisFixedEquiv_reflection D m (AlgebraicClosure κ) j hj)
end Reflections
end LocalDensityMass.BasedLattice
