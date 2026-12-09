import LocalDensityMass.Foundations.Representations.FiniteRepresentationFixedPoints
import LocalDensityMass.Foundations.FlatDescent.RationalTargetPointDescent

/-! Closure restriction surjectivity/finite normal-field actors and
q-power Frobenius identify same rational target and fixed groups. -/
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
local instance finiteFixedRingCommRing : CommRing (L.geometricComponentRing D m) := by
  letI : Algebra A (AlgebraicClosure κ) := ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  exact Algebra.TensorProduct.instCommRing
local instance finiteFixedRingAlgebra : Algebra (AlgebraicClosure κ) (L.geometricComponentRing D m) :=
  L.geometricComponentRingAlgebra D m
local instance finiteFixedResidueCommRing : CommRing (L.componentResidueRing D m) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  exact Algebra.TensorProduct.instCommRing
local instance finiteFixedResidueAlgebra : Algebra κ (L.componentResidueRing D m) :=
  L.componentResidueRingAlgebra D m
local instance finiteFixedSourceRight : Algebra (AlgebraicClosure κ) (L.geometricComponentRing D m ⊗[AlgebraicClosure κ] (AlgebraicClosure κ)) := Algebra.TensorProduct.rightAlgebra
local instance finiteFixedSourceGroup : GrpObj (L.extendedGeometricGroup D m (AlgebraicClosure κ)) := L.extendedGeometricGroupObject D m (AlgebraicClosure κ)
local instance finiteFixedFieldCommRing : CommRing (L.residueFieldAlgebra D m (AlgebraicClosure κ)) :=
  L.residueFieldCommRing D m (AlgebraicClosure κ)
local instance finiteFixedFieldRight : Algebra (AlgebraicClosure κ) (L.residueFieldAlgebra D m (AlgebraicClosure κ)) := L.residueFieldAlgebraAlgebra D m (AlgebraicClosure κ)
local instance finiteFixedFieldGroup : GrpObj (L.fieldResidueObject D m (AlgebraicClosure κ)) := L.residueFieldGroup D m (AlgebraicClosure κ)
local instance finiteFixedTargetRight : Algebra (AlgebraicClosure κ) (L.componentFieldAlgebra D m (AlgebraicClosure κ)) := L.componentFieldAlgebraAlgebra D m (AlgebraicClosure κ)
local instance finiteFixedTargetModule : Module (AlgebraicClosure κ) (L.componentFieldAlgebra D m (AlgebraicClosure κ)) := by
  letI : Algebra (AlgebraicClosure κ) (L.componentFieldAlgebra D m (AlgebraicClosure κ)) := L.componentFieldAlgebraAlgebra D m (AlgebraicClosure κ)
  exact Algebra.toModule
local instance finiteFixedTargetGroup : GrpObj (AffineEtaleReduction.affine (A := (AlgebraicClosure κ)) (L.componentFieldAlgebra D m (AlgebraicClosure κ))) :=
  L.componentFieldGroup D m (AlgebraicClosure κ)
local instance finiteFixedClassGroup : Group (L.extendedComponentGroup D m (AlgebraicClosure κ)) := L.extendedComponentGroupStructure D m (AlgebraicClosure κ)
local instance finiteFixedClassFinite : Finite (L.extendedComponentGroup D m (AlgebraicClosure κ)) := L.extendedComponentGroup_finite D m (AlgebraicClosure κ)
local instance finiteFixedClassFintype : Fintype (L.extendedComponentGroup D m (AlgebraicClosure κ)) := Fintype.ofFinite _
local instance finiteFixedClassDecidable : DecidableEq (L.extendedComponentGroup D m (AlgebraicClosure κ)) := Classical.decEq _

local instance finiteFixedFunctionAlgebra : Algebra (AlgebraicClosure κ) (L.extendedComponentGroup D m (AlgebraicClosure κ) → (AlgebraicClosure κ)) :=
  Function.algebra (L.extendedComponentGroup D m (AlgebraicClosure κ)) (AlgebraicClosure κ)

local instance finiteFixedOwnFieldGroup : GrpObj
    (AffineEtaleReduction.affine (A := (AlgebraicClosure κ)) (L.extendedComponentGroup D m (AlgebraicClosure κ) → (AlgebraicClosure κ))) :=
  L.functionTargetGroup D m (AlgebraicClosure κ)

local instance finiteFixedResidueGroup : GrpObj
    (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) :=
  L.componentResidueGroupObject D m

local instance finiteFixedInvariantGroup : GrpObj
    (AffineEtaleReduction.affine (A := κ) (L.invariantComponentAlgebra D m)) :=
  L.componentTargetGroup D m

/-- Every finite actor lifts through the same OLD-CLOSURE restriction. -/
theorem finiteRestriction_closure_surjective :
    Function.Surjective (L.finiteRestriction D m (AlgebraicClosure κ)) := by
  intro γ
  obtain ⟨σ,hσ⟩ := L.componentScalarRestriction_surjective D m γ
  refine ⟨ClosureScalarLift.nativeAutomorphism σ, ?_⟩
  change L.componentScalarRestriction D m
    (closureRestriction (AlgebraicClosure κ) (ClosureScalarLift.nativeAutomorphism σ)) = γ
  rw [ClosureScalarLift.nativeAutomorphism_restriction, hσ]

/-- Same OLD-CLOSURE fixed classes equal all finite-actor fixed classes. -/
def closureFiniteFixedClassEquiv :=
  RepresentationFixedPoints.restrictionFixedEquiv
    (L.schemeGaloisComponentRepresentation D m (AlgebraicClosure κ))
    (L.schemeFiniteGaloisComponentRepresentation D m (AlgebraicClosure κ))
    (L.finiteRestriction D m (AlgebraicClosure κ))
    (L.finiteRestriction_closure_surjective D m)
    (L.galoisComponentRepresentation_factor D m (AlgebraicClosure κ))

/-- Entire fixed equivalence retains the same class element. -/
theorem closureFiniteFixedClassEquiv_val
    (c : RepresentationFixedPoints.fixedSubgroup (L.schemeGaloisComponentRepresentation D m (AlgebraicClosure κ))) :
    (L.closureFiniteFixedClassEquiv D m c).val = c.val := rfl

/-- Same κ-rational target group equals all finite-actor fixed components. -/
def rationalTargetFiniteFixedClassesEquiv :=
  (L.rationalTargetClosureFixedClassesEquiv D m).trans (L.closureFiniteFixedClassEquiv D m)

/-- Same κ-rational target group equals all retained finite scheme-actor fixed points. -/
def rationalTargetFiniteFixedPointsEquiv :=
  (L.rationalTargetFiniteFixedClassesEquiv D m).trans
    (L.targetFiniteFixedEquiv D m (AlgebraicClosure κ))

/-- Entire κ-Pi/class square is unchanged by finite restriction. -/
theorem rationalTargetFiniteFixedClassesEquiv_pi
    (p : ComponentPointGroup.Points (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m))) :
    (L.rationalTargetFiniteFixedClassesEquiv D m (L.residueComponentSchemePointsMap D m (𝟙_ _) p)).val =
      ComponentPointGroup.projection _ (L.rationalSourcePointMap D m (AlgebraicClosure κ) p) :=
  L.rationalTargetClosureFixedClassesEquiv_pi D m p

/-- Exact rational/all finite-actor fixed component cardinal comparison, not a density formula. -/
theorem rationalTargetFiniteFixedClassesEquiv_card :
    Nat.card (ComponentPointGroup.Points (AffineEtaleReduction.affine (A := κ) (L.invariantComponentAlgebra D m))) =
      Nat.card (RepresentationFixedPoints.fixedSubgroup
        (L.schemeFiniteGaloisComponentRepresentation D m (AlgebraicClosure κ))) :=
  Nat.card_congr (L.rationalTargetFiniteFixedClassesEquiv D m).toEquiv

/-- Q-power Frobenius on same finite normal field. -/
def componentNormalFieldFrobenius :
    L.componentNormalField D m ≃ₐ[κ] L.componentNormalField D m := by
  letI := L.componentNormalField_finite D m
  exact FiniteField.frobeniusAlgEquivOfAlgebraic κ (L.componentNormalField D m)

/-- Every scalar of same finite field is raised to the residue cardinal q. -/
theorem componentNormalFieldFrobenius_apply (x : L.componentNormalField D m) :
    L.componentNormalFieldFrobenius D m x = x ^ Fintype.card κ := rfl

/-- Finite restriction of closure q-power Frobenius is same finite Frobenius. -/
theorem finiteRestriction_frobenius :
    L.finiteRestriction D m (AlgebraicClosure κ)
      (ClosureScalarLift.nativeAutomorphism (residueFrobenius (κ := κ))) =
        L.componentNormalFieldFrobenius D m := by
  apply AlgEquiv.ext
  intro x
  apply Subtype.ext
  have h := L.finiteRestriction_coefficients D m (AlgebraicClosure κ)
    (ClosureScalarLift.nativeAutomorphism (residueFrobenius (κ := κ))) x
  change (L.finiteRestriction D m (AlgebraicClosure κ)
    (ClosureScalarLift.nativeAutomorphism (residueFrobenius (κ := κ))) x : AlgebraicClosure κ) =
      residueFrobenius (κ := κ) (x : AlgebraicClosure κ) at h
  rw [h, residueFrobenius_apply, componentNormalFieldFrobenius_apply]
  rfl

/-- Every finite actor is a power of same q-power Frobenius, with no generator certificate. -/
theorem componentNormalFieldFrobenius_generates
    (γ : L.componentNormalField D m ≃ₐ[κ] L.componentNormalField D m) :
    ∃ n : ℕ, (L.componentNormalFieldFrobenius D m)^n = γ := by
  letI := L.componentNormalField_finite D m
  obtain ⟨n,hn⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow κ (L.componentNormalField D m)).surjective γ
  exact ⟨n.val,hn⟩

/-- Component Frobenius is the same finite representation value. -/
def finiteFrobeniusClassActor :=
  L.schemeFiniteGaloisComponentRepresentation D m (AlgebraicClosure κ) (L.componentNormalFieldFrobenius D m)

/-- Entire closure left Frobenius representation is same finite actor. -/
theorem finiteFrobeniusClassActor_closure :
    L.schemeGaloisComponentRepresentation D m (AlgebraicClosure κ)
      (ClosureScalarLift.nativeAutomorphism (residueFrobenius (κ := κ))) =
      L.finiteFrobeniusClassActor D m := by
  rw [galoisComponentRepresentation_factor]
  change L.schemeFiniteGaloisComponentRepresentation D m (AlgebraicClosure κ)
    (L.finiteRestriction D m (AlgebraicClosure κ) _) = _
  rw [finiteRestriction_frobenius]
  rfl

/-- Same finite-actor fixed components equal the q-power Frobenius-fixed subgroup. -/
def finiteFrobeniusFixedClassesEquiv :=
  RepresentationFixedPoints.generatorFixedEquiv
    (L.schemeFiniteGaloisComponentRepresentation D m (AlgebraicClosure κ))
    (L.componentNormalFieldFrobenius D m) (L.componentNormalFieldFrobenius_generates D m)

/-- Same κ-rational target group equals Frobenius-fixed components. -/
def rationalTargetFrobeniusFixedClassesEquiv :=
  (L.rationalTargetFiniteFixedClassesEquiv D m).trans (L.finiteFrobeniusFixedClassesEquiv D m)

/-- Exact rational/Frobenius-fixed component cardinal equation retains same group. -/
theorem rationalTargetFrobeniusFixedClassesEquiv_card :
    Nat.card (ComponentPointGroup.Points (AffineEtaleReduction.affine (A := κ) (L.invariantComponentAlgebra D m))) =
      Nat.card (RepresentationFixedPoints.automorphismFixedSubgroup (L.finiteFrobeniusClassActor D m)) :=
  Nat.card_congr (L.rationalTargetFrobeniusFixedClassesEquiv D m).toEquiv

/-- Same finite scheme actor on the whole target point group. -/
def finiteFrobeniusPointActor :=
  L.finiteActorPointRepresentation D m (AlgebraicClosure κ) (𝟙_ _) (L.componentNormalFieldFrobenius D m)

/-- Entire normalized closure left action equals the finite target Frobenius actor. -/
theorem finiteFrobeniusPointActor_closure :
    L.galoisTargetPointRepresentation D m (AlgebraicClosure κ)
      (ClosureScalarLift.nativeAutomorphism (residueFrobenius (κ := κ))) =
      L.finiteFrobeniusPointActor D m := by
  rw [galoisTargetPointRepresentation_factor]
  change L.finiteActorPointRepresentation D m (AlgebraicClosure κ) (𝟙_ _)
    (L.finiteRestriction D m (AlgebraicClosure κ) _) = _
  rw [finiteRestriction_frobenius]
  rfl

/-- Same all finite-actor fixed target points equal whole finite Frobenius-fixed target points. -/
def finiteFrobeniusFixedPointsEquiv :=
  RepresentationFixedPoints.generatorFixedEquiv
    (L.finiteActorPointRepresentation D m (AlgebraicClosure κ) (𝟙_ _))
    (L.componentNormalFieldFrobenius D m) (L.componentNormalFieldFrobenius_generates D m)

/-- κ-rational TARGET group equals whole finite Frobenius-fixed target group. -/
def rationalTargetFrobeniusFixedPointsEquiv :=
  (L.rationalTargetFiniteFixedPointsEquiv D m).trans (L.finiteFrobeniusFixedPointsEquiv D m)

/-- κ-Pi keeps its complete target point under Frobenius-fixed identification. -/
theorem rationalTargetFrobeniusFixedPointsEquiv_pi
    (p : ComponentPointGroup.Points (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m))) :
    (L.rationalTargetFrobeniusFixedPointsEquiv D m (L.residueComponentSchemePointsMap D m (𝟙_ _) p)).val =
      L.rationalSourcePointMap D m (AlgebraicClosure κ) p ≫ L.functionGroupMap D m (AlgebraicClosure κ) := by
  change L.targetPointClassEquiv D m (AlgebraicClosure κ)
    (L.rationalTargetFiniteFixedClassesEquiv D m (L.residueComponentSchemePointsMap D m (𝟙_ _) p)).val = _
  rw [rationalTargetFiniteFixedClassesEquiv_pi, targetPointClassEquiv_pi]

/-- Every rational point retains all invariant coefficients in same complete Frobenius-fixed point. -/
theorem rationalTargetFrobeniusFixedPointsEquiv_coordinates
    (p : ComponentPointGroup.Points (AffineEtaleReduction.affine (A := κ) (L.invariantComponentAlgebra D m)))
    (b : L.invariantComponentAlgebra D m) :
    letI : Algebra κ (AlgebraicClosure κ) := nativeCoordinateKappaAlgebra (AlgebraicClosure κ)
    letI : Module κ (AlgebraicClosure κ) := Algebra.toModule
    ComponentAffine.fieldPointCoordinates (L.rationalTargetFrobeniusFixedPointsEquiv D m p).val
      (L.componentRecovery D m (AlgebraicClosure κ) (b ⊗ₜ[κ] (1 : AlgebraicClosure κ))) =
      algebraMap κ (AlgebraicClosure κ) (ComponentAffine.fieldPointCoordinates p b) := by
  letI : Algebra κ (AlgebraicClosure κ) := nativeCoordinateKappaAlgebra (AlgebraicClosure κ)
  letI : Module κ (AlgebraicClosure κ) := Algebra.toModule
  have h : (L.rationalTargetFrobeniusFixedPointsEquiv D m p).val =
      L.rationalTargetPointMap D m (AlgebraicClosure κ) p := by
    change L.targetPointClassEquiv D m (AlgebraicClosure κ)
      ((L.targetPointClassEquiv D m (AlgebraicClosure κ)).symm
        (L.rationalTargetPointMap D m (AlgebraicClosure κ) p)) = _
    exact MulEquiv.apply_symm_apply _ _
  rw [h, rationalTargetPointMap_coordinates, one_mul]

section Reflections
variable [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
/-- Same canonical rational reflection point retains its component under finite fixed equivalence. -/
theorem rationalTargetFiniteFixedClassesEquiv_reflection (j : ℕ) (hj : j ∈ L.residualIndices D) :
    (L.rationalTargetFiniteFixedClassesEquiv D m (L.rationalReflectionTargetPoint D m j hj)).val =
      L.extendedReflectionComponentElement D m (AlgebraicClosure κ) j hj := by
  change (L.rationalTargetClosureFixedClassesEquiv D m
    ((L.rationalTargetClosureFixedClassesEquiv D m).symm
      (L.fixedReflectionLabel D m (AlgebraicClosure κ) j hj))).val = _
  rw [MulEquiv.apply_symm_apply]
  rfl

/-- Whole same canonical A-reflection point is retained as a Frobenius-fixed target point. -/
theorem rationalTargetFrobeniusFixedPointsEquiv_reflection (j : ℕ) (hj : j ∈ L.residualIndices D) :
    letI : Algebra A (AlgebraicClosure κ) := ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    (L.rationalTargetFrobeniusFixedPointsEquiv D m (L.rationalReflectionTargetPoint D m j hj)).val =
      L.extendedGeometricPointMap D m (AlgebraicClosure κ) (L.reflectionGeometricGroupPoint D m j A
        (Algebra.ofId A _) (L.reflectionRepresentative D j hj)) ≫ L.functionGroupMap D m (AlgebraicClosure κ) := by
  letI : Algebra A (AlgebraicClosure κ) := ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  change L.targetPointClassEquiv D m (AlgebraicClosure κ)
    (L.rationalTargetFiniteFixedClassesEquiv D m (L.rationalReflectionTargetPoint D m j hj)).val = _
  rw [rationalTargetFiniteFixedClassesEquiv_reflection]
  exact L.targetPointClassEquiv_reflection D m (AlgebraicClosure κ) j hj
end Reflections
end LocalDensityMass.BasedLattice
