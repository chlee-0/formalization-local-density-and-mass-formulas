import LocalDensityMass.Foundations.AffineGeometry.Points.RationalDomainFixedPoints
import LocalDensityMass.Geometry.Kernel.IdentityComponent.LangPointCorrection

/-! Chosen geometric Pi lifts and exact kernel Lang correction criterion.
Rational Pi surjectivity remains conditional on the kernel Lang map. -/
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
local instance rationalPiRingCommRing : CommRing (L.geometricComponentRing D m) := by
  letI : Algebra A (AlgebraicClosure κ) := ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  exact Algebra.TensorProduct.instCommRing
local instance rationalPiRingAlgebra : Algebra (AlgebraicClosure κ) (L.geometricComponentRing D m) :=
  L.geometricComponentRingAlgebra D m
local instance rationalPiResidueCommRing : CommRing (L.componentResidueRing D m) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  exact Algebra.TensorProduct.instCommRing
local instance rationalPiResidueAlgebra : Algebra κ (L.componentResidueRing D m) :=
  L.componentResidueRingAlgebra D m
variable (E : Type u) [Field E] [Algebra (AlgebraicClosure κ) E]
local instance rationalPiKappaAlgebra : Algebra κ E :=
  ((algebraMap (AlgebraicClosure κ) E).comp (algebraMap κ (AlgebraicClosure κ))).toAlgebra
local instance rationalPiKappaTower : IsScalarTower κ (AlgebraicClosure κ) E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
local instance rationalPiSourceRight : Algebra E (L.geometricComponentRing D m ⊗[AlgebraicClosure κ] E) := Algebra.TensorProduct.rightAlgebra
local instance rationalPiSourceGroup : GrpObj (L.extendedGeometricGroup D m E) := L.extendedGeometricGroupObject D m E
local instance rationalPiFieldCommRing : CommRing (L.residueFieldAlgebra D m E) :=
  L.residueFieldCommRing D m E
local instance rationalPiFieldRight : Algebra E (L.residueFieldAlgebra D m E) := L.residueFieldAlgebraAlgebra D m E
local instance rationalPiFieldGroup : GrpObj (L.fieldResidueObject D m E) := L.residueFieldGroup D m E
local instance rationalPiTargetRight : Algebra E (L.componentFieldAlgebra D m E) := L.componentFieldAlgebraAlgebra D m E
local instance rationalPiTargetModule : Module E (L.componentFieldAlgebra D m E) := by
  letI : Algebra E (L.componentFieldAlgebra D m E) := L.componentFieldAlgebraAlgebra D m E
  exact Algebra.toModule
local instance rationalPiTargetGroup : GrpObj (AffineEtaleReduction.affine (A := E) (L.componentFieldAlgebra D m E)) :=
  L.componentFieldGroup D m E
local instance rationalPiClassGroup : Group (L.extendedComponentGroup D m E) := L.extendedComponentGroupStructure D m E
local instance rationalPiClassFinite : Finite (L.extendedComponentGroup D m E) := L.extendedComponentGroup_finite D m E
local instance rationalPiClassFintype : Fintype (L.extendedComponentGroup D m E) := Fintype.ofFinite _
local instance rationalPiClassDecidable : DecidableEq (L.extendedComponentGroup D m E) := Classical.decEq _

local instance rationalPiFunctionAlgebra : Algebra E (L.extendedComponentGroup D m E → E) :=
  Function.algebra (L.extendedComponentGroup D m E) E

local instance rationalPiOwnFieldGroup : GrpObj
    (AffineEtaleReduction.affine (A := E) (L.extendedComponentGroup D m E → E)) :=
  L.functionTargetGroup D m E

local instance rationalPiResidueGroup : GrpObj
    (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) :=
  L.componentResidueGroupObject D m

local instance rationalPiInvariantGroup : GrpObj
    (AffineEtaleReduction.affine (A := κ) (L.invariantComponentAlgebra D m)) :=
  L.componentTargetGroup D m

local instance rationalPiFieldModule : Module E (L.residueFieldAlgebra D m E) := by
  letI : Algebra E (L.residueFieldAlgebra D m E) := L.residueFieldAlgebraAlgebra D m E
  exact Algebra.toModule

/-- Geometric Pi hom on whole points. -/
def geometricPiPointHom := L.functionPoints D m (AlgebraicClosure κ) (𝟙_ _)

/-- Rational Pi hom. -/
def rationalPiPointHom :
    ComponentPointGroup.Points (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) →*
      ComponentPointGroup.Points (AffineEtaleReduction.affine (A := κ) (L.invariantComponentAlgebra D m)) :=
  L.residueComponentSchemePointsMap D m (𝟙_ _)

/-- Same whole target Frobenius actor, retaining the left scalar convention. -/
def frobeniusTargetPointActor :=
  L.galoisTargetPointRepresentation D m (AlgebraicClosure κ)
    (ClosureScalarLift.nativeAutomorphism (residueFrobenius (κ := κ)))

/-- Entire Pi point hom intertwines source and target Frobenius. -/
theorem geometricPiPointHom_frobenius
    (g : ComponentPointGroup.Points (L.extendedGeometricGroup D m (AlgebraicClosure κ))) :
    L.geometricPiPointHom D m (L.frobeniusSourcePointActor D m g) =
      L.frobeniusTargetPointActor D m (L.geometricPiPointHom D m g) :=
  (L.galoisTargetPointAction_pi D m (AlgebraicClosure κ)
    (ClosureScalarLift.nativeAutomorphism (residueFrobenius (κ := κ))) g).symm

/-- Rational Pi has exact identity-component kernel, reflected by faithful point extension. -/
theorem rationalPiPointHom_eq_one_iff
    (p : ComponentPointGroup.Points (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m))) :
    L.rationalPiPointHom D m p = 1 ↔
      ComponentPointGroup.projection _ (L.rationalSourcePointMap D m (AlgebraicClosure κ) p) = 1 := by
  rw [← functionPoints_eq_one_iff]
  have hv : L.rationalTargetPointMap D m (AlgebraicClosure κ) (L.rationalPiPointHom D m p) =
      L.functionPoints D m (AlgebraicClosure κ) (𝟙_ _)
        (L.rationalSourcePointMap D m (AlgebraicClosure κ) p) :=
    L.rationalPointMap_pi D m (AlgebraicClosure κ) p
  rw [← hv, ← (L.rationalTargetPointMap D m (AlgebraicClosure κ)).map_one]
  exact (L.rationalTargetPointMap_injective D m (AlgebraicClosure κ)).eq_iff.symm

/-- Chosen whole geometric lift of every rational target point. -/
def rationalPiChosenLift
    (q : ComponentPointGroup.Points (AffineEtaleReduction.affine (A := κ) (L.invariantComponentAlgebra D m))) :=
  Classical.choose (L.functionPoints_surjective D m (AlgebraicClosure κ)
    (L.rationalTargetPointMap D m (AlgebraicClosure κ) q))

/-- Chosen lift retains the entire rational target extension. -/
theorem rationalPiChosenLift_value
    (q : ComponentPointGroup.Points (AffineEtaleReduction.affine (A := κ) (L.invariantComponentAlgebra D m))) :
    L.geometricPiPointHom D m (L.rationalPiChosenLift D m q) =
      L.rationalTargetPointMap D m (AlgebraicClosure κ) q :=
  Classical.choose_spec (L.functionPoints_surjective D m (AlgebraicClosure κ) _)

/-- Geometric kernel actor, not a connectedness or Lang certificate. -/
def geometricPiKernelFrobenius := LangPointCorrection.kernelActor
  (L.geometricPiPointHom D m) (L.frobeniusSourcePointActor D m)
  (L.frobeniusTargetPointActor D m) (L.geometricPiPointHom_frobenius D m)

/-- Standard Lang map of same entire geometric point kernel. -/
def geometricPiKernelLang := LangPointCorrection.kernelLang
  (L.geometricPiPointHom D m) (L.frobeniusSourcePointActor D m)
  (L.frobeniusTargetPointActor D m) (L.geometricPiPointHom_frobenius D m)

/-- Every rational target supplies a correction defect INSIDE the geometric kernel. -/
def rationalPiCorrectionDefect
    (q : ComponentPointGroup.Points (AffineEtaleReduction.affine (A := κ) (L.invariantComponentAlgebra D m))) :=
  LangPointCorrection.defect (L.geometricPiPointHom D m) (L.frobeniusSourcePointActor D m)
    (L.frobeniusTargetPointActor D m) (L.geometricPiPointHom_frobenius D m)
    (L.rationalPiChosenLift D m q) (by
      rw [rationalPiChosenLift_value]
      exact L.rationalTargetPointMap_fixed D m (AlgebraicClosure κ) _ q)

/-- Exact rational lift obstruction for every target, with all geometric lifts constructed internally. -/
theorem rationalPi_preimage_iff_kernelLang
    (q : ComponentPointGroup.Points (AffineEtaleReduction.affine (A := κ) (L.invariantComponentAlgebra D m))) :
    (∃ p, L.rationalPiPointHom D m p = q) ↔
      ∃ k : (L.geometricPiPointHom D m).ker,
        L.geometricPiKernelLang D m k = L.rationalPiCorrectionDefect D m q := by
  have hc := LangPointCorrection.fixed_lift_iff (L.geometricPiPointHom D m)
    (L.frobeniusSourcePointActor D m) (L.rationalPiChosenLift D m q)
  constructor
  · rintro ⟨p,hp⟩
    have hv : L.geometricPiPointHom D m (L.rationalSourcePointMap D m (AlgebraicClosure κ) p) =
        L.geometricPiPointHom D m (L.rationalPiChosenLift D m q) := by
      rw [rationalPiChosenLift_value]
      change _ ≫ L.functionGroupMap D m (AlgebraicClosure κ) = _
      rw [← rationalPointMap_pi]
      exact congrArg (L.rationalTargetPointMap D m (AlgebraicClosure κ)) hp
    obtain ⟨k,hk⟩ := hc.mp ⟨_,hv,L.rationalSourcePointMap_fixed D m (AlgebraicClosure κ) _ p⟩
    exact ⟨k,Subtype.ext hk⟩
  · rintro ⟨k,hk⟩
    obtain ⟨x,hx,hfix⟩ := hc.mpr ⟨k,congrArg Subtype.val hk⟩
    let z : RepresentationFixedPoints.automorphismFixedSubgroup (L.frobeniusSourcePointActor D m) := ⟨x,hfix⟩
    let p := (L.rationalSourceFrobeniusFixedEquiv D m).symm z
    have hp : L.rationalSourcePointMap D m (AlgebraicClosure κ) p = x :=
      congrArg Subtype.val ((L.rationalSourceFrobeniusFixedEquiv D m).apply_symm_apply z)
    refine ⟨p, ?_⟩
    apply L.rationalTargetPointMap_injective D m (AlgebraicClosure κ)
    change L.rationalTargetPointMap D m (AlgebraicClosure κ)
      (L.residueComponentSchemePointsMap D m (𝟙_ _) p) = _
    rw [rationalPointMap_pi, hp]
    exact hx.trans (L.rationalPiChosenLift_value D m q)

/-- Unconditional necessary-and-sufficient kernel correction criterion, not a rational surjectivity claim. -/
theorem rationalPi_surjective_iff_kernelLang : Function.Surjective (L.rationalPiPointHom D m) ↔
    ∀ q, ∃ k : (L.geometricPiPointHom D m).ker,
      L.geometricPiKernelLang D m k = L.rationalPiCorrectionDefect D m q := by
  constructor
  · intro h q
    exact (L.rationalPi_preimage_iff_kernelLang D m q).mp (h q)
  · intro h q
    exact (L.rationalPi_preimage_iff_kernelLang D m q).mpr (h q)

/-- CONDITIONAL Lang assembly through same kernel/map: the supplied surjectivity remains open. -/
theorem rationalPi_surjective_of_kernelLang
    (hLang : Function.Surjective (L.geometricPiKernelLang D m)) :
    Function.Surjective (L.rationalPiPointHom D m) :=
  (L.rationalPi_surjective_iff_kernelLang D m).mpr (fun _ => hLang _)

section Reflections
variable [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
/-- Whole same canonical A-reflection point lies in the Frobenius-fixed group. -/
def frobeniusFixedReflectionSource (j : ℕ) (hj : j ∈ L.residualIndices D) :
    RepresentationFixedPoints.automorphismFixedSubgroup (L.frobeniusSourcePointActor D m) := by
  letI : Algebra A (AlgebraicClosure κ) := ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  refine ⟨L.extendedGeometricPointMap D m (AlgebraicClosure κ)
    (L.reflectionGeometricGroupPoint D m j A (Algebra.ofId A _) (L.reflectionRepresentative D j hj)), ?_⟩
  exact L.galoisPointAction_reflection D m (AlgebraicClosure κ) _ j hj

/-- κ-source rational reflection, constructed by the entire point inverse. -/
def rationalReflectionSourcePoint (j : ℕ) (hj : j ∈ L.residualIndices D) :=
  (L.rationalSourceFrobeniusFixedEquiv D m).symm (L.frobeniusFixedReflectionSource D m j hj)

/-- Entire κ-Pi sends same rational reflection to same rational target reflection. -/
theorem rationalReflectionSourcePoint_pi (j : ℕ) (hj : j ∈ L.residualIndices D) :
    L.rationalPiPointHom D m (L.rationalReflectionSourcePoint D m j hj) =
      L.rationalReflectionTargetPoint D m j hj := by
  letI : Algebra A (AlgebraicClosure κ) := ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  apply L.rationalTargetPointMap_injective D m (AlgebraicClosure κ)
  have h := congrArg Subtype.val ((L.rationalSourceFrobeniusFixedEquiv D m).apply_symm_apply
    (L.frobeniusFixedReflectionSource D m j hj))
  change L.rationalSourcePointMap D m (AlgebraicClosure κ) (L.rationalReflectionSourcePoint D m j hj) = _ at h
  change L.rationalTargetPointMap D m (AlgebraicClosure κ)
    (L.residueComponentSchemePointsMap D m (𝟙_ _) _) = _
  rw [rationalPointMap_pi, h, rationalReflectionTargetPoint_extension]
  rfl
end Reflections
end LocalDensityMass.BasedLattice
