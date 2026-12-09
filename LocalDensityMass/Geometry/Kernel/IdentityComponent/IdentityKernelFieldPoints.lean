import LocalDensityMass.Geometry.Kernel.SchemeKernel.KernelPointEquivalence
import LocalDensityMass.Foundations.AffineGeometry.Points.RationalDomainFixedPoints
import LocalDensityMass.Geometry.Kernel.IdentityComponent.IdentityKernelGroupCore
import LocalDensityMass.Geometry.Kernel.IdentityComponent.LangPointCorrection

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
local instance kernelPointsRingCommRing : CommRing (L.geometricComponentRing D m) := by
  letI : Algebra A (AlgebraicClosure κ) := ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  exact Algebra.TensorProduct.instCommRing
local instance kernelPointsRingAlgebra : Algebra (AlgebraicClosure κ) (L.geometricComponentRing D m) :=
  L.geometricComponentRingAlgebra D m
local instance kernelPointsResidueCommRing : CommRing (L.componentResidueRing D m) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  exact Algebra.TensorProduct.instCommRing
local instance kernelPointsResidueAlgebra : Algebra κ (L.componentResidueRing D m) :=
  L.componentResidueRingAlgebra D m
variable (E : Type u) [Field E] [Algebra (AlgebraicClosure κ) E]
local instance kernelPointsKappaAlgebra : Algebra κ E :=
  ((algebraMap (AlgebraicClosure κ) E).comp (algebraMap κ (AlgebraicClosure κ))).toAlgebra
local instance kernelPointsKappaTower : IsScalarTower κ (AlgebraicClosure κ) E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
local instance kernelPointsSourceRight : Algebra E (L.geometricComponentRing D m ⊗[AlgebraicClosure κ] E) := Algebra.TensorProduct.rightAlgebra
local instance kernelPointsSourceGroup : GrpObj (L.extendedGeometricGroup D m E) := L.extendedGeometricGroupObject D m E
local instance kernelPointsFieldCommRing : CommRing (L.residueFieldAlgebra D m E) :=
  L.residueFieldCommRing D m E
local instance kernelPointsFieldRight : Algebra E (L.residueFieldAlgebra D m E) := L.residueFieldAlgebraAlgebra D m E
local instance kernelPointsFieldGroup : GrpObj (L.fieldResidueObject D m E) := L.residueFieldGroup D m E
local instance kernelPointsTargetRight : Algebra E (L.componentFieldAlgebra D m E) := L.componentFieldAlgebraAlgebra D m E
local instance kernelPointsTargetModule : Module E (L.componentFieldAlgebra D m E) := by
  letI : Algebra E (L.componentFieldAlgebra D m E) := L.componentFieldAlgebraAlgebra D m E
  exact Algebra.toModule
local instance kernelPointsTargetGroup : GrpObj (AffineEtaleReduction.affine (A := E) (L.componentFieldAlgebra D m E)) :=
  L.componentFieldGroup D m E
local instance kernelPointsClassGroup : Group (L.extendedComponentGroup D m E) := L.extendedComponentGroupStructure D m E
local instance kernelPointsClassFinite : Finite (L.extendedComponentGroup D m E) := L.extendedComponentGroup_finite D m E
local instance kernelPointsClassFintype : Fintype (L.extendedComponentGroup D m E) := Fintype.ofFinite _
local instance kernelPointsClassDecidable : DecidableEq (L.extendedComponentGroup D m E) := Classical.decEq _

local instance kernelPointsFunctionAlgebra : Algebra E (L.extendedComponentGroup D m E → E) :=
  Function.algebra (L.extendedComponentGroup D m E) E

local instance kernelPointsOwnFieldGroup : GrpObj
    (AffineEtaleReduction.affine (A := E) (L.extendedComponentGroup D m E → E)) :=
  L.functionTargetGroup D m E

local instance kernelPointsResidueGroup : GrpObj
    (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) :=
  L.componentResidueGroupObject D m

local instance kernelPointsInvariantGroup : GrpObj
    (AffineEtaleReduction.affine (A := κ) (L.invariantComponentAlgebra D m)) :=
  L.componentTargetGroup D m

local instance kernelPointsResidueObjectGroup : GrpObj (L.componentResidueObject D m) :=
  L.componentResidueGroupObject D m
local instance kernelPointsTargetObjectGroup : GrpObj (L.componentTargetObject D m) :=
  L.componentTargetGroup D m

local instance kernelPointsFieldModule : Module E (L.residueFieldAlgebra D m E) := by
  letI : Algebra E (L.residueFieldAlgebra D m E) := L.residueFieldAlgebraAlgebra D m E
  exact Algebra.toModule

local instance kernelPointsKernelGroup : GrpObj
    (AffineEtaleReduction.affine (A := κ) (L.identityKernelRing D m)) := L.identityKernelGroup D m
local instance kernelPointsKernelObjectGroup : GrpObj (L.identityKernelObject D m) := L.identityKernelGroup D m
local instance kernelPointsResidueModule : Module κ (L.componentResidueRing D m) := Algebra.toModule
local instance kernelPointsScalarModule : Module κ E := Algebra.toModule

local instance kernelPointsResidueTensorCommRing : CommRing (L.componentResidueRing D m ⊗[κ] E) :=
  L.residueFieldCommRing D m E
local instance kernelPointsResidueTensorRight : Algebra E (L.componentResidueRing D m ⊗[κ] E) :=
  Algebra.TensorProduct.rightAlgebra

/-- Base-field tests from same recovery and scalar pullback. -/
def identitySourceTest :
    ComponentPointGroup.Points (L.extendedGeometricGroup D m E) ≃*
      (AffineEtaleReduction.affine (A := κ) E ⟶ AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) :=
  (L.residueRecoveryPoints D m E (𝟙_ _)).trans
    (KernelPoint.fieldTests E (L.componentResidueRing D m))

/-- Base-target field tests, retaining the function recovery. -/
def identityTargetTest :
    ComponentPointGroup.Points (AffineEtaleReduction.affine (A := E) (L.extendedComponentGroup D m E → E)) ≃*
      (AffineEtaleReduction.affine (A := κ) E ⟶ AffineEtaleReduction.affine (A := κ) (L.invariantComponentAlgebra D m)) :=
  (L.functionRecoveryPoints D m E (𝟙_ _)).trans
    (KernelPoint.fieldTests E (L.invariantComponentAlgebra D m))

/-- Every source coefficient is the same residue test coefficient. -/
theorem identitySourceTest_coordinates
    (p : ComponentPointGroup.Points (L.extendedGeometricGroup D m E)) (b : L.componentResidueRing D m) :
    AffineEtaleReduction.coordinates (L.componentResidueRing D m)
      (L.identitySourceTest D m E p) b =
        ComponentAffine.fieldPointCoordinates p (L.residueRecovery D m E (b ⊗ₜ[κ] (1 : E))) := by
  let q : ComponentPointGroup.Points
      (AffineEtaleReduction.affine (A := E) (L.componentResidueRing D m ⊗[κ] E)) :=
    L.residueRecoveryPoints D m E (𝟙_ _) p
  have hq := congrArg (fun φ => φ b)
    (KernelPoint.fieldTests_coordinates E (L.componentResidueRing D m) q)
  have hr := congrArg (fun φ => φ (b ⊗ₜ[κ] (1 : E)))
    (L.residueRecoveryPoints_field_coordinates D m E p)
  exact hq.trans hr

/-- Every invariant coefficient is retained by the target field test. -/
theorem identityTargetTest_coordinates
    (p : ComponentPointGroup.Points (AffineEtaleReduction.affine (A := E) (L.extendedComponentGroup D m E → E)))
    (b : L.invariantComponentAlgebra D m) :
    AffineEtaleReduction.coordinates (L.invariantComponentAlgebra D m)
      (L.identityTargetTest D m E p) b =
        ComponentAffine.fieldPointCoordinates p (L.componentRecovery D m E (b ⊗ₜ[κ] (1 : E))) := by
  let q : ComponentPointGroup.Points
      (AffineEtaleReduction.affine (A := E) (L.invariantComponentAlgebra D m ⊗[κ] E)) :=
    L.functionRecoveryPoints D m E (𝟙_ _) p
  have hq := congrArg (fun φ => φ b)
    (KernelPoint.fieldTests_coordinates E (L.invariantComponentAlgebra D m) q)
  have hr := congrArg (fun φ => φ (b ⊗ₜ[κ] (1 : E)))
    (L.functionRecoveryPoints_field_coordinates D m E p)
  exact hq.trans hr

/-- Entire Pi square on arbitrary field tests, not merely its identity fibre. -/
theorem identityFieldTest_pi
    (p : ComponentPointGroup.Points (L.extendedGeometricGroup D m E)) :
    L.identityTargetTest D m E (L.functionPoints D m E (𝟙_ _) p) =
      L.identityPiTestHom D m (AffineEtaleReduction.affine (A := κ) E)
        (L.identitySourceTest D m E p) := by
  apply (AffineEtaleReduction.coordinatesEquiv (L.invariantComponentAlgebra D m)).injective
  apply AlgHom.ext
  intro b
  change AffineEtaleReduction.coordinates _ (L.identityTargetTest D m E
    (L.functionPoints D m E (𝟙_ _) p)) b =
      AffineEtaleReduction.coordinates _ (L.identityPiTestHom D m
        (AffineEtaleReduction.affine (A := κ) E) (L.identitySourceTest D m E p)) b
  rw [identityTargetTest_coordinates]
  change ComponentAffine.fieldPointCoordinates (p ≫ AffineEtaleReduction.affineMap (L.functionCoordinateMap D m E)) _ = _
  rw [ComponentAffine.fieldPointCoordinates_postcompose]
  change ComponentAffine.fieldPointCoordinates p
    (L.functionCoordinateMap D m E (L.componentRecovery D m E (b ⊗ₜ[κ] (1 : E)))) = _
  rw [functionCoordinateMap_square, fieldComponentCoordinateMap_tmul]
  change _ = AffineEtaleReduction.coordinates (L.invariantComponentAlgebra D m)
    ((L.identitySourceTest D m E p) ≫ AffineEtaleReduction.affineMap (L.residueComponentCoordinateMap D m)) b
  rw [← AffineEtaleReduction.affineMap_coordinates (L.componentResidueRing D m)
    (L.identitySourceTest D m E p), ← AffineEtaleReduction.affineMap_comp,
    AffineEtaleReduction.coordinates_affineMap]
  exact (L.identitySourceTest_coordinates D m E p (L.residueComponentCoordinateMap D m b)).symm

local instance schemeKernelPointsKernelGroup : Group (L.functionPoints D m E (𝟙_ _)).ker := Subgroup.toGroup _
local instance kernelPointsKernelMulOne : MulOne (L.functionPoints D m E (𝟙_ _)).ker := (schemeKernelPointsKernelGroup L D m E).toMulOne
local instance kernelPointsSourceTests :
    Group (AffineEtaleReduction.affine (A := κ) E ⟶ L.componentResidueObject D m) := inferInstance
local instance kernelPointsTargetTests :
    Group (AffineEtaleReduction.affine (A := κ) E ⟶ L.componentTargetObject D m) := inferInstance
local instance kernelPointsTestKernelGroup : Group (L.identityPiTestHom D m (AffineEtaleReduction.affine (A := κ) E)).ker := Subgroup.toGroup _
local instance kernelPointsTestKernelMulOne : MulOne (L.identityPiTestHom D m (AffineEtaleReduction.affine (A := κ) E)).ker := (kernelPointsTestKernelGroup L D m E).toMulOne

/-- Point kernel equals same Pi field-test kernel as a group. -/
def identityKernelFieldTests := KernelPoint.equivalence
  (L.functionPoints D m E (𝟙_ _))
  (L.identityPiTestHom D m (AffineEtaleReduction.affine (A := κ) E))
  (L.identitySourceTest D m E) (L.identityTargetTest D m E)
  (fun p => (L.identityFieldTest_pi D m E p).symm)

/-- Every kernel point is a point of the residue field kernel group scheme. -/
def identityKernelSchemePoints :
    (L.functionPoints D m E (𝟙_ _)).ker ≃*
      (AffineEtaleReduction.affine (A := κ) E ⟶ L.identityKernelObject D m) :=
  (L.identityKernelFieldTests D m E).trans
    (L.identityKernelTestMulEquiv D m (AffineEtaleReduction.affine (A := κ) E)).symm

/-- Whole inclusion of every represented kernel point. -/
theorem identityKernelSchemePoints_inclusion
    (p : (L.functionPoints D m E (𝟙_ _)).ker) :
    (L.identityKernelSchemePoints D m E p) ≫ L.identityKernelInclusion D m =
      L.identitySourceTest D m E p.val :=
  congrArg Subtype.val ((L.identityKernelTestMulEquiv D m (AffineEtaleReduction.affine (A := κ) E)).apply_symm_apply _)

/-- Complete quotient coordinates of the same scheme kernel point. -/
theorem identityKernelSchemePoints_coordinates
    (p : (L.functionPoints D m E (𝟙_ _)).ker) (b : L.componentResidueRing D m) :
    AffineEtaleReduction.coordinates (L.identityKernelRing D m)
      (L.identityKernelSchemePoints D m E p) (L.identityKernelQuotient D m b) =
        ComponentAffine.fieldPointCoordinates p.val (L.residueRecovery D m E (b ⊗ₜ[κ] (1 : E))) := by
  have h := congrArg (fun q => AffineEtaleReduction.coordinates (L.componentResidueRing D m) q b)
    (L.identityKernelSchemePoints_inclusion D m E p)
  change AffineEtaleReduction.coordinates _ (_ ≫ AffineEtaleReduction.affineMap (L.identityKernelQuotient D m)) b = _ at h
  rw [← AffineEtaleReduction.affineMap_coordinates (L.identityKernelRing D m)
    (L.identityKernelSchemePoints D m E p), ← AffineEtaleReduction.affineMap_comp,
    AffineEtaleReduction.coordinates_affineMap] at h
  change AffineEtaleReduction.coordinates _ (L.identityKernelSchemePoints D m E p)
    (L.identityKernelQuotient D m b) =
      AffineEtaleReduction.coordinates _ (L.identitySourceTest D m E p.val) b at h
  rw [identitySourceTest_coordinates] at h
  exact h

/-- Left scalar action retains all residue field-test coefficients. -/
theorem identitySourceTest_scalar (σ : E ≃ₐ[κ] E)
    (p : ComponentPointGroup.Points (L.extendedGeometricGroup D m E)) :
    L.identitySourceTest D m E (L.galoisSourcePointRepresentation D m E σ p) =
      KernelPoint.fieldActor E (L.componentResidueRing D m) σ (L.identitySourceTest D m E p) := by
  apply (AffineEtaleReduction.coordinatesEquiv (L.componentResidueRing D m)).injective
  apply AlgHom.ext
  intro b
  change AffineEtaleReduction.coordinates _ (L.identitySourceTest D m E
    (L.galoisSourcePointRepresentation D m E σ p)) b =
      AffineEtaleReduction.coordinates _ (KernelPoint.fieldActor E (L.componentResidueRing D m) σ
        (L.identitySourceTest D m E p)) b
  rw [identitySourceTest_coordinates, KernelPoint.fieldActor_coordinates]
  change ComponentAffine.fieldPointCoordinates (L.scalarPoints D m E σ.symm p)
    (L.residueRecovery D m E (b ⊗ₜ[κ] (1 : E))) = _
  rw [scalarPoints_coordinates, scalarRingEquiv_recovery, map_one, AlgEquiv.symm_symm]
  exact congrArg σ (L.identitySourceTest_coordinates D m E p b).symm

/-- Scalar automorphism of the same entire Pi kernel. -/
def identityKernelActor (σ : E ≃ₐ[κ] E) := LangPointCorrection.kernelActor
  (L.functionPoints D m E (𝟙_ _))
  (L.galoisSourcePointRepresentation D m E σ)
  (L.galoisTargetPointRepresentation D m E σ)
  (fun p => (L.galoisTargetPointAction_pi D m E σ p).symm)

/-- Every kernel scheme point retains the same full scalar action. -/
theorem identityKernelSchemePoints_scalar (σ : E ≃ₐ[κ] E)
    (p : (L.functionPoints D m E (𝟙_ _)).ker) :
    L.identityKernelSchemePoints D m E (L.identityKernelActor D m E σ p) =
      KernelPoint.fieldActor E (L.identityKernelRing D m) σ (L.identityKernelSchemePoints D m E p) := by
  apply (L.identityKernelTestMulEquiv D m (AffineEtaleReduction.affine (A := κ) E)).injective
  apply Subtype.ext
  change (L.identityKernelSchemePoints D m E (L.identityKernelActor D m E σ p)) ≫
    L.identityKernelInclusion D m =
      (KernelPoint.fieldActor E (L.identityKernelRing D m) σ (L.identityKernelSchemePoints D m E p)) ≫
        L.identityKernelInclusion D m
  rw [identityKernelSchemePoints_inclusion]
  change L.identitySourceTest D m E (L.galoisSourcePointRepresentation D m E σ p.val) = _
  rw [identitySourceTest_scalar]
  change (ComponentAffine.algebraIso σ).hom ≫ L.identitySourceTest D m E p.val =
    ((ComponentAffine.algebraIso σ).hom ≫ L.identityKernelSchemePoints D m E p) ≫ L.identityKernelInclusion D m
  exact (congrArg (fun q => (ComponentAffine.algebraIso σ).hom ≫ q)
    (L.identityKernelSchemePoints_inclusion D m E p)).symm.trans
      (Category.assoc _ _ _).symm

end LocalDensityMass.BasedLattice
