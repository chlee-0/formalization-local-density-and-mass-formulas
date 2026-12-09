import LocalDensityMass.Geometry.Kernel.IdentityComponent.IdentityKernelFieldPoints
import LocalDensityMass.Geometry.Kernel.IdentityComponent.RationalPiLangCorrection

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
local instance kernelFrobeniusRingCommRing : CommRing (L.geometricComponentRing D m) := by
  letI : Algebra A (AlgebraicClosure κ) := ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  exact Algebra.TensorProduct.instCommRing
local instance kernelFrobeniusRingAlgebra : Algebra (AlgebraicClosure κ) (L.geometricComponentRing D m) :=
  L.geometricComponentRingAlgebra D m
local instance kernelFrobeniusResidueCommRing : CommRing (L.componentResidueRing D m) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  exact Algebra.TensorProduct.instCommRing
local instance kernelFrobeniusResidueAlgebra : Algebra κ (L.componentResidueRing D m) :=
  L.componentResidueRingAlgebra D m
local instance kernelFrobeniusKappaAlgebra : Algebra κ (AlgebraicClosure κ) :=
  ((algebraMap (AlgebraicClosure κ) (AlgebraicClosure κ)).comp (algebraMap κ (AlgebraicClosure κ))).toAlgebra
local instance kernelFrobeniusSourceRight : Algebra (AlgebraicClosure κ) (L.geometricComponentRing D m ⊗[AlgebraicClosure κ] (AlgebraicClosure κ)) := Algebra.TensorProduct.rightAlgebra
local instance kernelFrobeniusSourceGroup : GrpObj (L.extendedGeometricGroup D m (AlgebraicClosure κ)) := L.extendedGeometricGroupObject D m (AlgebraicClosure κ)
local instance kernelFrobeniusFieldCommRing : CommRing (L.residueFieldAlgebra D m (AlgebraicClosure κ)) :=
  L.residueFieldCommRing D m (AlgebraicClosure κ)
local instance kernelFrobeniusFieldRight : Algebra (AlgebraicClosure κ) (L.residueFieldAlgebra D m (AlgebraicClosure κ)) := L.residueFieldAlgebraAlgebra D m (AlgebraicClosure κ)
local instance kernelFrobeniusFieldGroup : GrpObj (L.fieldResidueObject D m (AlgebraicClosure κ)) := L.residueFieldGroup D m (AlgebraicClosure κ)
local instance kernelFrobeniusTargetRight : Algebra (AlgebraicClosure κ) (L.componentFieldAlgebra D m (AlgebraicClosure κ)) := L.componentFieldAlgebraAlgebra D m (AlgebraicClosure κ)
local instance kernelFrobeniusTargetModule : Module (AlgebraicClosure κ) (L.componentFieldAlgebra D m (AlgebraicClosure κ)) := by
  letI : Algebra (AlgebraicClosure κ) (L.componentFieldAlgebra D m (AlgebraicClosure κ)) := L.componentFieldAlgebraAlgebra D m (AlgebraicClosure κ)
  exact Algebra.toModule
local instance kernelFrobeniusTargetGroup : GrpObj (AffineEtaleReduction.affine (A := (AlgebraicClosure κ)) (L.componentFieldAlgebra D m (AlgebraicClosure κ))) :=
  L.componentFieldGroup D m (AlgebraicClosure κ)
local instance kernelFrobeniusClassGroup : Group (L.extendedComponentGroup D m (AlgebraicClosure κ)) := L.extendedComponentGroupStructure D m (AlgebraicClosure κ)
local instance kernelFrobeniusClassFinite : Finite (L.extendedComponentGroup D m (AlgebraicClosure κ)) := L.extendedComponentGroup_finite D m (AlgebraicClosure κ)
local instance kernelFrobeniusClassFintype : Fintype (L.extendedComponentGroup D m (AlgebraicClosure κ)) := Fintype.ofFinite _
local instance kernelFrobeniusClassDecidable : DecidableEq (L.extendedComponentGroup D m (AlgebraicClosure κ)) := Classical.decEq _

local instance kernelFrobeniusFunctionAlgebra : Algebra (AlgebraicClosure κ) (L.extendedComponentGroup D m (AlgebraicClosure κ) → (AlgebraicClosure κ)) :=
  Function.algebra (L.extendedComponentGroup D m (AlgebraicClosure κ)) (AlgebraicClosure κ)

local instance kernelFrobeniusOwnFieldGroup : GrpObj
    (AffineEtaleReduction.affine (A := (AlgebraicClosure κ)) (L.extendedComponentGroup D m (AlgebraicClosure κ) → (AlgebraicClosure κ))) :=
  L.functionTargetGroup D m (AlgebraicClosure κ)

local instance kernelFrobeniusResidueGroup : GrpObj
    (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) :=
  L.componentResidueGroupObject D m

local instance kernelFrobeniusInvariantGroup : GrpObj
    (AffineEtaleReduction.affine (A := κ) (L.invariantComponentAlgebra D m)) :=
  L.componentTargetGroup D m

local instance kernelFrobeniusFieldModule : Module (AlgebraicClosure κ) (L.residueFieldAlgebra D m (AlgebraicClosure κ)) := by
  letI : Algebra (AlgebraicClosure κ) (L.residueFieldAlgebra D m (AlgebraicClosure κ)) := L.residueFieldAlgebraAlgebra D m (AlgebraicClosure κ)
  exact Algebra.toModule

local instance kernelFrobeniusKernelGroup : GrpObj
    (AffineEtaleReduction.affine (A := κ) (L.identityKernelRing D m)) := L.identityKernelGroup D m
local instance kernelFrobeniusKernelObjectGroup : GrpObj (L.identityKernelObject D m) := L.identityKernelGroup D m
local instance kernelFrobeniusResidueModule : Module κ (L.componentResidueRing D m) := Algebra.toModule
local instance kernelFrobeniusScalarModule : Module κ (AlgebraicClosure κ) := Algebra.toModule

local instance schemeKernelFrobeniusKernelGroup : Group (L.geometricPiPointHom D m).ker := Subgroup.toGroup _
local instance kernelFrobeniusKernelMulOne : MulOne (L.geometricPiPointHom D m).ker := (schemeKernelFrobeniusKernelGroup L D m).toMulOne

/-- Old-closure q-power automorphism on points of the same kernel scheme. -/
def identityKernelSchemeFrobenius : MulAut
    (AffineEtaleReduction.affine (A := κ) (AlgebraicClosure κ) ⟶ L.identityKernelObject D m) :=
  KernelPoint.fieldActor (AlgebraicClosure κ) (L.identityKernelRing D m)
    (ClosureScalarLift.nativeAutomorphism (residueFrobenius (κ := κ)))

/-- Every quotient coordinate is raised to q=card kappa. -/
theorem identityKernelSchemeFrobenius_coordinates
    (p : AffineEtaleReduction.affine (A := κ) (AlgebraicClosure κ) ⟶ L.identityKernelObject D m)
    (b : L.identityKernelRing D m) :
    AffineEtaleReduction.coordinates (L.identityKernelRing D m)
      (L.identityKernelSchemeFrobenius D m p) b =
        (AffineEtaleReduction.coordinates (L.identityKernelRing D m) p b) ^ Fintype.card κ := by
  exact congrArg (fun φ => φ b)
    (KernelPoint.fieldActor_coordinates (AlgebraicClosure κ) (L.identityKernelRing D m)
      (ClosureScalarLift.nativeAutomorphism (residueFrobenius (κ := κ))) p)

/-- The entire kernel actor is literally the Frobenius automorphism. -/
theorem identityKernelActor_frobenius :
    L.identityKernelActor D m (AlgebraicClosure κ)
      (ClosureScalarLift.nativeAutomorphism (residueFrobenius (κ := κ))) =
        L.geometricPiKernelFrobenius D m := rfl

/-- Same scheme point equivalence intertwines q-power Frobenius on whole kernel points. -/
theorem identityKernelSchemePoints_frobenius (p : (L.geometricPiPointHom D m).ker) :
    L.identityKernelSchemePoints D m (AlgebraicClosure κ) (L.geometricPiKernelFrobenius D m p) =
      L.identityKernelSchemeFrobenius D m (L.identityKernelSchemePoints D m (AlgebraicClosure κ) p) :=
  L.identityKernelSchemePoints_scalar D m (AlgebraicClosure κ) _ p

/-- Lang map of q-power points of the kernel group scheme. -/
def identityKernelSchemeLang
    (p : AffineEtaleReduction.affine (A := κ) (AlgebraicClosure κ) ⟶ L.identityKernelObject D m) :=
  p⁻¹ * L.identityKernelSchemeFrobenius D m p

/-- Entire kernel Lang map agrees with the kernel scheme Lang map. -/
theorem identityKernelSchemePoints_lang (p : (L.geometricPiPointHom D m).ker) :
    L.identityKernelSchemePoints D m (AlgebraicClosure κ) (L.geometricPiKernelLang D m p) =
      L.identityKernelSchemeLang D m (L.identityKernelSchemePoints D m (AlgebraicClosure κ) p) := by
  change L.identityKernelSchemePoints D m (AlgebraicClosure κ)
    (p⁻¹ * L.geometricPiKernelFrobenius D m p) = _
  exact KernelPoint.lang_equiv (L.identityKernelSchemePoints D m (AlgebraicClosure κ))
    (L.geometricPiKernelFrobenius D m) (L.identityKernelSchemeFrobenius D m)
    (L.identityKernelSchemePoints_frobenius D m) p

/-- Surjectivity is equivalent for same map and q-power kernel scheme map. No Lang premise hidden. -/
theorem identityKernelLang_surjective_iff :
    Function.Surjective (L.geometricPiKernelLang D m) ↔
      Function.Surjective (L.identityKernelSchemeLang D m) :=
  KernelPoint.lang_surjective_iff (L.identityKernelSchemePoints D m (AlgebraicClosure κ))
    (L.geometricPiKernelFrobenius D m) (L.identityKernelSchemeFrobenius D m)
    (L.identityKernelSchemePoints_frobenius D m)

/-- Rational Pi assembly now uses the smooth connected kernel scheme's q-power Lang map. -/
theorem rationalPi_surjective_of_kernelSchemeLang
    (hLang : Function.Surjective (L.identityKernelSchemeLang D m)) :
    Function.Surjective (L.rationalPiPointHom D m) :=
  L.rationalPi_surjective_of_kernelLang D m ((L.identityKernelLang_surjective_iff D m).mpr hLang)

/-- Exact rational lifting obstruction in same kernel group scheme, with its full defect. -/
theorem rationalPi_preimage_iff_kernelSchemeLang
    (q : ComponentPointGroup.Points (AffineEtaleReduction.affine (A := κ) (L.invariantComponentAlgebra D m))) :
    (∃ p, L.rationalPiPointHom D m p = q) ↔
      ∃ k, L.identityKernelSchemeLang D m k =
        L.identityKernelSchemePoints D m (AlgebraicClosure κ) (L.rationalPiCorrectionDefect D m q) := by
  rw [rationalPi_preimage_iff_kernelLang]
  constructor
  · rintro ⟨p,hp⟩
    refine ⟨L.identityKernelSchemePoints D m (AlgebraicClosure κ) p, ?_⟩
    rw [← identityKernelSchemePoints_lang, hp]
  · rintro ⟨k,hk⟩
    let e := L.identityKernelSchemePoints D m (AlgebraicClosure κ)
    refine ⟨e.symm k, e.injective ?_⟩
    exact (L.identityKernelSchemePoints_lang D m (e.symm k)).trans
      ((congrArg (L.identityKernelSchemeLang D m) (e.apply_symm_apply k)).trans hk)

end LocalDensityMass.BasedLattice
