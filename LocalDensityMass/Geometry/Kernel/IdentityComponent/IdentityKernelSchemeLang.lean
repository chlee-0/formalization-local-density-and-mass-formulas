import LocalDensityMass.Geometry.Components.RationalDescent.FiniteFieldSchemeFrobeniusCore
import LocalDensityMass.Geometry.Components.RationalDescent.IdentityKernelFrobeniusPoints

/-! Kernel Frobenius/Lang scheme morphisms, full point values
and zero Frobenius differentials. Open orbits/Lang surjectivity remain open. -/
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
local instance kernelLangRingCommRing : CommRing (L.geometricComponentRing D m) := by
  letI : Algebra A (AlgebraicClosure κ) := ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  exact Algebra.TensorProduct.instCommRing
local instance kernelLangRingAlgebra : Algebra (AlgebraicClosure κ) (L.geometricComponentRing D m) :=
  L.geometricComponentRingAlgebra D m
local instance kernelLangResidueCommRing : CommRing (L.componentResidueRing D m) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  exact Algebra.TensorProduct.instCommRing
local instance kernelLangResidueAlgebra : Algebra κ (L.componentResidueRing D m) :=
  L.componentResidueRingAlgebra D m
local instance kernelLangKappaAlgebra : Algebra κ (AlgebraicClosure κ) :=
  ((algebraMap (AlgebraicClosure κ) (AlgebraicClosure κ)).comp (algebraMap κ (AlgebraicClosure κ))).toAlgebra
local instance kernelLangSourceRight : Algebra (AlgebraicClosure κ) (L.geometricComponentRing D m ⊗[AlgebraicClosure κ] (AlgebraicClosure κ)) := Algebra.TensorProduct.rightAlgebra
local instance kernelLangSourceGroup : GrpObj (L.extendedGeometricGroup D m (AlgebraicClosure κ)) := L.extendedGeometricGroupObject D m (AlgebraicClosure κ)
local instance kernelLangFieldCommRing : CommRing (L.residueFieldAlgebra D m (AlgebraicClosure κ)) :=
  L.residueFieldCommRing D m (AlgebraicClosure κ)
local instance kernelLangFieldRight : Algebra (AlgebraicClosure κ) (L.residueFieldAlgebra D m (AlgebraicClosure κ)) := L.residueFieldAlgebraAlgebra D m (AlgebraicClosure κ)
local instance kernelLangFieldGroup : GrpObj (L.fieldResidueObject D m (AlgebraicClosure κ)) := L.residueFieldGroup D m (AlgebraicClosure κ)
local instance kernelLangTargetRight : Algebra (AlgebraicClosure κ) (L.componentFieldAlgebra D m (AlgebraicClosure κ)) := L.componentFieldAlgebraAlgebra D m (AlgebraicClosure κ)
local instance kernelLangTargetModule : Module (AlgebraicClosure κ) (L.componentFieldAlgebra D m (AlgebraicClosure κ)) := by
  letI : Algebra (AlgebraicClosure κ) (L.componentFieldAlgebra D m (AlgebraicClosure κ)) := L.componentFieldAlgebraAlgebra D m (AlgebraicClosure κ)
  exact Algebra.toModule
local instance kernelLangTargetGroup : GrpObj (AffineEtaleReduction.affine (A := (AlgebraicClosure κ)) (L.componentFieldAlgebra D m (AlgebraicClosure κ))) :=
  L.componentFieldGroup D m (AlgebraicClosure κ)
local instance kernelLangClassGroup : Group (L.extendedComponentGroup D m (AlgebraicClosure κ)) := L.extendedComponentGroupStructure D m (AlgebraicClosure κ)
local instance kernelLangClassFinite : Finite (L.extendedComponentGroup D m (AlgebraicClosure κ)) := L.extendedComponentGroup_finite D m (AlgebraicClosure κ)
local instance kernelLangClassFintype : Fintype (L.extendedComponentGroup D m (AlgebraicClosure κ)) := Fintype.ofFinite _
local instance kernelLangClassDecidable : DecidableEq (L.extendedComponentGroup D m (AlgebraicClosure κ)) := Classical.decEq _

local instance kernelLangFunctionAlgebra : Algebra (AlgebraicClosure κ) (L.extendedComponentGroup D m (AlgebraicClosure κ) → (AlgebraicClosure κ)) :=
  Function.algebra (L.extendedComponentGroup D m (AlgebraicClosure κ)) (AlgebraicClosure κ)

local instance kernelLangOwnFieldGroup : GrpObj
    (AffineEtaleReduction.affine (A := (AlgebraicClosure κ)) (L.extendedComponentGroup D m (AlgebraicClosure κ) → (AlgebraicClosure κ))) :=
  L.functionTargetGroup D m (AlgebraicClosure κ)

local instance kernelLangResidueGroup : GrpObj
    (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) :=
  L.componentResidueGroupObject D m

local instance kernelLangInvariantGroup : GrpObj
    (AffineEtaleReduction.affine (A := κ) (L.invariantComponentAlgebra D m)) :=
  L.componentTargetGroup D m

local instance kernelLangFieldModule : Module (AlgebraicClosure κ) (L.residueFieldAlgebra D m (AlgebraicClosure κ)) := by
  letI : Algebra (AlgebraicClosure κ) (L.residueFieldAlgebra D m (AlgebraicClosure κ)) := L.residueFieldAlgebraAlgebra D m (AlgebraicClosure κ)
  exact Algebra.toModule

local instance kernelLangKernelGroup : GrpObj
    (AffineEtaleReduction.affine (A := κ) (L.identityKernelRing D m)) := L.identityKernelGroup D m
local instance kernelLangKernelObjectGroup : GrpObj (L.identityKernelObject D m) := L.identityKernelGroup D m
local instance kernelLangResidueModule : Module κ (L.componentResidueRing D m) := Algebra.toModule
local instance kernelLangScalarModule : Module κ (AlgebraicClosure κ) := Algebra.toModule
local instance kernelLangKernelSelfTower : IsScalarTower κ κ (L.identityKernelRing D m) :=
  ⟨fun r s x => (smul_smul r s x).symm⟩
local instance kernelLangKernelAlgebraSelfTower :
    @IsScalarTower κ κ (L.identityKernelRing D m)
      (Algebra.toSMul : SMul κ κ)
      (Algebra.toSMul : SMul κ (L.identityKernelRing D m))
      (Algebra.toSMul : SMul κ (L.identityKernelRing D m)) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

/-- Q-power algebra endomorphism of same kernel quotient. -/
def identityKernelFrobeniusCoordinateMap := FiniteFieldScheme.coordinateFrobenius κ (L.identityKernelRing D m)

/-- Kernel Frobenius scheme endomorphism over kappa. -/
def identityKernelFrobeniusMorphism := FiniteFieldScheme.frobenius κ (L.identityKernelRing D m)

/-- Entire group operations derive true Frobenius IsMonHom. -/
theorem identityKernelFrobeniusMorphism_isMonHom : IsMonHom (L.identityKernelFrobeniusMorphism D m) :=
  FiniteFieldScheme.frobenius_isMonHom κ (L.identityKernelRing D m)

/-- Full quotient map commutes with ring Frobenius on both sides. -/
theorem identityKernelFrobenius_quotient :
    (L.identityKernelQuotient D m).comp
      (FiniteFieldScheme.coordinateFrobenius κ (L.componentResidueRing D m)) =
        (L.identityKernelFrobeniusCoordinateMap D m).comp (L.identityKernelQuotient D m) :=
  FiniteFieldScheme.coordinateFrobenius_natural κ (L.componentResidueRing D m) (L.identityKernelQuotient D m)

/-- Whole old-closure point action is postcomposition with same Frobenius scheme morphism. -/
theorem identityKernelFrobeniusMorphism_points
    (p : AffineEtaleReduction.affine (A := κ) (AlgebraicClosure κ) ⟶ L.identityKernelObject D m) :
    p ≫ L.identityKernelFrobeniusMorphism D m = L.identityKernelSchemeFrobenius D m p := by
  apply (AffineEtaleReduction.coordinatesEquiv (L.identityKernelRing D m)).injective
  apply AlgHom.ext
  intro r
  exact (FiniteFieldScheme.frobenius_coordinates κ (L.identityKernelRing D m) p r).trans
    (L.identityKernelSchemeFrobenius_coordinates D m p r).symm

/-- Lang scheme map uses same inverse/product and Frobenius. No group-hom assertion. -/
def identityKernelLangMorphism := FiniteFieldScheme.lang κ (L.identityKernelRing D m)

/-- Entire ring map of the kernel Lang scheme morphism. -/
def identityKernelLangCoordinateMap := AffineEtaleReduction.coordinates (L.identityKernelRing D m)
  (L.identityKernelLangMorphism D m)

/-- Entire Lang coordinate map retains antipode/Frobenius/full tensor comultiplication. -/
theorem identityKernelLangCoordinateMap_formula :
    L.identityKernelLangCoordinateMap D m =
      (Algebra.TensorProduct.lift (AffineEtaleReduction.coinverse (A := κ) (L.identityKernelRing D m))
        (L.identityKernelFrobeniusCoordinateMap D m) (fun _ _ => Commute.all _ _)).comp
          (AffineEtaleReduction.comultiplication (A := κ) (L.identityKernelRing D m)) := by
  change AffineEtaleReduction.coordinates _
    ((𝟙 (AffineEtaleReduction.affine (A := κ) (L.identityKernelRing D m)))⁻¹ *
      AffineEtaleReduction.affineMap (L.identityKernelFrobeniusCoordinateMap D m)) = _
  rw [AffineEtaleReduction.coordinates_mul, AffineEtaleReduction.coordinates_affineMap]
  rfl

/-- Every geometric point evaluates same Lang scheme morphism as the retained point map. -/
theorem identityKernelLangMorphism_points
    (p : AffineEtaleReduction.affine (A := κ) (AlgebraicClosure κ) ⟶ L.identityKernelObject D m) :
    p ≫ L.identityKernelLangMorphism D m = L.identityKernelSchemeLang D m p := by
  exact (FiniteFieldScheme.lang_points κ (L.identityKernelRing D m)
    (AffineEtaleReduction.affine (A := κ) (AlgebraicClosure κ)) p).trans
      (congrArg (fun q => p⁻¹ * q) (L.identityKernelFrobeniusMorphism_points D m p))

/-- The entire retained kernel Lang is literally same scheme postcomposition. -/
theorem identityKernelLangMorphism_comp_schemePoint (p : (L.geometricPiPointHom D m).ker) :
    (L.identityKernelSchemePoints D m (AlgebraicClosure κ) p) ≫ L.identityKernelLangMorphism D m =
      L.identityKernelSchemePoints D m (AlgebraicClosure κ) (L.geometricPiKernelLang D m p) := by
  rw [identityKernelLangMorphism_points, identityKernelSchemePoints_lang]

/-- The boundary case: residue field-rational Lang points all map to identity, not a rational-surjectivity statement. -/
theorem identityKernelLangMorphism_rational
    (p : AffineEtaleReduction.affine (A := κ) κ ⟶ L.identityKernelObject D m) :
    p ≫ L.identityKernelLangMorphism D m = 1 :=
  FiniteFieldScheme.lang_rational_points κ (L.identityKernelRing D m) p

/-- Every kernel coordinate has zero Frobenius universal differential. -/
theorem identityKernelFrobenius_kaehler (r : L.identityKernelRing D m) :
    KaehlerDifferential.D κ (L.identityKernelRing D m) (L.identityKernelFrobeniusCoordinateMap D m r) = 0 :=
  FiniteFieldScheme.frobenius_kaehler κ (L.identityKernelRing D m) r

/-- Whole kernel cotangent Frobenius map at every rational point is zero. -/
theorem identityKernelFrobenius_pointDifferential (ε : L.identityKernelRing D m →ₐ[κ] κ) :
    AffineEtaleReduction.IdentityDifferential.map (L.identityKernelRing D m)
      (ε.comp (L.identityKernelFrobeniusCoordinateMap D m)) ε (L.identityKernelFrobeniusCoordinateMap D m) rfl = 0 :=
  FiniteFieldScheme.frobenius_pointDifferential κ (L.identityKernelRing D m) ε

local instance kernelLangTensorRight : Algebra (AlgebraicClosure κ)
    (L.identityKernelRing D m ⊗[κ] AlgebraicClosure κ) := Algebra.TensorProduct.rightAlgebra

/-- Scalar Frobenius fixes all right-field coefficients. -/
def identityKernelScalarFrobenius := FiniteFieldScheme.scalarCoordinateFrobenius κ
  (L.identityKernelRing D m) (AlgebraicClosure κ)

theorem identityKernelScalarFrobenius_tmul (r : L.identityKernelRing D m) (a : AlgebraicClosure κ) :
    L.identityKernelScalarFrobenius D m (r ⊗ₜ[κ] a) = (r ^ Fintype.card κ) ⊗ₜ[κ] a := rfl

/-- Entire geometric kernel scalar Frobenius has zero universal differential, not just zero on rational values. -/
theorem identityKernelScalarFrobenius_kaehler (z : L.identityKernelRing D m ⊗[κ] AlgebraicClosure κ) :
    KaehlerDifferential.D (AlgebraicClosure κ) (L.identityKernelRing D m ⊗[κ] AlgebraicClosure κ)
      (L.identityKernelScalarFrobenius D m z) = 0 :=
  FiniteFieldScheme.scalarFrobenius_kaehler κ (L.identityKernelRing D m) (AlgebraicClosure κ) z

/-- Whole Frobenius cotangent map at every geometric point is zero with point pulled back correctly. -/
theorem identityKernelScalarFrobenius_pointDifferential
    (ε : L.identityKernelRing D m ⊗[κ] AlgebraicClosure κ →ₐ[AlgebraicClosure κ] AlgebraicClosure κ) :
    AffineEtaleReduction.IdentityDifferential.map (L.identityKernelRing D m ⊗[κ] AlgebraicClosure κ)
      (ε.comp (L.identityKernelScalarFrobenius D m)) ε (L.identityKernelScalarFrobenius D m) rfl = 0 :=
  FiniteFieldScheme.scalarFrobenius_pointDifferential κ (L.identityKernelRing D m) (AlgebraicClosure κ) ε

end LocalDensityMass.BasedLattice
