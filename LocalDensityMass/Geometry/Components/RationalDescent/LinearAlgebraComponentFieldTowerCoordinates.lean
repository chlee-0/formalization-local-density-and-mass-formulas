import LocalDensityMass.Geometry.Components.RationalDescent.ComponentFieldTowerCoordinates
import LocalDensityMass.Geometry.Components.RationalDescent.FieldSchemeComponentQuotient

/-! Same source and component field algebras: identity and tower
coordinate equivalences and entire comparison squares. Source witnesses
are retained. Identification with iterated pullback group structures is separate. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace LocalDensityMass.BasedLattice
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
variable (K E : Type u) [Field K] [Field E] [Algebra κ K] [Algebra κ E]
  [Algebra K E] [IsScalarTower κ K E]
local instance towerResidueAlgebra : Algebra κ (L.componentResidueRing D m) :=
  L.componentResidueRingAlgebra D m
local instance towerComponentRing : CommRing (L.componentFieldAlgebra D m K) :=
  L.componentFieldCommRing D m K
local instance towerResidueRing : CommRing (L.residueFieldAlgebra D m K) :=
  L.residueFieldCommRing D m K
local instance towerComponentAlgebra : Algebra K (L.componentFieldAlgebra D m K) :=
  L.componentFieldAlgebraAlgebra D m K
local instance towerResidueFieldAlgebra : Algebra K (L.residueFieldAlgebra D m K) :=
  L.residueFieldAlgebraAlgebra D m K
local instance towerResidueSMul : SMul K (L.residueFieldAlgebra D m K) :=
  Algebra.toSMul
local instance towerResidueModule : Module K (L.residueFieldAlgebra D m K) :=
  Algebra.toModule
local instance directComponentRing : CommRing (L.componentFieldAlgebra D m E) :=
  L.componentFieldCommRing D m E
local instance directResidueRing : CommRing (L.residueFieldAlgebra D m E) :=
  L.residueFieldCommRing D m E
local instance directComponentAlgebra : Algebra E (L.componentFieldAlgebra D m E) :=
  L.componentFieldAlgebraAlgebra D m E
local instance directResidueAlgebra : Algebra E (L.residueFieldAlgebra D m E) :=
  L.residueFieldAlgebraAlgebra D m E
local instance iteratedComponentAlgebra : Algebra E ((L.componentFieldAlgebra D m K) ⊗[K] E) :=
  Algebra.TensorProduct.rightAlgebra
local instance iteratedResidueRing : CommRing ((L.residueFieldAlgebra D m K) ⊗[K] E) :=
  Algebra.TensorProduct.instCommRing
local instance iteratedResidueAlgebra : Algebra E ((L.residueFieldAlgebra D m K) ⊗[K] E) :=
  Algebra.TensorProduct.rightAlgebra

/-- Target recovery for the κ→K→E scalar tower. -/
def componentFieldTowerEquiv :
    (L.componentFieldAlgebra D m K) ⊗[K] E ≃ₐ[E] L.componentFieldAlgebra D m E :=
  ComponentFieldTower.towerEquiv (k := κ) (K := K)

/-- Source recovery for the same tower and retained residue ring. -/
def residueFieldTowerEquiv :
    (L.residueFieldAlgebra D m K) ⊗[K] E ≃ₐ[E] L.residueFieldAlgebra D m E :=
  ComponentFieldTower.towerEquiv (k := κ) (K := K)

theorem componentFieldTowerEquiv_tmul
    (b : L.invariantComponentAlgebra D m) (a : K) (e : E) :
    L.componentFieldTowerEquiv D m K E ((b ⊗ₜ[κ] a) ⊗ₜ[K] e) =
      b ⊗ₜ[κ] (algebraMap K E a * e) :=
  ComponentFieldTower.towerEquiv_tmul b a e

theorem residueFieldTowerEquiv_tmul
    (r : L.componentResidueRing D m) (a : K) (e : E) :
    L.residueFieldTowerEquiv D m K E ((r ⊗ₜ[κ] a) ⊗ₜ[K] e) =
      r ⊗ₜ[κ] (algebraMap K E a * e) :=
  ComponentFieldTower.towerEquiv_tmul r a e

/-- Entire Π coordinate square, not just a generator equation. -/
theorem fieldComponentTower_square :
    (L.residueFieldTowerEquiv D m K E).toAlgHom.comp
      (ComponentAffineField.coordinateMap E (L.fieldComponentCoordinateMap D m K)) =
    (L.fieldComponentCoordinateMap D m E).comp
      (L.componentFieldTowerEquiv D m K E).toAlgHom :=
  ComponentFieldTower.towerEquiv_natural (L.residueComponentCoordinateMap D m)

/-- Genuine affine Over-E target iso retains the E structure projection. -/
def componentFieldTowerIso :
    L.fieldComponentObject D m E ≅
      AffineEtaleReduction.affine (A := E) ((L.componentFieldAlgebra D m K) ⊗[K] E) :=
  ComponentFieldTower.towerIso (k := κ) (K := K)

/-- Affine Over-E iso retains the same residue ring. -/
def residueFieldTowerIso :
    L.fieldResidueObject D m E ≅
      AffineEtaleReduction.affine (A := E) ((L.residueFieldAlgebra D m K) ⊗[K] E) :=
  ComponentFieldTower.towerIso (k := κ) (K := K)

/-- Whole scheme comparison commutes with two successive field changes. -/
theorem fieldComponentTower_scheme_square :
    L.fieldComponentMap D m E ≫ (L.componentFieldTowerIso D m K E).hom =
    (L.residueFieldTowerIso D m K E).hom ≫
      AffineEtaleReduction.affineMap (A := E)
        (T := (L.componentFieldAlgebra D m K) ⊗[K] E)
        (U := (L.residueFieldAlgebra D m K) ⊗[K] E)
        (ComponentAffineField.coordinateMap E (L.fieldComponentCoordinateMap D m K)) :=
  ComponentFieldTower.towerIso_natural (L.residueComponentCoordinateMap D m)

/-- The complete target Over-E projection survives the canonical tower iso. -/
theorem componentFieldTowerIso_projection :
    (L.componentFieldTowerIso D m K E).hom.left ≫
      (AffineEtaleReduction.affine (A := E) ((L.componentFieldAlgebra D m K) ⊗[K] E)).hom =
    (L.fieldComponentObject D m E).hom :=
  (L.componentFieldTowerIso D m K E).hom.w

theorem residueFieldTowerIso_projection :
    (L.residueFieldTowerIso D m K E).hom.left ≫
      (AffineEtaleReduction.affine (A := E) ((L.residueFieldAlgebra D m K) ⊗[K] E)).hom =
    (L.fieldResidueObject D m E).hom :=
  (L.residueFieldTowerIso D m K E).hom.w

/-- Three successive target changes have the same whole recovery map.
The inferred exact theorem type keeps the tensor algebra instances. -/
def componentFieldTowerCoherent (T : Type u) [Field T]
    [Algebra κ T] [Algebra K T] [Algebra E T]
    [IsScalarTower κ K T] [IsScalarTower κ E T] [IsScalarTower K E T] :=
  ComponentFieldTower.towerEquiv_coherent (k := κ) (K := K) (E := E) (T := T)
    (B := L.invariantComponentAlgebra D m)

/-- Three successive changes retain the same residue algebra. -/
def residueFieldTowerCoherent (T : Type u) [Field T]
    [Algebra κ T] [Algebra K T] [Algebra E T]
    [IsScalarTower κ K T] [IsScalarTower κ E T] [IsScalarTower K E T] :=
  ComponentFieldTower.towerEquiv_coherent (k := κ) (K := K) (E := E) (T := T)
    (B := L.componentResidueRing D m)

section Identity
local instance identityComponentAlgebra : Algebra κ (L.componentFieldAlgebra D m κ) :=
  L.componentFieldAlgebraAlgebra D m κ
local instance identityResidueAlgebra : Algebra κ (L.residueFieldAlgebra D m κ) :=
  L.residueFieldAlgebraAlgebra D m κ

/-- Scalar change along κ's identity recovers same target algebra. -/
def componentFieldIdentityEquiv :
    L.componentFieldAlgebra D m κ ≃ₐ[κ] L.invariantComponentAlgebra D m :=
  ComponentFieldTower.identityEquiv

/-- Scalar change along κ's identity recovers same residue algebra. -/
def residueFieldIdentityEquiv :
    L.residueFieldAlgebra D m κ ≃ₐ[κ] L.componentResidueRing D m :=
  ComponentFieldTower.identityEquiv

/-- The whole coordinate map, including all κ coefficients, is recovered. -/
theorem fieldComponentIdentity_square :
    (L.residueFieldIdentityEquiv D m).toAlgHom.comp
      (L.fieldComponentCoordinateMap D m κ) =
    (L.residueComponentCoordinateMap D m).comp
      (L.componentFieldIdentityEquiv D m).toAlgHom :=
  ComponentFieldTower.identityEquiv_natural (L.residueComponentCoordinateMap D m)
/-- Identity-field scheme iso with component coordinates. -/
def componentFieldIdentityIso :
    L.componentTargetObject D m ≅ L.fieldComponentObject D m κ :=
  ComponentFieldTower.identityIso

/-- Identity-field source scheme iso with same residue coordinates. -/
def residueFieldIdentityIso :
    AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m) ≅
      L.fieldResidueObject D m κ :=
  ComponentFieldTower.identityIso

/-- Entire identity-field comparison equals the retained scheme map. -/
theorem fieldComponentIdentity_scheme_square :
    L.residueComponentGroupMap D m ≫ (L.componentFieldIdentityIso D m).hom =
    (L.residueFieldIdentityIso D m).hom ≫ L.fieldComponentMap D m κ :=
  ComponentFieldTower.identityIso_natural (L.residueComponentCoordinateMap D m)

end Identity
end LocalDensityMass.BasedLattice
