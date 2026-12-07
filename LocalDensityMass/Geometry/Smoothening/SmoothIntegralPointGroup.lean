import LocalDensityMass.Geometry.Components.ReflectionAndDickson.UnramifiedReflection
import LocalDensityMass.Geometry.Smoothening.SmoothIntegralPointGroupBasic

/-! Smooth-algebra isometries reduce by a hom into the same
geometric group. Entire coordinates and both pullback projections agree
with the retained integral-lift evaluation. -/
noncomputable section
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits IsLocalRing
open scoped CategoryTheory.MonObj CategoryTheory.Obj
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [IsAdicComplete (maximalIdeal A) A] [CharZero A]
    [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ)
attribute [local instance] smoothIntegralGeometricGroup smoothIntegralComponentGroup
variable (S : Type u) [CommRing S] [Algebra A S] [Algebra.Smooth A S]

/-- Scalar precomposition and the inverse of both geometric projections
construct the same geometric point hom on every smooth test. -/
def smoothIsometryGeometricHom (m : ℕ) :
    letI : Algebra A (AlgebraicClosure κ) :=
      ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    (S →ₐ[A] AlgebraicClosure κ) →
      (NaiveOrthogonal.Point L.gram S →* ComponentPointGroup.Points (L.geometricModelGroup D m)) := by
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  intro ρ
  let f : (AffineEtaleReduction.affine (A := A) S ⟶
      AffineEtaleReduction.affine (A := A) (L.geometricDilatationStage D m).carrier) →*
      (Over.mk (geometricResidueMap (A := A) D) ⟶
        AffineEtaleReduction.affine (A := A) (L.geometricDilatationStage D m).carrier) :=
    { toFun := fun p => AffineEtaleReduction.affineMap ρ ≫ p
      map_one' := MonObj.comp_one _
      map_mul' := fun p q => MonObj.comp_mul _ p q }
  exact ((ScalarFiber.pointsMulEquiv (geometricResidueMap (A := A) D)
    (AffineEtaleReduction.affine (A := A) (L.geometricDilatationStage D m).carrier)).symm.toMonoidHom.comp f).comp
      (L.smoothIsometryPointHom D S m)

/-- Equality to the entire integral-lift geometric point. -/
theorem smoothIsometryGeometricHom_eq (m : ℕ) :
    letI : Algebra A (AlgebraicClosure κ) :=
      ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    ∀ (ρ : S →ₐ[A] AlgebraicClosure κ) (g : NaiveOrthogonal.Point L.gram S),
      L.smoothIsometryGeometricHom D S m ρ g =
        L.integralLiftGeometricPoint D m S ρ (L.isometryAlgebraMap D m S g) := by
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  intro ρ g
  apply (ScalarFiber.pointsMulEquiv (geometricResidueMap (A := A) D)
    (AffineEtaleReduction.affine (A := A) (L.geometricDilatationStage D m).carrier)).injective
  change (ScalarFiber.pointsMulEquiv (geometricResidueMap (A := A) D)
    (AffineEtaleReduction.affine (A := A) (L.geometricDilatationStage D m).carrier))
    ((ScalarFiber.pointsMulEquiv (geometricResidueMap (A := A) D)
      (AffineEtaleReduction.affine (A := A) (L.geometricDilatationStage D m).carrier)).symm
      (AffineEtaleReduction.affineMap ρ ≫ L.smoothIsometryPointHom D S m g)) = _
  rw [MulEquiv.apply_symm_apply, smoothIsometryPointHom_coordinates]
  refine (AffineEtaleReduction.affineMap_comp
    (L.isometryAlgebraMap D m S g) ρ).symm.trans ?_
  apply Over.OverMorphism.ext
  exact (geometricAlgebraPoint_fst D _ S ρ (L.isometryAlgebraMap D m S g)).symm

/-- The component hom for each receiving smooth algebra and scalar map. -/
def smoothIsometryComponentHom (m : ℕ) :
    letI : Algebra A (AlgebraicClosure κ) :=
      ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    (S →ₐ[A] AlgebraicClosure κ) → (NaiveOrthogonal.Point L.gram S →* L.geometricComponentGroup D m) := by
  letI : Algebra A (AlgebraicClosure κ) :=
    ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  intro ρ
  exact (L.componentProjection D m).comp (L.smoothIsometryGeometricHom D S m ρ)
end LocalDensityMass.BasedLattice
