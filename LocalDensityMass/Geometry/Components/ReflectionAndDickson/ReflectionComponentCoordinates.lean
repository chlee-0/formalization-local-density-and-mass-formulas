import LocalDensityMass.Manuscript.Section04.ConstantComponentScheme
import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionComponents
import LocalDensityMass.Foundations.LatticeTheory.GeometricIntegralLifts
import LocalDensityMass.Geometry.Smoothening.SmoothResidueEvaluationBasic

/-! Whole component coordinates of smooth integral reflection
points. The old canonical classes and both scalar projections agree. -/
noncomputable section
open Module CategoryTheory AlgebraicGeometry MonoidalCategory
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.BasedLattice
open IsLocalRing NaiveOrthogonal AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
local instance reflectionCoordinatesResidueAlgebra : Algebra κ (L.componentResidueRing D m) := L.componentResidueRingAlgebra D m
local instance reflectionCoordinatesResidueGroup : GrpObj (L.componentResidueObject D m) := L.componentResidueGroupObject D m
local instance reflectionCoordinatesGeometricGroup : GrpObj (L.geometricModelGroup D m) := L.geometricGroupObject D m
local instance reflectionCoordinatesComponentGroup : Group (L.geometricComponentGroup D m) := L.componentGroupStructure D m
local instance reflectionCoordinatesTargetGroup : GrpObj (L.componentTargetObject D m) := L.componentTargetGroup D m
variable (S : Type u) [CommRing S] [Algebra A S] [Algebra.Smooth A S]

/-- Special-fibre evaluation of each smooth point. -/
def smoothClosurePoint
    (ρ : letI : Algebra A (AlgebraicClosure κ) := ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
      S →ₐ[A] AlgebraicClosure κ) (p : NaiveOrthogonal.Point L.gram S) :
    AffineEtaleReduction.affine (A := κ) (AlgebraicClosure κ) ⟶ L.componentResidueObject D m :=
  AffineEtaleReduction.affineMap (L.smoothResidueEvaluation D m ρ p)

/-- Entire carrier values identify the geometric point, using residue-test comparison and the same integral lift. -/
theorem smoothClosurePoint_geometric
    (ρ : letI : Algebra A (AlgebraicClosure κ) := ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
      S →ₐ[A] AlgebraicClosure κ) (p : NaiveOrthogonal.Point L.gram S) :
    L.residueFieldPointsMulEquiv D m (L.smoothClosurePoint D m S ρ p) =
      L.integralLiftGeometricPoint D m S ρ (L.isometryAlgebraMap D m S p) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A (AlgebraicClosure κ) := ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  apply L.geometricPointCoordinates_injective D m
  apply AlgHom.ext
  intro r
  rw [L.residueFieldPoints_carrier D m,L.integralLiftGeometricPoint_coordinates D m]
  change AffineEtaleReduction.coordinates (L.componentResidueRing D m)
    (AffineEtaleReduction.affineMap (L.smoothResidueEvaluation D m ρ p)) (1 ⊗ₜ[A] r) = _
  rw [AffineEtaleReduction.coordinates_affineMap]
  exact AlgHom.congr_fun (L.smoothResidueEvaluation_carrier D m ρ p) r

/-- Component-label point of the constant scheme iso. -/
def constantLabelPoint (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
    (c : L.geometricComponentGroup D m) :
    AffineEtaleReduction.affine (A := κ) (AlgebraicClosure κ) ⟶ L.componentTargetObject D m :=
  AffineEtaleReduction.affineMap
    (((Algebra.ofId κ (AlgebraicClosure κ)).comp (Pi.evalAlgHom κ (fun _ => κ) c)).comp
      (L.constantComponentAlgEquiv D m hm).toAlgHom)

/-- Every smooth-target reflection has the same canonical component,
with all coefficient values. No new component label is chosen. -/
theorem smoothClosureReflection_component
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
    (i : ℕ) (hi : i ∈ L.residualIndices D)
    (ρ : letI : Algebra A (AlgebraicClosure κ) := ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
      S →ₐ[A] AlgebraicClosure κ)
    (p : L.TensorReflectionPoint D.uniformizer i D.uniformizer_irreducible.ne_zero S) :
    L.smoothClosurePoint D m S ρ
      (L.reflectionMatrixPoint D.uniformizer i D.uniformizer_irreducible.ne_zero p) ≫
        L.residueComponentGroupMap D m =
      L.constantLabelPoint D m hm (L.reflectionComponentElement D m i hi) := by
  letI : Algebra A (AlgebraicClosure κ) := ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  apply (AffineEtaleReduction.coordinatesEquiv (L.invariantComponentAlgebra D m)).injective
  change AffineEtaleReduction.coordinates (L.invariantComponentAlgebra D m) (_ ≫ _) =
    AffineEtaleReduction.coordinates (L.invariantComponentAlgebra D m) (AffineEtaleReduction.affineMap _)
  rw [L.residueComponentGroupMap_fieldCoordinates D m,AffineEtaleReduction.coordinates_affineMap]
  apply AlgHom.ext
  intro f
  change L.geometricComponentPointHom D m
    (L.residueFieldPointsMulEquiv D m (L.smoothClosurePoint D m S ρ _)) f = _
  rw [L.smoothClosurePoint_geometric D m S]
  change f.val (L.geometricComponentClass D m
    (L.geometricReflectionPoint D m i S ρ p (closedPoint (AlgebraicClosure κ)))) = _
  have hclass := (L.reflection_component_eq_canonical D m i hi S ρ p
    (closedPoint (AlgebraicClosure κ))).trans
      (L.reflectionComponentElement_class D m i hi).symm
  exact (congrArg f.val hclass).trans
    (L.constantComponentCoordinates_value D m hm f (L.reflectionComponentElement D m i hi)).symm

/-- Scalar composition retains the A-reduction law. -/
def smoothClosureScalarMap {T : Type u} [CommRing T] [Algebra κ T]
    (τ : T →ₐ[κ] AlgebraicClosure κ)
    (ρ : letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra; S →ₐ[A] T) :
    letI : Algebra A (AlgebraicClosure κ) := ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
    S →ₐ[A] AlgebraicClosure κ := by
  letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
  letI : Algebra A (AlgebraicClosure κ) := ((algebraMap κ (AlgebraicClosure κ)).comp D.reduction).toAlgebra
  exact { toRingHom := τ.toRingHom.comp ρ.toRingHom
          commutes' a := (congrArg τ (ρ.commutes a)).trans (τ.commutes (D.reduction a)) }

/-- Whole special-fibre tensor coefficients commute with the receiving
field scalar map, rather than merely matching selected matrix entries. -/
theorem smoothClosurePoint_scalar {T : Type u} [CommRing T] [Algebra κ T]
    (τ : T →ₐ[κ] AlgebraicClosure κ)
    (ρ : letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra; S →ₐ[A] T)
    (p : NaiveOrthogonal.Point L.gram S) :
    AffineEtaleReduction.affineMap τ ≫
      AffineEtaleReduction.affineMap (L.smoothResidueEvaluation D m ρ p) =
      L.smoothClosurePoint D m S (smoothClosureScalarMap D S τ ρ) p := by
  rw [← AffineEtaleReduction.affineMap_comp]
  congr 1
  apply AlgHom.ext
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add,AlgHom.comp_apply] at hx hy ⊢; rw [hx,hy]
  | tmul a r =>
    change τ (algebraMap κ T a * ρ (L.isometryAlgebraMap D m S p r)) =
      algebraMap κ (AlgebraicClosure κ) a * τ (ρ (L.isometryAlgebraMap D m S p r))
    rw [map_mul,τ.commutes]

end LocalDensityMass.BasedLattice
