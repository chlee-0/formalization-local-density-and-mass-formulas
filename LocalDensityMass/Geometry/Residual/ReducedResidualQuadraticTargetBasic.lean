import LocalDensityMass.Geometry.Residual.ResidualQuadraticTargetCoordinates
import LocalDensityMass.Foundations.AffineGeometry.Coordinates.ReducedCoordinatesBasic
import LocalDensityMass.Foundations.OrthogonalGroups.ResidueQuadraticMapBasic
import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentResidueSmoothBasic
import LocalDensityMass.Geometry.Smoothening.SmoothFieldReduced

/-! The reduced residual target and the unique factor of the coordinate map. Reduction is derived from terminal smoothness. Group
structure and scheme group-morphism diagrams are separate obligations. -/
noncomputable section
open CategoryTheory AlgebraicGeometry IsLocalRing
open scoped TensorProduct
universe u

namespace LocalDensityMass.BasedLattice
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- All reduced receiving algebras recover both full matrix arrays faithfully. -/
def residualReducedQuadraticPointsEquiv (i : ℕ) (T : Type u)
    [CommRing T] [Algebra κ T] [IsReduced T] :
    letI := L.residualModule D i
    (L.residualReducedQuadraticRing D i →ₐ[κ] T) ≃
      QuadraticOrthogonal.pointGroup (L.residualQuadraticBasis D i)
        (L.residualQuadratic D i) T := by
  letI := L.residualModule D i
  exact ReducedCoordinates.testsEquiv.trans
    (QuadraticOrthogonal.represented (L.residualQuadraticBasis D i) (L.residualQuadratic D i))

/-- Canonical reduced coordinates of a full point over a reduced ring. -/
def residualReducedQuadraticPointCoordinates (i : ℕ) (T : Type u)
    [CommRing T] [Algebra κ T] [IsReduced T] :
    letI := L.residualModule D i
    QuadraticOrthogonal.pointGroup (L.residualQuadraticBasis D i) (L.residualQuadratic D i) T →
      (L.residualReducedQuadraticRing D i →ₐ[κ] T) := by
  letI := L.residualModule D i
  exact fun p => (L.residualReducedQuadraticPointsEquiv D i T).symm p

/-- Both full arrays are retained by the canonical reduced coordinates. -/
theorem residualReducedQuadraticPointCoordinates_comp (i : ℕ) (T : Type u)
    [CommRing T] [Algebra κ T] [IsReduced T] :
    letI := L.residualModule D i
    ∀ p : QuadraticOrthogonal.pointGroup (L.residualQuadraticBasis D i) (L.residualQuadratic D i) T,
    (L.residualReducedQuadraticPointCoordinates D i T p).comp
      (L.residualReducedQuadraticQuotient D i) =
        (QuadraticOrthogonal.represented (L.residualQuadraticBasis D i) (L.residualQuadratic D i)).symm p := by
  letI := L.residualModule D i
  intro p
  exact ReducedCoordinates.factor_comp
    ((QuadraticOrthogonal.represented (L.residualQuadraticBasis D i) (L.residualQuadratic D i)).symm p)

variable [IsAdicComplete (maximalIdeal A) A]
  (m : ℕ) (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)

include hm in
/-- Terminal smoothness gives reducedness of its special fibre. -/
theorem componentResidueRing_reduced : IsReduced (L.componentResidueRing D m) := by
  letI := L.componentResidueRingAlgebra D m
  letI := L.componentResidueRing_smooth D m hm
  exact SmoothFieldReduced.reduced (K := κ) (R := L.componentResidueRing D m)

/-- φ_i coordinates factor through reduced H_i. Every premise comes
from the same terminal source. -/
def residueReducedQuadraticCoordinates (i : ℕ) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI := L.residualModule D i
    letI := L.residualModule_tower D i
    letI := L.componentResidueRingAlgebra D m
    letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
    L.residualReducedQuadraticRing D i →ₐ[κ] L.componentResidueRing D m := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.residualModule D i
  letI := L.residualModule_tower D i
  letI := L.componentResidueRingAlgebra D m
  letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
  letI := L.componentResidueRing_reduced D m hm
  exact ReducedCoordinates.factor (L.residueQuadraticCoordinates D m hm i)

/-- The entire full target coordinate map is recovered. -/
theorem residueReducedQuadraticCoordinates_comp (i : ℕ) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI := L.residualModule D i
    letI := L.residualModule_tower D i
    letI := L.componentResidueRingAlgebra D m
    letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
    (L.residueReducedQuadraticCoordinates D m hm i).comp
      (L.residualReducedQuadraticQuotient D i) = L.residueQuadraticCoordinates D m hm i := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.residualModule D i
  letI := L.residualModule_tower D i
  letI := L.componentResidueRingAlgebra D m
  letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
  letI := L.componentResidueRing_reduced D m hm
  exact ReducedCoordinates.factor_comp _

/-- φ_i into the reduced affine target. -/
def residueReducedQuadraticSchemeMap (i : ℕ) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI := L.residualModule D i
    letI := L.residualModule_tower D i
    letI := L.componentResidueRingAlgebra D m
    letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
    L.componentResidueScheme D m ⟶ L.residualReducedQuadraticScheme D i := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.residualModule D i
  letI := L.residualModule_tower D i
  letI := L.componentResidueRingAlgebra D m
  letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
  exact Spec.map (CommRingCat.ofHom (L.residueReducedQuadraticCoordinates D m hm i).toRingHom)

/-- Both scheme factors: the reduced factor recovers the full map. -/
theorem residueReducedQuadraticSchemeMap_comp (i : ℕ) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI := L.residualModule D i
    letI := L.residualModule_tower D i
    letI := L.componentResidueRingAlgebra D m
    letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
    L.residueReducedQuadraticSchemeMap D m hm i ≫ L.residualReducedQuadraticInclusion D i =
      L.residueQuadraticSchemeMap D m hm i := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.residualModule D i
  letI := L.residualModule_tower D i
  letI := L.componentResidueRingAlgebra D m
  letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]
  exact congrArg (fun f => Spec.map (CommRingCat.ofHom f.toRingHom))
    (L.residueReducedQuadraticCoordinates_comp D m hm i)

/-- The κ projection is retained by the reduced factor. -/
theorem residueReducedQuadraticSchemeMap_structure (i : ℕ) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI := L.residualModule D i
    letI := L.residualModule_tower D i
    letI := L.componentResidueRingAlgebra D m
    letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
    L.residueReducedQuadraticSchemeMap D m hm i ≫ L.residualReducedQuadraticProjection D i =
      L.componentResidueProjection D m := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.residualModule D i
  letI := L.residualModule_tower D i
  letI := L.componentResidueRingAlgebra D m
  letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
  rw [← L.residualReducedQuadraticInclusion_structure D i, ← Category.assoc,
    L.residueReducedQuadraticSchemeMap_comp D m hm i]
  exact L.residueQuadraticSchemeMap_structure D m hm i

def residueReducedQuadraticMap (i : ℕ) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI := L.residualModule D i
    letI := L.residualModule_tower D i
    letI := L.componentResidueRingAlgebra D m
    letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
    Over.mk (L.componentResidueProjection D m) ⟶
      Over.mk (L.residualReducedQuadraticProjection D i) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.residualModule D i
  letI := L.residualModule_tower D i
  letI := L.componentResidueRingAlgebra D m
  letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
  exact Over.homMk (L.residueReducedQuadraticSchemeMap D m hm i)
    (L.residueReducedQuadraticSchemeMap_structure D m hm i)

theorem residueReducedQuadraticMap_comp (i : ℕ) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI := L.residualModule D i
    letI := L.residualModule_tower D i
    letI := L.componentResidueRingAlgebra D m
    letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
    L.residueReducedQuadraticMap D m hm i ≫ L.residualReducedQuadraticInclusionOver D i =
      L.residueQuadraticMap D m hm i := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.residualModule D i
  letI := L.residualModule_tower D i
  letI := L.componentResidueRingAlgebra D m
  letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
  apply Over.OverMorphism.ext
  exact L.residueReducedQuadraticSchemeMap_comp D m hm i

variable {T : Type u} [CommRing T] [Algebra κ T]
  (f : letI := L.componentResidueRingAlgebra D m
    L.componentResidueRing D m →ₐ[κ] T)

/-- Every receiving test of the factor retains all full coordinates;
the receiving algebra need not be reduced, smooth or flat. -/
theorem residueReducedQuadraticCoordinates_test_comp (i : ℕ) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI := L.residualModule D i
    letI := L.residualModule_tower D i
    letI := L.componentResidueRingAlgebra D m
    letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
    (f.comp (L.residueReducedQuadraticCoordinates D m hm i)).comp
      (L.residualReducedQuadraticQuotient D i) =
        f.comp (L.residueQuadraticCoordinates D m hm i) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.residualModule D i
  letI := L.residualModule_tower D i
  letI := L.componentResidueRingAlgebra D m
  letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
  rw [AlgHom.comp_assoc, L.residueReducedQuadraticCoordinates_comp D m hm i]

/-- On reduced receiving tests the factor is the unique literal quotient lift. -/
theorem residueReducedQuadraticCoordinates_test_factor [IsReduced T] (i : ℕ) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI := L.residualModule D i
    letI := L.residualModule_tower D i
    letI := L.componentResidueRingAlgebra D m
    letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
    f.comp (L.residueReducedQuadraticCoordinates D m hm i) =
      ReducedCoordinates.factor (f.comp (L.residueQuadraticCoordinates D m hm i)) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.residualModule D i
  letI := L.residualModule_tower D i
  letI := L.componentResidueRingAlgebra D m
  letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
  exact ReducedCoordinates.factor_unique _ _
    (L.residueReducedQuadraticCoordinates_test_comp D m hm f i)

end LocalDensityMass.BasedLattice
