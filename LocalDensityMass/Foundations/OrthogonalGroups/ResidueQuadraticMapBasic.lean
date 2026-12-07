import LocalDensityMass.Foundations.OrthogonalGroups.ResidueQuadraticCoordinatesBasic
import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentResidueSchemeBasic

/-! The full quadratic source scheme map, with its scalar square. -/
noncomputable section
open TensorProduct IsLocalRing CategoryTheory AlgebraicGeometry
open scoped TensorProduct
universe u
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) (i : ℕ)
/-- The special-fibre morphism into the full quadratic target. -/
def residueQuadraticSchemeMap :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI := L.residualModule D i
    letI := L.residualModule_tower D i
    letI := L.componentResidueRingAlgebra D m
    letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
    L.componentResidueScheme D m ⟶ L.residualQuadraticScheme D i := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.residualModule D i
  letI := L.residualModule_tower D i
  letI := L.componentResidueRingAlgebra D m
  letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
  exact Spec.map (CommRingCat.ofHom (L.residueQuadraticCoordinates D m hm i).toRingHom)

/-- The κ scalar projection square, with the same residue map. -/
theorem residueQuadraticSchemeMap_structure :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI := L.residualModule D i
    letI := L.residualModule_tower D i
    letI := L.componentResidueRingAlgebra D m
    letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
    L.residueQuadraticSchemeMap D m hm i ≫ L.residualQuadraticProjection D i =
      L.componentResidueProjection D m := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.residualModule D i
  letI := L.residualModule_tower D i
  letI := L.componentResidueRingAlgebra D m
  letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  ext a
  exact (L.residueQuadraticCoordinates D m hm i).commutes a

/-- True morphism over Spec κ; no reduced-target or group-law certificate. -/
def residueQuadraticMap :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI := L.residualModule D i
    letI := L.residualModule_tower D i
    letI := L.componentResidueRingAlgebra D m
    letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
    Over.mk (L.componentResidueProjection D m) ⟶
      Over.mk (L.residualQuadraticProjection D i) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.residualModule D i
  letI := L.residualModule_tower D i
  letI := L.componentResidueRingAlgebra D m
  letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
  exact Over.homMk (L.residueQuadraticSchemeMap D m hm i)
    (L.residueQuadraticSchemeMap_structure D m hm i)


/-- The underlying morphism is the Spec map of the same whole coordinate hom. -/
theorem residueQuadraticMap_left :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI := L.residualModule D i
    letI := L.residualModule_tower D i
    letI := L.componentResidueRingAlgebra D m
    letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
    (L.residueQuadraticMap D m hm i).left =
      Spec.map (CommRingCat.ofHom (L.residueQuadraticCoordinates D m hm i).toRingHom) := by
  rfl

/-- Every scheme test retains the coordinate map under postcomposition. -/
theorem residueQuadraticMap_coordinates
    (X : Over (NaiveOrthogonal.Base (A := κ))) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI := L.residualModule D i
    letI := L.residualModule_tower D i
    letI := L.componentResidueRingAlgebra D m
    letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
    ∀ p : X ⟶ Over.mk (L.componentResidueProjection D m),
    NaiveOrthogonal.affineOverHomEquiv (L.residualQuadraticRing D i) X
      (p ≫ L.residueQuadraticMap D m hm i) =
      (NaiveOrthogonal.affineOverHomEquiv (L.componentResidueRing D m) X p).comp
        (L.residueQuadraticCoordinates D m hm i) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.residualModule D i
  letI := L.residualModule_tower D i
  letI := L.componentResidueRingAlgebra D m
  letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) := Algebra.TensorProduct.rightAlgebra
  intro p
  apply AlgHom.ext
  intro b
  exact congrArg (fun f : CommRingCat.of (L.residualQuadraticRing D i) ⟶
      NaiveOrthogonal.globalRing X => f b)
    (NaiveOrthogonal.globalHomEquiv_spec_comp X.left
      (CommRingCat.of (L.residualQuadraticRing D i))
      (CommRingCat.of (L.componentResidueRing D m)) p.left
      (CommRingCat.ofHom (L.residueQuadraticCoordinates D m hm i).toRingHom))

end LocalDensityMass.BasedLattice
