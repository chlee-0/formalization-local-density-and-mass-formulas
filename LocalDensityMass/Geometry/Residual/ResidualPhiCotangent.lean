import LocalDensityMass.Geometry.Residual.ResidualProduct
import LocalDensityMass.Foundations.CotangentTheory.AffineIdentityDifferential

/-! Component of phi, its identity counit and cotangent map. -/
noncomputable section
open CategoryTheory AlgebraicGeometry IsLocalRing
open scoped TensorProduct CategoryTheory.MonObj
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)
  [IsAdicComplete (maximalIdeal A) A]
  (m : ℕ) (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) (i : ℕ)

/-- The whole phi pullback preserves its identity counit. -/
theorem residueReducedQuadraticCoordinates_counit :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI := L.residualModule D i
    letI := L.residualModule_tower D i
    letI := L.componentResidueRingAlgebra D m
    letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) :=
      Algebra.TensorProduct.rightAlgebra
    letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) :=
      L.componentResidueGroupObject D m
    letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.residualReducedQuadraticRing D i)) :=
      L.residualReducedQuadraticGroup D i
    (AffineEtaleReduction.counit (A := κ) (L.componentResidueRing D m)).comp
      (L.residueReducedQuadraticCoordinates D m hm i) =
        AffineEtaleReduction.counit (A := κ) (L.residualReducedQuadraticRing D i) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.residualModule D i
  letI := L.residualModule_tower D i
  letI := L.componentResidueRingAlgebra D m
  letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) :=
    Algebra.TensorProduct.rightAlgebra
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) :=
    L.componentResidueGroupObject D m
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.residualReducedQuadraticRing D i)) :=
    L.residualReducedQuadraticGroup D i
  let f := L.residueReducedQuadraticCoordinates D m hm i
  letI : IsMonHom (AffineEtaleReduction.affineMap f) := by
    have hf : AffineEtaleReduction.affineMap f = L.residueReducedQuadraticMap D m hm i := by
      apply Over.OverMorphism.ext
      rfl
    rw [hf]
    exact L.residueReducedQuadraticMap_isMonHom D m hm i
  exact AffineEtaleReduction.counit_comp (L.residualReducedQuadraticRing D i) f

/-- The cotangent map of the same phi component, before any tangent-model identification. -/
def residualProductComponentCotangentMap :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI := L.residualModule D i
    letI := L.residualModule_tower D i
    letI := L.componentResidueRingAlgebra D m
    letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) :=
      Algebra.TensorProduct.rightAlgebra
    letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) :=
      L.componentResidueGroupObject D m
    letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.residualReducedQuadraticRing D i)) :=
      L.residualReducedQuadraticGroup D i
    AffineEtaleReduction.identityDifferential (A := κ) (L.residualReducedQuadraticRing D i) →ₗ[κ]
      AffineEtaleReduction.identityDifferential (A := κ) (L.componentResidueRing D m) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.residualModule D i
  letI := L.residualModule_tower D i
  letI := L.componentResidueRingAlgebra D m
  letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) :=
    Algebra.TensorProduct.rightAlgebra
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) :=
    L.componentResidueGroupObject D m
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.residualReducedQuadraticRing D i)) :=
    L.residualReducedQuadraticGroup D i
  let f := L.residueReducedQuadraticCoordinates D m hm i
  letI : IsMonHom (AffineEtaleReduction.affineMap f) := by
    have hf : AffineEtaleReduction.affineMap f = L.residueReducedQuadraticMap D m hm i := by
      apply Over.OverMorphism.ext
      rfl
    rw [hf]
    exact L.residueReducedQuadraticMap_isMonHom D m hm i
  exact AffineEtaleReduction.identityDifferentialMap (L.residualReducedQuadraticRing D i) f

/-- Every coordinate differential has its phi pullback image. -/
theorem residualProductComponentCotangentMap_d (r : L.residualReducedQuadraticRing D i) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI := L.residualModule D i
    letI := L.residualModule_tower D i
    letI := L.componentResidueRingAlgebra D m
    letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) :=
      Algebra.TensorProduct.rightAlgebra
    letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) :=
      L.componentResidueGroupObject D m
    letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.residualReducedQuadraticRing D i)) :=
      L.residualReducedQuadraticGroup D i
    L.residualProductComponentCotangentMap D m hm i
      (AffineEtaleReduction.IdentityDifferential.d (L.residualReducedQuadraticRing D i)
        (AffineEtaleReduction.counit (A := κ) (L.residualReducedQuadraticRing D i)) r) =
      AffineEtaleReduction.IdentityDifferential.d (L.componentResidueRing D m)
        (AffineEtaleReduction.counit (A := κ) (L.componentResidueRing D m))
          (L.residueReducedQuadraticCoordinates D m hm i r) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.residualModule D i
  letI := L.residualModule_tower D i
  letI := L.componentResidueRingAlgebra D m
  letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) :=
    Algebra.TensorProduct.rightAlgebra
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) :=
    L.componentResidueGroupObject D m
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.residualReducedQuadraticRing D i)) :=
    L.residualReducedQuadraticGroup D i
  let f := L.residueReducedQuadraticCoordinates D m hm i
  letI : IsMonHom (AffineEtaleReduction.affineMap f) := by
    have hf : AffineEtaleReduction.affineMap f = L.residueReducedQuadraticMap D m hm i := by
      apply Over.OverMorphism.ext
      rfl
    rw [hf]
    exact L.residueReducedQuadraticMap_isMonHom D m hm i
  exact AffineEtaleReduction.identityDifferentialMap_d (L.residualReducedQuadraticRing D i) f r

end LocalDensityMass.BasedLattice
