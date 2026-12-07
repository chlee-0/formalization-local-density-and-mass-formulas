import LocalDensityMass.Geometry.Residual.ResidualPhiCotangent

/-! Component derivation map. -/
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


variable (K : Type u) [CommRing K] [Algebra κ K]

/-- Precomposition with the same whole phi pullback, at the identity actions. -/
def residualProductComponentDerivationMap :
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
    let eG := (Algebra.ofId κ K).comp
      (AffineEtaleReduction.counit (A := κ) (L.componentResidueRing D m))
    let eH := (Algebra.ofId κ K).comp
      (AffineEtaleReduction.counit (A := κ) (L.residualReducedQuadraticRing D i))
    letI : Algebra (L.componentResidueRing D m) K := eG.toAlgebra
    letI : Algebra (L.residualReducedQuadraticRing D i) K := eH.toAlgebra
    Derivation κ (L.componentResidueRing D m) K →ₗ[K]
      Derivation κ (L.residualReducedQuadraticRing D i) K := by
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
  let eG := (Algebra.ofId κ K).comp
    (AffineEtaleReduction.counit (A := κ) (L.componentResidueRing D m))
  let eH := (Algebra.ofId κ K).comp
    (AffineEtaleReduction.counit (A := κ) (L.residualReducedQuadraticRing D i))
  letI : Algebra (L.componentResidueRing D m) K := eG.toAlgebra
  letI : Algebra (L.residualReducedQuadraticRing D i) K := eH.toAlgebra
  let f := L.residueReducedQuadraticCoordinates D m hm i
  letI : Algebra (L.residualReducedQuadraticRing D i) (L.componentResidueRing D m) := f.toAlgebra
  letI : SMul (L.residualReducedQuadraticRing D i) (L.componentResidueRing D m) := Algebra.toSMul
  letI : Module (L.residualReducedQuadraticRing D i) (L.componentResidueRing D m) := Algebra.toModule
  letI : IsScalarTower κ (L.residualReducedQuadraticRing D i) (L.componentResidueRing D m) :=
    IsScalarTower.of_algebraMap_eq (fun a => (f.commutes a).symm)
  letI : IsScalarTower κ (L.componentResidueRing D m) K :=
    IsScalarTower.of_algebraMap_eq (fun a => (eG.commutes a).symm)
  letI : IsScalarTower κ (L.residualReducedQuadraticRing D i) K :=
    IsScalarTower.of_algebraMap_eq (fun a => (eH.commutes a).symm)
  have he : eG.comp f = eH := by
    apply AlgHom.ext
    intro r
    exact congrArg (algebraMap κ K) (AlgHom.congr_fun
      (L.residueReducedQuadraticCoordinates_counit D m hm i) r)
  letI : IsScalarTower (L.residualReducedQuadraticRing D i) (L.componentResidueRing D m) K :=
    IsScalarTower.of_algebraMap_eq (fun r => (AlgHom.congr_fun he r).symm)
  refine
    { toFun := fun d => d.compAlgebraMap (L.residualReducedQuadraticRing D i)
      map_add' := ?_
      map_smul' := ?_ }
  · intro d e
    apply Derivation.ext
    intro r
    rfl
  · intro c d
    apply Derivation.ext
    intro r
    rfl

/-- The component derivative evaluates every coordinate by its whole pullback. -/
theorem residualProductComponentDerivationMap_apply (r : L.residualReducedQuadraticRing D i) :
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
    let eG := (Algebra.ofId κ K).comp
      (AffineEtaleReduction.counit (A := κ) (L.componentResidueRing D m))
    let eH := (Algebra.ofId κ K).comp
      (AffineEtaleReduction.counit (A := κ) (L.residualReducedQuadraticRing D i))
    letI : Algebra (L.componentResidueRing D m) K := eG.toAlgebra
    letI : Algebra (L.residualReducedQuadraticRing D i) K := eH.toAlgebra
    ∀ d : Derivation κ (L.componentResidueRing D m) K,
      L.residualProductComponentDerivationMap D m hm i K d r =
        d (L.residueReducedQuadraticCoordinates D m hm i r) := by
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
  let eG := (Algebra.ofId κ K).comp
    (AffineEtaleReduction.counit (A := κ) (L.componentResidueRing D m))
  let eH := (Algebra.ofId κ K).comp
    (AffineEtaleReduction.counit (A := κ) (L.residualReducedQuadraticRing D i))
  letI : Algebra (L.componentResidueRing D m) K := eG.toAlgebra
  letI : Algebra (L.residualReducedQuadraticRing D i) K := eH.toAlgebra
  dsimp only
  intro d
  rfl

end LocalDensityMass.BasedLattice
