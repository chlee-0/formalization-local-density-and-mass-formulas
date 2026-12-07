import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionDualDomainTangent
import LocalDensityMass.Geometry.Residual.ResidualPhiDerivation

/-! The source direction and whole phi-coordinate epsilon laws. -/
noncomputable section
open IsLocalRing CategoryTheory AlgebraicGeometry TrivSqZeroExt
open scoped TensorProduct CategoryTheory.MonObj
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (i : ℕ)
  (hi : i ∈ L.residualIndices D) (K : Type u) [CommRing K] [Algebra κ K]
  (x w : Fin n → K)
local notation "q" => MvPolynomial.map D.reduction
  (L.reflectionPolynomial D.uniformizer i D.uniformizer_irreducible.ne_zero)
variable [IsAdicComplete (maximalIdeal A) A]

theorem reflectionDualSourceDerivation_phi_coordinate
    (hx : IsUnit (MvPolynomial.aeval x q)) (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
    (j : ℕ) (r : L.residualReducedQuadraticRing D j) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI := L.residualModule D j
    letI := L.residualModule_tower D j
    letI := L.componentResidueRingAlgebra D m
    letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) :=
      Algebra.TensorProduct.rightAlgebra
    letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) :=
      L.componentResidueGroupObject D m
    let e := (Algebra.ofId κ K).comp
      (AffineEtaleReduction.counit (A := κ) (L.componentResidueRing D m))
    letI : Algebra (L.componentResidueRing D m) K := e.toAlgebra
    L.reflectionDualSourceDerivation D i hi K x w hx m
      (L.residueReducedQuadraticCoordinates D m hm j r) =
        (AffineEtaleReduction.coordinates (L.residualReducedQuadraticRing D j)
          ((L.reflectionDualLeftCenteredPoint D i hi K x w hx m ≫
            L.residualProductMap D m hm) ≫ L.residualProductProjection D j) r).snd := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.residualModule D j
  letI := L.residualModule_tower D j
  letI := L.componentResidueRingAlgebra D m
  letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) :=
    Algebra.TensorProduct.rightAlgebra
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) :=
    L.componentResidueGroupObject D m
  let e := (Algebra.ofId κ K).comp
    (AffineEtaleReduction.counit (A := κ) (L.componentResidueRing D m))
  letI : Algebra (L.componentResidueRing D m) K := e.toAlgebra
  dsimp only
  let δ := L.reflectionDualLeftCenteredPoint D i hi K x w hx m
  let c := L.reflectionDualSourceCoordinates D i hi K x w hx m
  let f := L.residueReducedQuadraticCoordinates D m hm j
  have hf : AffineEtaleReduction.affineMap f = L.residueReducedQuadraticMap D m hm j := by
    apply Over.OverMorphism.ext
    rfl
  have hδ : AffineEtaleReduction.affineMap c = δ :=
    AffineEtaleReduction.affineMap_coordinates (L.componentResidueRing D m) δ
  have hp : (δ ≫ L.residualProductMap D m hm) ≫ L.residualProductProjection D j =
      δ ≫ AffineEtaleReduction.affineMap f :=
    (Category.assoc δ (L.residualProductMap D m hm) (L.residualProductProjection D j)).trans
      ((congrArg (fun g => δ ≫ g) (L.residualProductMap_projection D m hm j)).trans
        (congrArg (fun g => δ ≫ g) hf.symm))
  have hp' : (δ ≫ L.residualProductMap D m hm) ≫ L.residualProductProjection D j =
      AffineEtaleReduction.affineMap c ≫ AffineEtaleReduction.affineMap f :=
    hp.trans (congrArg (fun g => g ≫ AffineEtaleReduction.affineMap f) hδ.symm)
  have hc : AffineEtaleReduction.coordinates (L.residualReducedQuadraticRing D j)
      ((δ ≫ L.residualProductMap D m hm) ≫ L.residualProductProjection D j) = c.comp f :=
    (congrArg (fun p : AffineEtaleReduction.affine (A := κ) (DualNumber K) ⟶
        AffineEtaleReduction.affine (A := κ) (L.residualReducedQuadraticRing D j) =>
      AffineEtaleReduction.coordinates (L.residualReducedQuadraticRing D j) p) hp').trans
      ((AffineEtaleReduction.coordinates_comp (L.residualReducedQuadraticRing D j)
        c (AffineEtaleReduction.affineMap f)).trans
          (congrArg (fun t => c.comp t)
            (AffineEtaleReduction.coordinates_affineMap (L.residualReducedQuadraticRing D j) f)))
  rw [L.reflectionDualSourceDerivation_apply D i hi K x w hx m]
  exact (congrArg (fun h => (h r).snd) hc).symm

/-- The canonical component derivative sends the source direction
to the image-point epsilon coefficient on every whole reduced coordinate. -/
theorem reflectionDualComponentDerivation_phi_coordinate
    (hx : IsUnit (MvPolynomial.aeval x q)) (m : ℕ)
    (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
    (j : ℕ) (r : L.residualReducedQuadraticRing D j) :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI := L.residualModule D j
    letI := L.residualModule_tower D j
    letI := L.componentResidueRingAlgebra D m
    letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) :=
      Algebra.TensorProduct.rightAlgebra
    letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) :=
      L.componentResidueGroupObject D m
    let e := (Algebra.ofId κ K).comp
      (AffineEtaleReduction.counit (A := κ) (L.componentResidueRing D m))
    letI : Algebra (L.componentResidueRing D m) K := e.toAlgebra
    L.residualProductComponentDerivationMap D m hm j K
      (L.reflectionDualSourceDerivation D i hi K x w hx m) r =
        (AffineEtaleReduction.coordinates (L.residualReducedQuadraticRing D j)
          ((L.reflectionDualLeftCenteredPoint D i hi K x w hx m ≫
            L.residualProductMap D m hm) ≫ L.residualProductProjection D j) r).snd := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.residualModule D j
  letI := L.residualModule_tower D j
  letI := L.componentResidueRingAlgebra D m
  letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) :=
    Algebra.TensorProduct.rightAlgebra
  letI : GrpObj (AffineEtaleReduction.affine (A := κ) (L.componentResidueRing D m)) :=
    L.componentResidueGroupObject D m
  let e := (Algebra.ofId κ K).comp
    (AffineEtaleReduction.counit (A := κ) (L.componentResidueRing D m))
  letI : Algebra (L.componentResidueRing D m) K := e.toAlgebra
  dsimp only
  rw [L.residualProductComponentDerivationMap_apply D m hm j K r]
  exact L.reflectionDualSourceDerivation_phi_coordinate D i hi K x w hx m hm j r

end LocalDensityMass.BasedLattice
