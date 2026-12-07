import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionDualFirstOrderArrays
import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionResidualCoordinateLifts

/-! Per-pair dual-source realization. No natural/global section is selected. -/
noncomputable section
open Module
universe u
open IsLocalRing CategoryTheory AlgebraicGeometry TrivSqZeroExt
open scoped TensorProduct CategoryTheory.MonObj
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (i : ℕ)
  (K : Type u) [CommRing K] [Algebra κ K]
local notation "R" => L.ReflectionOpenRing D.uniformizer i D.uniformizer_irreducible.ne_zero
local notation "B" => κ ⊗[A] R
local notation "Bred" => B ⧸ nilradical B
local notation "b" => L.reflectionBasis D.uniformizer i D.uniformizer_irreducible.ne_zero
local notation "q" => MvPolynomial.map D.reduction
  (L.reflectionPolynomial D.uniformizer i D.uniformizer_irreducible.ne_zero)
local notation "pUniversal" => L.reflectionUniversalPoint D.uniformizer i D.uniformizer_irreducible.ne_zero
local notation "ε" => (inr (1 : K) : DualNumber K)




variable (hi : i ∈ L.residualIndices D) [IsAdicComplete (maximalIdeal A) A]

/-- Arbitrary residual v/w realize the specified polar matrix through an
dual point, retaining its entire specialization and both arrays. -/
theorem reflectionResidualPair_firstOrder_realization
    (v w : letI := L.residualModule D i; K ⊗[κ] L.Residual D i)
    (hv : letI := L.residualModule D i
      IsUnit (ScalarExtension.quadratic (T := K) (L.residualQuadratic D i) v))
    (m : ℕ) (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) :
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : CommRing Bred := inferInstance
  letI : Algebra κ Bred := inferInstance
  letI : IsScalarTower A κ Bred := inferInstance
  letI := L.residualModule D i
  letI := L.residualModule_tower D i
  letI := L.componentResidueRingAlgebra D m
  letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) :=
    Algebra.TensorProduct.rightAlgebra
  letI : Algebra A K := ((algebraMap κ K).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : Algebra A (DualNumber K) := ((algebraMap κ (DualNumber K)).comp D.reduction).toAlgebra
  letI : SMul A (DualNumber K) := Algebra.toSMul
  letI : Module A (DualNumber K) := Algebra.toModule
  letI : SMul κ (DualNumber K) := Algebra.toSMul
  letI : Module κ (DualNumber K) := Algebra.toModule
  letI : IsScalarTower A κ (DualNumber K) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI := L.componentResidueGroupObject D m
  letI := L.residualProductGroup D
  letI := L.residualReducedQuadraticGroup D i
  let N := LinearMap.toMatrix ((L.residualQuadraticBasis D i).baseChange K)
    ((L.residualQuadraticBasis D i).baseChange K)
    ((↑(hv.unit⁻¹) : K) •
      (((ScalarExtension.quadratic (T := K) (L.residualQuadratic D i)).polarBilin.flip v).smulRight w +
       ((ScalarExtension.quadratic (T := K) (L.residualQuadratic D i)).polarBilin.flip w).smulRight v))
  ∃ (x y : Fin n → K) (hx : IsUnit (MvPolynomial.aeval x q)),
    L.residueTensorProjection D (T := K) i (ScalarExtension.coordinateVector b x) = v ∧
    L.residueTensorProjection D (T := K) i (ScalarExtension.coordinateVector b y) = w ∧
    (AffineEtaleReduction.affineMap (fstHom κ K K) ≫
      L.reflectionDualLeftCenteredPoint D i hi K x y hx m = 1) ∧
    (L.residualReducedQuadraticFullPointHom D i (DualNumber K)
      ((L.reflectionDualLeftCenteredPoint D i hi K x y hx m ≫
        L.residualProductMap D m hm) ≫ L.residualProductProjection D i)).val.matrix = 1 + N.map (fun t => (inr t : DualNumber K)) ∧
    (L.residualReducedQuadraticFullPointHom D i (DualNumber K)
      ((L.reflectionDualLeftCenteredPoint D i hi K x y hx m ≫
        L.residualProductMap D m hm) ≫ L.residualProductProjection D i)).val.inverse = 1 + N.map (fun t => (inr t : DualNumber K)) ∧
    ∀ j : ℕ, i ≠ j →
      letI := L.residualReducedQuadraticGroup D j
      ((L.reflectionDualLeftCenteredPoint D i hi K x y hx m ≫
        L.residualProductMap D m hm) ≫ L.residualProductProjection D j) = 1 := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : CommRing Bred := inferInstance
  letI : Algebra κ Bred := inferInstance
  letI : IsScalarTower A κ Bred := inferInstance
  letI := L.residualModule D i
  letI := L.residualModule_tower D i
  letI := L.componentResidueRingAlgebra D m
  letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) :=
    Algebra.TensorProduct.rightAlgebra
  letI : Algebra A K := ((algebraMap κ K).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : Algebra A (DualNumber K) := ((algebraMap κ (DualNumber K)).comp D.reduction).toAlgebra
  letI : SMul A (DualNumber K) := Algebra.toSMul
  letI : Module A (DualNumber K) := Algebra.toModule
  letI : SMul κ (DualNumber K) := Algebra.toSMul
  letI : Module κ (DualNumber K) := Algebra.toModule
  letI : IsScalarTower A κ (DualNumber K) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI := L.componentResidueGroupObject D m
  letI := L.residualProductGroup D
  letI := L.residualReducedQuadraticGroup D i
  dsimp only
  let N := LinearMap.toMatrix ((L.residualQuadraticBasis D i).baseChange K)
    ((L.residualQuadraticBasis D i).baseChange K)
    ((↑(hv.unit⁻¹) : K) •
      (((ScalarExtension.quadratic (T := K) (L.residualQuadratic D i)).polarBilin.flip v).smulRight w +
       ((ScalarExtension.quadratic (T := K) (L.residualQuadratic D i)).polarBilin.flip w).smulRight v))
  obtain ⟨x,y,hxv,hyw,hx⟩ := L.reflectionResidualCoordinatePair_exists D i K v w hv
  have hc : (↑(hx.unit⁻¹) : K) * (ScalarExtension.quadratic (T := K) (L.residualQuadratic D i)) v = 1 := by
    have h := L.reflectionResidualUnitInverse D (T := K) i
      (L.reflectionCoordinateTensorPoint D i hi K x hx)
    rw [L.reflectionCoordinateTensorPoint_vector D i hi K x hx,
      L.reflectionCoordinateTensorPoint_inverseNorm D i hi K x hx,
      hxv] at h
    exact h
  have hunit : (↑hv.unit : K) * (↑(hx.unit⁻¹) : K) = 1 := by
    rw [IsUnit.unit_spec]
    exact (mul_comm _ _).trans hc
  have hcinv : (↑(hx.unit⁻¹) : K) = (↑(hv.unit⁻¹) : K) :=
    (Units.inv_eq_of_mul_eq_one_right hunit).symm
  have hcoeff : L.reflectionFirstOrderMatrix D i K x y hx = N := by
    change LinearMap.toMatrix ((L.residualQuadraticBasis D i).baseChange K)
      ((L.residualQuadraticBasis D i).baseChange K)
      ((↑(hx.unit⁻¹) : K) •
        (((ScalarExtension.quadratic (T := K) (L.residualQuadratic D i)).polarBilin.flip
          (L.residueTensorProjection D (T := K) i (ScalarExtension.coordinateVector b x))).smulRight
          (L.residueTensorProjection D (T := K) i (ScalarExtension.coordinateVector b y)) +
         ((ScalarExtension.quadratic (T := K) (L.residualQuadratic D i)).polarBilin.flip
          (L.residueTensorProjection D (T := K) i (ScalarExtension.coordinateVector b y))).smulRight
          (L.residueTensorProjection D (T := K) i (ScalarExtension.coordinateVector b x)))) = N
    rw [hxv, hyw, hcinv]
  refine ⟨x,y,hx,hxv,hyw,?_,?_,?_,?_⟩
  · exact L.reflectionDualLeftCenteredPoint_identity D i hi K x y hx m
  · simpa only [hcoeff] using
      (L.reflectionDualLeftCenteredPoint_firstOrder_matrix D i K x y hi hx m hm)
  · simpa only [hcoeff] using
      (L.reflectionDualLeftCenteredPoint_firstOrder_inverse D i K x y hi hx m hm)
  · intro j hij
    letI := L.residualReducedQuadraticGroup D j
    exact L.reflectionDualLeftCenteredPoint_other D i K x y hi hx m hm j hij

end LocalDensityMass.BasedLattice
