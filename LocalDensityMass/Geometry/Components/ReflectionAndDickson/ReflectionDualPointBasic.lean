import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionCoordinatePoint
import LocalDensityMass.Foundations.OrthogonalGroups.QuadraticOrthogonalPointTransport

/-! Dual vectors, whole unit arrays and the left-centered product. -/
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
  (K : Type u) [CommRing K] [Algebra κ K] (x w : Fin n → K)
local notation "R" => L.ReflectionOpenRing D.uniformizer i D.uniformizer_irreducible.ne_zero
local notation "B" => κ ⊗[A] R
local notation "Bred" => B ⧸ nilradical B
local notation "b" => L.reflectionBasis D.uniformizer i D.uniformizer_irreducible.ne_zero
local notation "q" => MvPolynomial.map D.reduction
  (L.reflectionPolynomial D.uniformizer i D.uniformizer_irreducible.ne_zero)
local notation "pUniversal" => L.reflectionUniversalPoint D.uniformizer i D.uniformizer_irreducible.ne_zero
local notation "xε" => fun j => (inl (x j) : DualNumber K) + inr (w j)
local notation "ε" => (inr (1 : K) : DualNumber K)
local notation "vx" => L.residueTensorProjection D (T := K) i (ScalarExtension.coordinateVector b x)
local notation "vw" => L.residueTensorProjection D (T := K) i (ScalarExtension.coordinateVector b w)

/-- The same full quotient projection sends dual coordinates to v+epsilon*w. -/
theorem reflectionDualResidualVector_decomposition :
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.residualModule D i
  letI : Algebra A K := ((algebraMap κ K).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : Algebra A (DualNumber K) := ((algebraMap κ (DualNumber K)).comp D.reduction).toAlgebra
  letI : SMul A (DualNumber K) := Algebra.toSMul
  letI : Module A (DualNumber K) := Algebra.toModule
  letI : SMul κ (DualNumber K) := Algebra.toSMul
  letI : Module κ (DualNumber K) := Algebra.toModule
  letI : IsScalarTower A κ (DualNumber K) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  L.residueTensorProjection D (T := DualNumber K) i (ScalarExtension.coordinateVector b xε) =
    ScalarExtension.map (inlAlgHom κ K K) vx +
      ε • ScalarExtension.map (inlAlgHom κ K K) vw := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.residualModule D i
  letI : Algebra A K := ((algebraMap κ K).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : Algebra A (DualNumber K) := ((algebraMap κ (DualNumber K)).comp D.reduction).toAlgebra
  letI : SMul A (DualNumber K) := Algebra.toSMul
  letI : Module A (DualNumber K) := Algebra.toModule
  letI : SMul κ (DualNumber K) := Algebra.toSMul
  letI : Module κ (DualNumber K) := Algebra.toModule
  letI : IsScalarTower A κ (DualNumber K) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rw [L.residueTensorProjection_receiving_natural,
    L.residueTensorProjection_receiving_natural,
    ScalarExtension.coordinateVector_natural, ScalarExtension.coordinateVector_natural]
  let P := L.residueTensorProjection D (T := DualNumber K) i
  change P (ScalarExtension.coordinateVector b xε) =
    P (ScalarExtension.coordinateVector b (fun j => (inl (x j) : DualNumber K))) +
      ε • P (ScalarExtension.coordinateVector b (fun j => (inl (w j) : DualNumber K)))
  rw [← P.map_smul, ← P.map_add]
  apply congrArg P
  let e := ((b).baseChange (DualNumber K)).equivFun.symm
  change e xε = e (fun j => (inl (x j) : DualNumber K)) +
    ε • e (fun j => (inl (w j) : DualNumber K))
  rw [← e.map_smul, ← e.map_add]
  apply congrArg e
  funext j
  change (inl (x j) : DualNumber K) + inr (w j) =
    inl (x j) + ε * inl (w j)
  rw [mul_comm, TrivSqZeroExt.inl_mul_inr]
  simp only [smul_eq_mul, mul_one]

variable (hi : i ∈ L.residualIndices D)

/-- The universal tensor point at the dual parameter has this full quotient vector. -/
theorem reflectionDualTensorPoint_residualVector (hx : IsUnit (MvPolynomial.aeval x q)) :
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.residualModule D i
  letI : Algebra A K := ((algebraMap κ K).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : Algebra A (DualNumber K) := ((algebraMap κ (DualNumber K)).comp D.reduction).toAlgebra
  letI : SMul A (DualNumber K) := Algebra.toSMul
  letI : Module A (DualNumber K) := Algebra.toModule
  letI : SMul κ (DualNumber K) := Algebra.toSMul
  letI : Module κ (DualNumber K) := Algebra.toModule
  letI : IsScalarTower A κ (DualNumber K) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let τ := L.reflectionUnitReceivingParameter D i
    (L.reflectionDualParameter D i hi K x w hx)
  L.residueTensorProjection D (T := DualNumber K) i ((pUniversal).map τ).vector =
    ScalarExtension.map (inlAlgHom κ K K) vx +
      ε • ScalarExtension.map (inlAlgHom κ K K) vw := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.residualModule D i
  letI : Algebra A K := ((algebraMap κ K).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : Algebra A (DualNumber K) := ((algebraMap κ (DualNumber K)).comp D.reduction).toAlgebra
  letI : SMul A (DualNumber K) := Algebra.toSMul
  letI : Module A (DualNumber K) := Algebra.toModule
  letI : SMul κ (DualNumber K) := Algebra.toSMul
  letI : Module κ (DualNumber K) := Algebra.toModule
  letI : IsScalarTower A κ (DualNumber K) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let hε := L.reflectionDualPolynomial_unit D i K x w hx
  change L.residueTensorProjection D (T := DualNumber K) i
    (L.reflectionCoordinateTensorPoint D i hi (DualNumber K) xε hε).vector = _
  rw [L.reflectionCoordinateTensorPoint_vector D i hi (DualNumber K) xε hε]
  exact L.reflectionDualResidualVector_decomposition D i K x w

/-- The same dual tensor point retains its internally derived inverse norm. -/
theorem reflectionDualTensorPoint_inverseNorm (hx : IsUnit (MvPolynomial.aeval x q)) :
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.residualModule D i
  letI : Algebra A K := ((algebraMap κ K).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : Algebra A (DualNumber K) := ((algebraMap κ (DualNumber K)).comp D.reduction).toAlgebra
  letI : SMul A (DualNumber K) := Algebra.toSMul
  letI : Module A (DualNumber K) := Algebra.toModule
  letI : SMul κ (DualNumber K) := Algebra.toSMul
  letI : Module κ (DualNumber K) := Algebra.toModule
  letI : IsScalarTower A κ (DualNumber K) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let τ := L.reflectionUnitReceivingParameter D i
    (L.reflectionDualParameter D i hi K x w hx)
  (↑(((pUniversal).map τ).normUnit⁻¹) : DualNumber K) =
    ↑((L.reflectionDualPolynomial_unit D i K x w hx).unit⁻¹) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.residualModule D i
  letI : Algebra A K := ((algebraMap κ K).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : Algebra A (DualNumber K) := ((algebraMap κ (DualNumber K)).comp D.reduction).toAlgebra
  letI : SMul A (DualNumber K) := Algebra.toSMul
  letI : Module A (DualNumber K) := Algebra.toModule
  letI : SMul κ (DualNumber K) := Algebra.toSMul
  letI : Module κ (DualNumber K) := Algebra.toModule
  letI : IsScalarTower A κ (DualNumber K) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact L.reflectionCoordinateTensorPoint_inverseNorm D i hi (DualNumber K) xε
    (L.reflectionDualPolynomial_unit D i K x w hx)

/-- The dual coordinates give both arrays of the independently written symmetry. -/
theorem reflectionDualUnitCoordinates (hx : IsUnit (MvPolynomial.aeval x q)) :
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.residualModule D i
  letI : Algebra A K := ((algebraMap κ K).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : Algebra A (DualNumber K) := ((algebraMap κ (DualNumber K)).comp D.reduction).toAlgebra
  letI : SMul A (DualNumber K) := Algebra.toSMul
  letI : Module A (DualNumber K) := Algebra.toModule
  letI : SMul κ (DualNumber K) := Algebra.toSMul
  letI : Module κ (DualNumber K) := Algebra.toModule
  letI : IsScalarTower A κ (DualNumber K) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  QuadraticOrthogonal.represented (T := DualNumber K) (L.residualQuadraticBasis D i)
    (L.residualQuadratic D i)
    ((L.reflectionDualParameter D i hi K x w hx).comp
      (L.reflectionUniversalUnitCoordinates D i)) =
    L.reflectionCoordinateUnitPoint D i hi (DualNumber K) xε
      (L.reflectionDualPolynomial_unit D i K x w hx) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.residualModule D i
  letI : Algebra A K := ((algebraMap κ K).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : Algebra A (DualNumber K) := ((algebraMap κ (DualNumber K)).comp D.reduction).toAlgebra
  letI : SMul A (DualNumber K) := Algebra.toSMul
  letI : Module A (DualNumber K) := Algebra.toModule
  letI : SMul κ (DualNumber K) := Algebra.toSMul
  letI : Module κ (DualNumber K) := Algebra.toModule
  letI : IsScalarTower A κ (DualNumber K) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact L.reflectionCoordinateUnitPoint_eq_represented D i hi (DualNumber K) xε
    (L.reflectionDualPolynomial_unit D i K x w hx)

/-- First specialization keeps the entire full coordinate map, not only its named entries. -/
theorem reflectionDualUnitCoordinates_specialization (hx : IsUnit (MvPolynomial.aeval x q)) :
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.residualModule D i
  letI : Algebra A K := ((algebraMap κ K).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : Algebra A (DualNumber K) := ((algebraMap κ (DualNumber K)).comp D.reduction).toAlgebra
  letI : SMul A (DualNumber K) := Algebra.toSMul
  letI : Module A (DualNumber K) := Algebra.toModule
  letI : SMul κ (DualNumber K) := Algebra.toSMul
  letI : Module κ (DualNumber K) := Algebra.toModule
  letI : IsScalarTower A κ (DualNumber K) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  (fstHom κ K K).comp
      ((L.reflectionDualParameter D i hi K x w hx).comp
        (L.reflectionUniversalUnitCoordinates D i)) =
    (L.reflectionCoordinateParameter D i hi K x hx).comp
      (L.reflectionUniversalUnitCoordinates D i) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.residualModule D i
  letI : Algebra A K := ((algebraMap κ K).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : Algebra A (DualNumber K) := ((algebraMap κ (DualNumber K)).comp D.reduction).toAlgebra
  letI : SMul A (DualNumber K) := Algebra.toSMul
  letI : Module A (DualNumber K) := Algebra.toModule
  letI : SMul κ (DualNumber K) := Algebra.toSMul
  letI : Module κ (DualNumber K) := Algebra.toModule
  letI : IsScalarTower A κ (DualNumber K) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rw [← AlgHom.comp_assoc, L.reflectionDualParameter_specialization D i hi K x w hx]

/-- Both dual arrays specialize to the base arrays. -/
theorem reflectionDualUnitPoint_specialization (hx : IsUnit (MvPolynomial.aeval x q)) :
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.residualModule D i
  letI : Algebra A K := ((algebraMap κ K).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : Algebra A (DualNumber K) := ((algebraMap κ (DualNumber K)).comp D.reduction).toAlgebra
  letI : SMul A (DualNumber K) := Algebra.toSMul
  letI : Module A (DualNumber K) := Algebra.toModule
  letI : SMul κ (DualNumber K) := Algebra.toSMul
  letI : Module κ (DualNumber K) := Algebra.toModule
  letI : IsScalarTower A κ (DualNumber K) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  QuadraticOrthogonal.pointMap (T := DualNumber K) (U := K)
      (L.residualQuadraticBasis D i) (L.residualQuadratic D i) (fstHom κ K K)
      (L.reflectionCoordinateUnitPoint D i hi (DualNumber K) xε
        (L.reflectionDualPolynomial_unit D i K x w hx)) =
    L.reflectionCoordinateUnitPoint D i hi K x hx := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.residualModule D i
  letI : Algebra A K := ((algebraMap κ K).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : Algebra A (DualNumber K) := ((algebraMap κ (DualNumber K)).comp D.reduction).toAlgebra
  letI : SMul A (DualNumber K) := Algebra.toSMul
  letI : Module A (DualNumber K) := Algebra.toModule
  letI : SMul κ (DualNumber K) := Algebra.toSMul
  letI : Module κ (DualNumber K) := Algebra.toModule
  letI : IsScalarTower A κ (DualNumber K) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact QuadraticOrthogonal.pointMap_eq_of_coordinate_eq
    (T := DualNumber K) (U := K) (L.residualQuadraticBasis D i) (L.residualQuadratic D i)
    (fstHom κ K K)
    ((L.reflectionDualParameter D i hi K x w hx).comp
      (L.reflectionUniversalUnitCoordinates D i))
    ((L.reflectionCoordinateParameter D i hi K x hx).comp
      (L.reflectionUniversalUnitCoordinates D i))
    (L.reflectionCoordinateUnitPoint D i hi (DualNumber K) xε
      (L.reflectionDualPolynomial_unit D i K x w hx))
    (L.reflectionCoordinateUnitPoint D i hi K x hx)
    (L.reflectionDualUnitCoordinates D i K x w hi hx)
    (L.reflectionCoordinateUnitPoint_eq_represented D i hi K x hx)
    (L.reflectionDualUnitCoordinates_specialization D i K x w hi hx)

variable [IsAdicComplete (maximalIdeal A) A]

/-- The same left-centered dual point keeps the entire phi/product triangle. -/
theorem reflectionDualLeftCenteredPoint_product (hx : IsUnit (MvPolynomial.aeval x q))
    (m : ℕ) (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m) :
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : CommRing Bred := inferInstance
  letI : Algebra κ Bred := inferInstance
  letI : IsScalarTower A κ Bred := inferInstance
  letI := L.componentResidueRingAlgebra D m
  letI : Algebra A (DualNumber K) := ((algebraMap κ (DualNumber K)).comp D.reduction).toAlgebra
  letI : SMul A (DualNumber K) := Algebra.toSMul
  letI : Module A (DualNumber K) := Algebra.toModule
  letI : SMul κ (DualNumber K) := Algebra.toSMul
  letI : Module κ (DualNumber K) := Algebra.toModule
  letI : IsScalarTower A κ (DualNumber K) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI := L.componentResidueGroupObject D m
  letI := L.residualProductGroup D
  letI := L.residualModule D i
  letI := L.residualModule_tower D i
  letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) :=
    Algebra.TensorProduct.rightAlgebra
  let η₀ := (inlAlgHom κ K K).comp (L.reflectionCoordinateParameter D i hi K x hx)
  let ηε := L.reflectionDualParameter D i hi K x w hx
  L.reflectionDualLeftCenteredPoint D i hi K x w hx m ≫
      L.residualProductMap D m hm =
    (AffineEtaleReduction.affineMap η₀ ≫ L.reflectionUniversalUnitMorphism D i ≫
      L.residualSupportedFactor D i)⁻¹ *
    (AffineEtaleReduction.affineMap ηε ≫ L.reflectionUniversalUnitMorphism D i ≫
      L.residualSupportedFactor D i) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : CommRing Bred := inferInstance
  letI : Algebra κ Bred := inferInstance
  letI : IsScalarTower A κ Bred := inferInstance
  letI := L.componentResidueRingAlgebra D m
  letI : Algebra A (DualNumber K) := ((algebraMap κ (DualNumber K)).comp D.reduction).toAlgebra
  letI : SMul A (DualNumber K) := Algebra.toSMul
  letI : Module A (DualNumber K) := Algebra.toModule
  letI : SMul κ (DualNumber K) := Algebra.toSMul
  letI : Module κ (DualNumber K) := Algebra.toModule
  letI : IsScalarTower A κ (DualNumber K) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI := L.componentResidueGroupObject D m
  letI := L.residualProductGroup D
  letI := L.residualModule D i
  letI := L.residualModule_tower D i
  letI : Algebra (L.geometricDilatationStage D m).carrier (L.componentResidueRing D m) :=
    Algebra.TensorProduct.rightAlgebra
  exact L.reflectionLeftCenteredPoint_product D i m (DualNumber K)
    ((inlAlgHom κ K K).comp (L.reflectionCoordinateParameter D i hi K x hx))
    (L.reflectionDualParameter D i hi K x w hx) hm

end LocalDensityMass.BasedLattice
