import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionProductFullPoint
import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionDualPointBasic
import LocalDensityMass.Geometry.Residual.ResidualQuadraticPointTransport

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

/-- Both inverse-matrix arrays of the exact represented reflection word. -/
private def reflectionDualRepresentedWordData
    (η₀ η₁ : L.residualQuadraticRing D i →ₐ[κ] DualNumber K) :
    NaiveOrthogonal.Point
      (0 : Matrix (Fin (L.residualDimension D i)) (Fin (L.residualDimension D i)) κ)
      (DualNumber K) :=
  letI := L.residualModule D i;
  ((QuadraticOrthogonal.represented (T := DualNumber K) (L.residualQuadraticBasis D i)
    (L.residualQuadratic D i) η₀)⁻¹ *
  QuadraticOrthogonal.represented (T := DualNumber K) (L.residualQuadraticBasis D i)
    (L.residualQuadratic D i) η₁).val

/-- The exact reduced reflection word is compared before the terminal
source-group and stage instances enter the context. -/
private theorem reflectionDualReducedFullPoint_leftCentered
    (hi : i ∈ L.residualIndices D) (hx : IsUnit (MvPolynomial.aeval x q)) :
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : CommRing Bred := inferInstance
  letI : Algebra κ Bred := inferInstance
  letI : IsScalarTower A κ Bred := inferInstance
  letI := L.residualModule D i
  letI := L.residualModule_tower D i
  letI : Algebra A K := ((algebraMap κ K).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : Algebra A (DualNumber K) := ((algebraMap κ (DualNumber K)).comp D.reduction).toAlgebra
  letI : SMul A (DualNumber K) := Algebra.toSMul
  letI : Module A (DualNumber K) := Algebra.toModule
  letI : SMul κ (DualNumber K) := Algebra.toSMul
  letI : Module κ (DualNumber K) := Algebra.toModule
  letI : IsScalarTower A κ (DualNumber K) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI := L.residualReducedQuadraticGroup D i
  let baseParameter := L.reflectionCoordinateParameter D i hi K x hx
  let liftedParameter := (inlAlgHom κ K K).comp baseParameter
  let liftedCoordinates := liftedParameter.comp (L.reflectionUniversalUnitCoordinates D i)
  let dualParameter := L.reflectionDualParameter D i hi K x w hx
  let dualCoordinates := dualParameter.comp (L.reflectionUniversalUnitCoordinates D i)
  let basePoint := L.reflectionCoordinateUnitPoint D i hi K x hx
  let dualPoint := L.reflectionCoordinateUnitPoint D i hi (DualNumber K) xε
    (L.reflectionDualPolynomial_unit D i K x w hx)
  let centeredPoint := L.residualQuadraticScalarLeftCenteredPoint D i K (DualNumber K)
    (inlAlgHom κ K K) basePoint dualPoint
  L.reflectionDualRepresentedWordData D i K liftedCoordinates dualCoordinates = centeredPoint.val := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : CommRing Bred := inferInstance
  letI : Algebra κ Bred := inferInstance
  letI : IsScalarTower A κ Bred := inferInstance
  letI := L.residualModule D i
  letI := L.residualModule_tower D i
  letI : Algebra A K := ((algebraMap κ K).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : Algebra A (DualNumber K) := ((algebraMap κ (DualNumber K)).comp D.reduction).toAlgebra
  letI : SMul A (DualNumber K) := Algebra.toSMul
  letI : Module A (DualNumber K) := Algebra.toModule
  letI : SMul κ (DualNumber K) := Algebra.toSMul
  letI : Module κ (DualNumber K) := Algebra.toModule
  letI : IsScalarTower A κ (DualNumber K) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI := L.residualQuadraticGroup D i
  letI := L.residualReducedQuadraticGroup D i
  let baseParameter := L.reflectionCoordinateParameter D i hi K x hx
  let baseCoordinates := baseParameter.comp (L.reflectionUniversalUnitCoordinates D i)
  let liftedParameter := (inlAlgHom κ K K).comp baseParameter
  let liftedCoordinates := liftedParameter.comp (L.reflectionUniversalUnitCoordinates D i)
  let dualParameter := L.reflectionDualParameter D i hi K x w hx
  let dualCoordinates := dualParameter.comp (L.reflectionUniversalUnitCoordinates D i)
  let basePoint := L.reflectionCoordinateUnitPoint D i hi K x hx
  let dualPoint := L.reflectionCoordinateUnitPoint D i hi (DualNumber K) xε
    (L.reflectionDualPolynomial_unit D i K x w hx)
  let liftPoint := QuadraticOrthogonal.pointMap (T := K) (U := DualNumber K)
    (L.residualQuadraticBasis D i) (L.residualQuadratic D i) (inlAlgHom κ K K)
  have hbase0 := L.reflectionCoordinateUnitPoint_eq_represented D i hi K x hx
  change QuadraticOrthogonal.represented (T := K) (L.residualQuadraticBasis D i)
    (L.residualQuadratic D i) baseCoordinates = basePoint at hbase0
  have hbase1 := congrArg (fun p => liftPoint p) hbase0
  have hnat := QuadraticOrthogonal.represented_natural
    (T := K) (U := DualNumber K) (L.residualQuadraticBasis D i) (L.residualQuadratic D i)
    (inlAlgHom κ K K) baseCoordinates
  change QuadraticOrthogonal.represented (T := DualNumber K) (L.residualQuadraticBasis D i)
    (L.residualQuadratic D i) ((inlAlgHom κ K K).comp baseCoordinates) =
      liftPoint (QuadraticOrthogonal.represented (T := K) (L.residualQuadraticBasis D i)
        (L.residualQuadratic D i) baseCoordinates) at hnat
  have hbase := hnat.trans hbase1
  have hdual := L.reflectionDualUnitCoordinates D i K x w hi hx
  let representedLift := QuadraticOrthogonal.represented (T := DualNumber K)
    (L.residualQuadraticBasis D i) (L.residualQuadratic D i) liftedCoordinates
  let representedDual := QuadraticOrthogonal.represented (T := DualNumber K)
    (L.residualQuadraticBasis D i) (L.residualQuadratic D i) dualCoordinates
  change representedLift = liftPoint basePoint at hbase
  change representedDual = dualPoint at hdual
  have hbaseData := congrArg Subtype.val hbase
  have hdualData : representedDual.val = dualPoint.val := by
    rw [hdual]
  have hword := congrArg₂ (fun g₀ g₁ => g₀⁻¹ * g₁) hbaseData hdualData
  set_option maxRecDepth 2048 in
    convert hword using 1 <;> rfl


variable [IsAdicComplete (maximalIdeal A) A] (hi : i ∈ L.residualIndices D)

/-- Phi at the dual point has the full reflection word in its factor. -/
theorem reflectionDualLeftCenteredPoint_ownFull
    (hx : IsUnit (MvPolynomial.aeval x q))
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
  let basePoint := L.reflectionCoordinateUnitPoint D i hi K x hx
  let dualPoint := L.reflectionCoordinateUnitPoint D i hi (DualNumber K) xε
    (L.reflectionDualPolynomial_unit D i K x w hx)
  let centeredPoint := L.residualQuadraticScalarLeftCenteredPoint D i K (DualNumber K)
    (inlAlgHom κ K K) basePoint dualPoint
  L.residualReducedQuadraticFullPointHom D i (DualNumber K)
      ((L.reflectionDualLeftCenteredPoint D i hi K x w hx m ≫
        L.residualProductMap D m hm) ≫ L.residualProductProjection D i) = centeredPoint := by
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
  let baseParameter := L.reflectionCoordinateParameter D i hi K x hx
  let liftedParameter := (inlAlgHom κ K K).comp baseParameter
  let dualParameter := L.reflectionDualParameter D i hi K x w hx
  have hsource := L.reflectionLeftCenteredPoint_ownFull D i (DualNumber K)
    liftedParameter dualParameter m hm
  have hsourceData := congrArg Subtype.val hsource
  apply Subtype.ext
  exact hsourceData.trans
    (L.reflectionDualReducedFullPoint_leftCentered D i K x w hi hx)

/-- Every other factor of the dual point is identity. -/
theorem reflectionDualLeftCenteredPoint_other
    (hx : IsUnit (MvPolynomial.aeval x q))
    (m : ℕ) (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
    (j : ℕ) (hij : i ≠ j) :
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
  letI := L.residualReducedQuadraticGroup D j
  (L.reflectionDualLeftCenteredPoint D i hi K x w hx m ≫
    L.residualProductMap D m hm) ≫ L.residualProductProjection D j = 1 := by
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
  letI := L.residualReducedQuadraticGroup D j
  exact L.reflectionLeftCenteredPoint_other D i (DualNumber K)
    ((inlAlgHom κ K K).comp (L.reflectionCoordinateParameter D i hi K x hx))
    (L.reflectionDualParameter D i hi K x w hx) m hm j hij

end LocalDensityMass.BasedLattice
