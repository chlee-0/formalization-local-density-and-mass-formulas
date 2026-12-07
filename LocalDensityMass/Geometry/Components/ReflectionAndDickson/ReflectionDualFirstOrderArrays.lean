import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionDualFirstOrderAction

/-! Both first-order inverse-matrix arrays of the centered phi point. -/
noncomputable section
open Module TrivSqZeroExt
open scoped TensorProduct
universe u
namespace LocalDensityMass.Quadratic
variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

private def reflectionFirstOrderLinear (Q : QuadraticForm R V) (v w : V) (c : R) : V →ₗ[R] V :=
  c • ((Q.polarBilin.flip v).smulRight w + (Q.polarBilin.flip w).smulRight v)

private theorem reflectionFirstOrderLinear_apply (Q : QuadraticForm R V)
    (v w : V) (c : R) (z : V) :
    reflectionFirstOrderLinear Q v w c z =
      c • (QuadraticMap.polar Q z v • w + QuadraticMap.polar Q z w • v) := rfl
end LocalDensityMass.Quadratic

namespace LocalDensityMass.QuadraticOrthogonal
variable {k M T U : Type u} [Field k] [AddCommGroup M] [Module k M] [Module.Free k M]
  [CommRing T] [Algebra k T] [CommRing U] [Algebra k U]

private theorem reflectionFirstOrderLinear_natural (Q : QuadraticForm k M)
    (φ : T →ₐ[k] U) (v w z : T ⊗[k] M) (c : T) :
    ScalarExtension.map φ
      (Quadratic.reflectionFirstOrderLinear (ScalarExtension.quadratic (T := T) Q) v w c z) =
    Quadratic.reflectionFirstOrderLinear (ScalarExtension.quadratic (T := U) Q)
      (ScalarExtension.map φ v) (ScalarExtension.map φ w) (φ c) (ScalarExtension.map φ z) := by
  simp only [Quadratic.reflectionFirstOrderLinear_apply]
  rw [ScalarExtension.map_smul, map_add, ScalarExtension.map_smul,
    ScalarExtension.map_smul, ← scalar_polar_natural Q φ z v,
    ← scalar_polar_natural Q φ z w]
end LocalDensityMass.QuadraticOrthogonal

open IsLocalRing CategoryTheory AlgebraicGeometry TrivSqZeroExt
open scoped TensorProduct CategoryTheory.MonObj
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




/-- Matrix of the polar operator, with the stored inverse coefficient. -/
def reflectionFirstOrderMatrix
    (hx : IsUnit (MvPolynomial.aeval x q)) :
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.residualModule D i
  letI : Algebra A K := ((algebraMap κ K).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  Matrix (Fin (Module.finrank κ (L.Residual D i))) (Fin (Module.finrank κ (L.Residual D i))) K := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.residualModule D i
  letI : Algebra A K := ((algebraMap κ K).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact LinearMap.toMatrix ((L.residualQuadraticBasis D i).baseChange K)
    ((L.residualQuadraticBasis D i).baseChange K)
    (Quadratic.reflectionFirstOrderLinear
      (ScalarExtension.quadratic (T := K) (L.residualQuadratic D i)) vx vw (↑(hx.unit⁻¹)))

set_option maxRecDepth 2048 in
private theorem reflectionFirstOrderMatrix_pure_action
    (hx : IsUnit (MvPolynomial.aeval x q)) :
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
  let N := L.reflectionFirstOrderMatrix D i K x w hx
  let bE := (L.residualQuadraticBasis D i).baseChange (DualNumber K)
  let v₀ := ScalarExtension.map (inlAlgHom κ K K) vx
  let w₀ := ScalarExtension.map (inlAlgHom κ K K) vw
  let c₀ : DualNumber K := inl (↑(hx.unit⁻¹) : K)
  ∀ y : L.Residual D i,
    Matrix.toLin bE bE (N.map (inlAlgHom κ K K)) (1 ⊗ₜ[κ] y) =
      c₀ • (QuadraticMap.polar
        (ScalarExtension.quadratic (T := DualNumber K) (L.residualQuadratic D i))
          (1 ⊗ₜ[κ] y) v₀ • w₀ +
        QuadraticMap.polar
        (ScalarExtension.quadratic (T := DualNumber K) (L.residualQuadratic D i))
          (1 ⊗ₜ[κ] y) w₀ • v₀) := by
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
  dsimp only
  intro y
  let bQ := L.residualQuadraticBasis D i
  let Q := L.residualQuadratic D i
  let F₀ := Quadratic.reflectionFirstOrderLinear
    (ScalarExtension.quadratic (T := K) Q) vx vw (↑(hx.unit⁻¹) : K)
  have hnat := QuadraticOrthogonal.action_natural_tmul bQ (inlAlgHom κ K K)
    (LinearMap.toMatrix (bQ.baseChange K) (bQ.baseChange K) F₀) y
  rw [Matrix.toLin_toMatrix] at hnat
  have hlinear := QuadraticOrthogonal.reflectionFirstOrderLinear_natural Q
    (inlAlgHom κ K K) vx vw (1 ⊗ₜ[κ] y) (↑(hx.unit⁻¹) : K)
  have he := hnat.symm.trans hlinear
  simp only [Quadratic.reflectionFirstOrderLinear_apply,
    ScalarExtension.map_tmul, map_one] at he
  convert he using 1 <;> rfl

variable (hi : i ∈ L.residualIndices D) [IsAdicComplete (maximalIdeal A) A]

/-- The matrix array has the same first-order polar coefficient. -/
theorem reflectionDualLeftCenteredPoint_firstOrder_matrix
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
  let actualPoint := L.residualReducedQuadraticFullPointHom D i (DualNumber K)
    ((L.reflectionDualLeftCenteredPoint D i hi K x w hx m ≫
      L.residualProductMap D m hm) ≫ L.residualProductProjection D i)
  actualPoint.val.matrix = 1 + (L.reflectionFirstOrderMatrix D i K x w hx).map
    (fun t => (inr t : DualNumber K)) := by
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
  let actualPoint := L.residualReducedQuadraticFullPointHom D i (DualNumber K)
    ((L.reflectionDualLeftCenteredPoint D i hi K x w hx m ≫
      L.residualProductMap D m hm) ≫ L.residualProductProjection D i)
  let N := L.reflectionFirstOrderMatrix D i K x w hx
  let E := N.map (fun t => (inr t : DualNumber K))
  let bQ := L.residualQuadraticBasis D i
  let bE := bQ.baseChange (DualNumber K)
  let v₀ := ScalarExtension.map (inlAlgHom κ K K) vx
  let w₀ := ScalarExtension.map (inlAlgHom κ K K) vw
  let c₀ : DualNumber K := inl (↑(hx.unit⁻¹) : K)
  have hE : E = ε • (N.map (inlAlgHom κ K K)) := by
    apply Matrix.ext
    intro a j
    change (inr (N a j) : DualNumber K) = inr 1 * inl (N a j)
    apply TrivSqZeroExt.ext <;> simp [DualNumber.snd_mul]
  have ha := L.reflectionDualLeftCenteredPoint_firstOrder_action D i K x w hi hx m hm
  change ∀ z, NaiveOrthogonal.linearEquiv 0 bE actualPoint.val z =
    z + ε • (c₀ • (QuadraticMap.polar
      (ScalarExtension.quadratic (T := DualNumber K) (L.residualQuadratic D i)) z v₀ • w₀ +
      QuadraticMap.polar
      (ScalarExtension.quadratic (T := DualNumber K) (L.residualQuadratic D i)) z w₀ • v₀)) at ha
  apply (Matrix.toLin bE bE).injective
  apply bE.ext
  intro j
  change NaiveOrthogonal.linearEquiv 0 bE actualPoint.val (bE j) =
    Matrix.toLin bE bE (1 + E) (bE j)
  rw [ha]
  rw [map_add, LinearMap.add_apply, Matrix.toLin_one, LinearMap.id_apply,
    hE, map_smul, LinearMap.smul_apply]
  have hp := L.reflectionFirstOrderMatrix_pure_action D i K x w hx (bQ j)
  have hvec := congrArg (fun z => bE j + ε • z) hp.symm
  dsimp only [bE] at hvec ⊢
  simp only [Basis.baseChange_apply] at hvec ⊢
  convert hvec using 1 <;> rfl

/-- The inverse array has the same first-order polar coefficient. -/
theorem reflectionDualLeftCenteredPoint_firstOrder_inverse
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
  let actualPoint := L.residualReducedQuadraticFullPointHom D i (DualNumber K)
    ((L.reflectionDualLeftCenteredPoint D i hi K x w hx m ≫
      L.residualProductMap D m hm) ≫ L.residualProductProjection D i)
  actualPoint.val.inverse = 1 + (L.reflectionFirstOrderMatrix D i K x w hx).map
    (fun t => (inr t : DualNumber K)) := by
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
  let actualPoint := L.residualReducedQuadraticFullPointHom D i (DualNumber K)
    ((L.reflectionDualLeftCenteredPoint D i hi K x w hx m ≫
      L.residualProductMap D m hm) ≫ L.residualProductProjection D i)
  let N := L.reflectionFirstOrderMatrix D i K x w hx
  let E := N.map (fun t => (inr t : DualNumber K))
  have hm := L.reflectionDualLeftCenteredPoint_firstOrder_matrix D i K x w hi hx m hm
  change actualPoint.val.matrix = 1 + E at hm
  have hzero : E * E = 0 := by
    apply Matrix.ext
    intro a j
    change ∑ t, E a t * E t j = 0
    apply Finset.sum_eq_zero
    intro t _
    change (inr (N a t) : DualNumber K) * inr (N t j) = 0
    apply TrivSqZeroExt.ext <;> simp [DualNumber.snd_mul]
  have htwice : E + E = 0 := by
    apply Matrix.ext
    intro a j
    change E a j + E a j = 0
    rw [← two_mul, QuadraticOrthogonal.scalar_two_eq_zero (k := κ), zero_mul]
  have hself : (1 + E) * (1 + E) = 1 := by
    calc
      (1 + E) * (1 + E) = 1 + (E + E) + E * E := by noncomm_ring
      _ = 1 := by rw [htwice, hzero, add_zero, add_zero]
  have hmatrix : actualPoint.val.matrix * actualPoint.val.matrix = 1 := by
    calc
      actualPoint.val.matrix * actualPoint.val.matrix = (1 + E) * (1 + E) :=
        congrArg₂ (fun g₀ g₁ => g₀ * g₁) hm hm
      _ = 1 := hself
  calc
    actualPoint.val.inverse = actualPoint.val.inverse * (actualPoint.val.matrix * actualPoint.val.matrix) := by
      rw [hmatrix, Matrix.mul_one]
    _ = actualPoint.val.matrix := by rw [← Matrix.mul_assoc, actualPoint.val.inverse_mul, Matrix.one_mul]
    _ = 1 + E := hm

end LocalDensityMass.BasedLattice
