import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionDualProductFullPoint
import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionDualNormCoefficient
import LocalDensityMass.Foundations.OrthogonalGroups.UnitQuadraticSymmetryNaturality

/-! The left-centered dual reflection action for the residual product map. -/
noncomputable section
namespace LocalDensityMass.Quadratic
variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  (Q : QuadraticForm R V)

/-- Direct square-zero expansion of the author's left-centered reflection word.
The application supplies h2, he and the stored inverse expansion internally. -/
private theorem unitSymmetryLinear_leftCentered_squareZero
    (h2 : (2 : R) = 0) (e : R) (he : e * e = 0) (c : R) (v w z : V) :
    unitSymmetryLinear Q v c
      (unitSymmetryLinear Q (v + e • w)
        (c - e * (c*c*QuadraticMap.polar Q v w)) z) =
      z + e • (c • (QuadraticMap.polar Q z v • w + QuadraticMap.polar Q z w • v)) := by
  let a := QuadraticMap.polar Q z v
  let b := QuadraticMap.polar Q z w
  let d := QuadraticMap.polar Q v w
  let C := (c - e * (c*c*d)) * (a + e*b)
  have hvv : QuadraticMap.polar Q v v = 0 := by
    rw [QuadraticMap.polar_self, nsmul_eq_mul]
    change (2 : R) * Q v = 0
    rw [h2, zero_mul]
  have hwv : QuadraticMap.polar Q w v = d := QuadraticMap.polar_comm Q w v
  have hC : C*e = e*c*a := by
    dsimp [C]
    linear_combination (c*b - c*c*d*a - e*c*c*d*b)*he
  have hD : C + c*(a+(C*e)*d) = e*c*b := by
    rw [hC]
    dsimp [C]
    linear_combination (c*a)*h2 - (c*c*d*b)*he
  have hinner : unitSymmetryLinear Q (v+e • w) (c-e*(c*c*d)) z =
      z+C • v+(C*e) • w := by
    rw [unitSymmetryLinear_apply, QuadraticMap.polar_add_right,
      QuadraticMap.polar_smul_right, smul_eq_mul, smul_add, smul_smul]
    change z + (C • v + (C*e) • w) = z+C • v+(C*e) • w
    abel
  have hpolar : QuadraticMap.polar Q (z+C • v+(C*e) • w) v =
      a+(C*e)*d := by
    rw [QuadraticMap.polar_add_left, QuadraticMap.polar_add_left,
      QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_left, hvv, hwv]
    simp only [smul_eq_mul, mul_zero, add_zero, a]
  rw [hinner, unitSymmetryLinear_apply, hpolar]
  calc
    z+C • v+(C*e) • w+(c*(a+(C*e)*d)) • v =
        z+(C+c*(a+(C*e)*d)) • v+(C*e) • w := by
      simp only [add_smul]
      abel
    _ = z+(e*c*b) • v+(e*c*a) • w := by rw [hD,hC]
    _ = z+e • (c • (a • w+b • v)) := by
      simp only [smul_add,smul_smul,mul_assoc]
      abel

end LocalDensityMass.Quadratic

noncomputable section
open Module TrivSqZeroExt
open scoped TensorProduct
universe u
namespace LocalDensityMass.QuadraticOrthogonal
variable {k M K : Type u} [Field k] [CharP k 2] [AddCommGroup M]
  [Module k M] [Module.Free k M] {r : ℕ}
  (b : Basis (Fin r) k M) (Q : QuadraticForm k M)
  [CommRing K] [Algebra k K]

set_option maxRecDepth 2048 in
private theorem unitSymmetryPoint_leftCentered_linear
    (v : K ⊗[k] M) (c : K)
    (hc : c * ScalarExtension.quadratic (T := K) Q v = 1)
    (u : DualNumber K ⊗[k] M) (d : DualNumber K)
    (hd : d * ScalarExtension.quadratic (T := DualNumber K) Q u = 1)
    (z : DualNumber K ⊗[k] M) :
    NaiveOrthogonal.linearEquiv (0 : Matrix (Fin r) (Fin r) k) (b.baseChange (DualNumber K))
      (((pointMap b Q (inlAlgHom k K K) (unitSymmetryPoint b Q v c hc))⁻¹ *
        unitSymmetryPoint b Q u d hd).val) z =
      Quadratic.unitSymmetryLinear (ScalarExtension.quadratic (T := DualNumber K) Q)
        (ScalarExtension.map (inlAlgHom k K K) v) (inl c)
        (Quadratic.unitSymmetryLinear (ScalarExtension.quadratic (T := DualNumber K) Q)
          u d z) := by
  have hmap := unitSymmetryPoint_natural b Q (inlAlgHom k K K) v c hc
  rw [hmap]
  let vE := ScalarExtension.map (inlAlgHom k K K) v
  let cE : DualNumber K := inl c
  have hcE : cE * ScalarExtension.quadratic (T := DualNumber K) Q vE = 1 := by
    change (inlAlgHom k K K) c * ScalarExtension.quadratic (T := DualNumber K) Q
      (ScalarExtension.map (inlAlgHom k K K) v) = 1
    rw [ScalarExtension.quadratic_natural, ← map_mul, hc, map_one]
  let p0 := unitSymmetryPoint b Q vE cE hcE
  let p1 := unitSymmetryPoint b Q u d hd
  let Epoint := pointsOrthogonalEquiv b Q (DualNumber K)
  change ((Epoint (p0⁻¹ * p1)).val) z = _
  rw [map_mul, map_inv]
  change ((Epoint p0).val).symm ((Epoint p1).val z) = _
  let e0 := Quadratic.unitSymmetryIsometry
    (ScalarExtension.quadratic (T := DualNumber K) Q) vE cE
    (scalar_two_eq_zero (k := k)) hcE
  let e1 := Quadratic.unitSymmetryIsometry
    (ScalarExtension.quadratic (T := DualNumber K) Q) u d
    (scalar_two_eq_zero (k := k)) hd
  have h0 := isometryPoint_linear b Q e0
  have h1 := isometryPoint_linear b Q e1
  change (Epoint p0).val = e0.toLinearEquiv at h0
  change (Epoint p1).val = e1.toLinearEquiv at h1
  rw [h0, h1] <;> rfl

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

variable (hi : i ∈ L.residualIndices D)


include hi in
private theorem reflectionCoordinateDualInverse_firstOrder
    (hx : IsUnit (MvPolynomial.aeval x q)) :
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
  let c : K := ↑(hx.unit⁻¹)
  (↑((L.reflectionDualPolynomial_unit D i K x w hx).unit⁻¹) : DualNumber K) =
    inl c - inr (c^2 * QuadraticMap.polar
      (ScalarExtension.quadratic (T := K) (L.residualQuadratic D i)) vx vw) := by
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
  have hstored := L.reflectionDualTensorPoint_inverseNorm D i K x w hi hx
  have hexpansion := L.reflectionDualTensorPoint_inverseExpansion D i K x w hi hx
  exact hstored.symm.trans hexpansion


/-- The word acts by the square-zero polar operator. -/
private theorem reflectionCentered_firstOrder
    (hx : IsUnit (MvPolynomial.aeval x q)) :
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
  let basePoint := L.reflectionCoordinateUnitPoint D i hi K x hx
  let dualPoint := L.reflectionCoordinateUnitPoint D i hi (DualNumber K) xε
    (L.reflectionDualPolynomial_unit D i K x w hx)
  let centeredPoint := L.residualQuadraticScalarLeftCenteredPoint D i K (DualNumber K)
    (inlAlgHom κ K K) basePoint dualPoint
  let v₀ := ScalarExtension.map (inlAlgHom κ K K) vx
  let w₀ := ScalarExtension.map (inlAlgHom κ K K) vw
  let c₀ : DualNumber K := inl (↑(hx.unit⁻¹) : K)
  ∀ z : DualNumber K ⊗[κ] L.Residual D i,
  NaiveOrthogonal.linearEquiv 0 ((L.residualQuadraticBasis D i).baseChange (DualNumber K))
      centeredPoint.val z =
    z + ε • (c₀ • (QuadraticMap.polar
      (ScalarExtension.quadratic (T := DualNumber K) (L.residualQuadratic D i)) z v₀ • w₀ +
      QuadraticMap.polar
      (ScalarExtension.quadratic (T := DualNumber K) (L.residualQuadratic D i)) z w₀ • v₀)) := by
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
  dsimp only
  intro z
  let Q := L.residualQuadratic D i
  let bQ := L.residualQuadraticBasis D i
  let Qε := ScalarExtension.quadratic (T := DualNumber K) Q
  let v₀ := ScalarExtension.map (inlAlgHom κ K K) vx
  let w₀ := ScalarExtension.map (inlAlgHom κ K K) vw
  let u := L.residueTensorProjection D (T := DualNumber K) i
    (ScalarExtension.coordinateVector b xε)
  let c : K := ↑(hx.unit⁻¹)
  let c₀ : DualNumber K := inl c
  let hε := L.reflectionDualPolynomial_unit D i K x w hx
  let c₁ : DualNumber K := ↑(hε.unit⁻¹)
  let basePoint := L.reflectionCoordinateUnitPoint D i hi K x hx
  let dualPoint := L.reflectionCoordinateUnitPoint D i hi (DualNumber K) xε hε
  let centeredPoint := L.residualQuadraticScalarLeftCenteredPoint D i K (DualNumber K)
    (inlAlgHom κ K K) basePoint dualPoint
  have hc : c * ScalarExtension.quadratic (T := K) Q vx = 1 := by
    have h := L.reflectionResidualUnitInverse D (T := K) i
      (L.reflectionCoordinateTensorPoint D i hi K x hx)
    rw [L.reflectionCoordinateTensorPoint_vector D i hi K x hx,
      L.reflectionCoordinateTensorPoint_inverseNorm D i hi K x hx] at h
    exact h
  have hd : c₁ * Qε u = 1 := by
    have h := L.reflectionResidualUnitInverse D (T := DualNumber K) i
      (L.reflectionCoordinateTensorPoint D i hi (DualNumber K) xε hε)
    rw [L.reflectionCoordinateTensorPoint_vector D i hi (DualNumber K) xε hε,
      L.reflectionCoordinateTensorPoint_inverseNorm D i hi (DualNumber K) xε hε] at h
    exact h
  have hlinear := QuadraticOrthogonal.unitSymmetryPoint_leftCentered_linear bQ Q
    vx c hc u c₁ hd z
  change NaiveOrthogonal.linearEquiv 0 (bQ.baseChange (DualNumber K))
    centeredPoint.val z = _ at hlinear
  have hu := L.reflectionDualResidualVector_decomposition D i K x w
  change u = v₀ + ε • w₀ at hu
  have hci := L.reflectionCoordinateDualInverse_firstOrder D i K x w hi hx
  change c₁ = inl c - inr (c^2 * QuadraticMap.polar
    (ScalarExtension.quadratic (T := K) Q) vx vw) at hci
  have hscalar : (inl c : DualNumber K) - inr (c^2 * QuadraticMap.polar
      (ScalarExtension.quadratic (T := K) Q) vx vw) =
        c₀ - ε * (c₀*c₀*QuadraticMap.polar Qε v₀ w₀) := by
    have hp := QuadraticOrthogonal.scalar_polar_natural Q (inlAlgHom κ K K) vx vw
    change QuadraticMap.polar Qε v₀ w₀ = inl
      (QuadraticMap.polar (ScalarExtension.quadratic (T := K) Q) vx vw) at hp
    rw [hp]
    apply TrivSqZeroExt.ext <;> simp [c₀, pow_two, DualNumber.snd_mul] <;> ring
  have hformula : Quadratic.unitSymmetryLinear Qε v₀ c₀
      (Quadratic.unitSymmetryLinear Qε u c₁ z) =
        z + ε • (c₀ • (QuadraticMap.polar Qε z v₀ • w₀ +
          QuadraticMap.polar Qε z w₀ • v₀)) := by
    rw [hu, hci, hscalar]
    exact Quadratic.unitSymmetryLinear_leftCentered_squareZero Qε
      (QuadraticOrthogonal.scalar_two_eq_zero (k := κ)) ε DualNumber.eps_mul_eps c₀ v₀ w₀ z
  exact hlinear.trans hformula


variable [IsAdicComplete (maximalIdeal A) A]

/-- Phi, included in its full quadratic factor, has this
first-order action. Cotangent/Lie/span/Smooth-phi transfers are separate. -/
theorem reflectionDualLeftCenteredPoint_firstOrder_action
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
  let v₀ := ScalarExtension.map (inlAlgHom κ K K) vx
  let w₀ := ScalarExtension.map (inlAlgHom κ K K) vw
  let c₀ : DualNumber K := inl (↑(hx.unit⁻¹) : K)
  ∀ z : DualNumber K ⊗[κ] L.Residual D i,
  NaiveOrthogonal.linearEquiv 0 ((L.residualQuadraticBasis D i).baseChange (DualNumber K))
      actualPoint.val z =
    z + ε • (c₀ • (QuadraticMap.polar
      (ScalarExtension.quadratic (T := DualNumber K) (L.residualQuadratic D i)) z v₀ • w₀ +
      QuadraticMap.polar
      (ScalarExtension.quadratic (T := DualNumber K) (L.residualQuadratic D i)) z w₀ • v₀)) := by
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
  intro z
  let bQ := L.residualQuadraticBasis D i
  let actualPoint := L.residualReducedQuadraticFullPointHom D i (DualNumber K)
    ((L.reflectionDualLeftCenteredPoint D i hi K x w hx m ≫
      L.residualProductMap D m hm) ≫ L.residualProductProjection D i)
  let basePoint := L.reflectionCoordinateUnitPoint D i hi K x hx
  let dualPoint := L.reflectionCoordinateUnitPoint D i hi (DualNumber K) xε
    (L.reflectionDualPolynomial_unit D i K x w hx)
  let nativePoint := L.residualQuadraticScalarLeftCenteredPoint D i K (DualNumber K)
    (inlAlgHom κ K K) basePoint dualPoint
  have hpoint := L.reflectionDualLeftCenteredPoint_ownFull D i K x w hi hx m hm
  change actualPoint = nativePoint at hpoint
  have hdata : actualPoint.val = nativePoint.val := congrArg Subtype.val hpoint
  have haction := congrArg
    (fun p => NaiveOrthogonal.linearEquiv 0 (bQ.baseChange (DualNumber K)) p z) hdata
  exact haction.trans (L.reflectionCentered_firstOrder D i K x w hi hx z)

end LocalDensityMass.BasedLattice
