import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionDualPointBasic

/-! Whole norm and stored inverse of the same dual tensor reflection point. -/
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

variable (hi : i ∈ L.residualIndices D)

/-- The same dual tensor point has the whole first-order residual norm. -/
theorem reflectionDualTensorPoint_normExpansion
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
  let τ := L.reflectionUnitReceivingParameter D i
    (L.reflectionDualParameter D i hi K x w hx)
  (↑(((pUniversal).map τ).normUnit) : DualNumber K) =
    inl (ScalarExtension.quadratic (T := K) (L.residualQuadratic D i) vx) +
      inr (QuadraticMap.polar (ScalarExtension.quadratic (T := K) (L.residualQuadratic D i)) vx vw) := by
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
  let p := (pUniversal).map τ
  have hn := L.reflectionResidualUnitNorm D (T := DualNumber K) i p
  have hv := L.reflectionDualTensorPoint_residualVector D i K x w hi hx
  let Qε := ScalarExtension.quadratic (T := DualNumber K) (L.residualQuadratic D i)
  rw [hv, QuadraticMap.map_add Qε, Qε.map_smul, Qε.polar_smul_right] at hn
  have he : (ε * ε : DualNumber K) = 0 := DualNumber.eps_mul_eps
  simp only [smul_eq_mul, he, zero_mul, add_zero] at hn
  rw [ScalarExtension.quadratic_natural, QuadraticOrthogonal.scalar_polar_natural] at hn
  have heps (a : K) : (ε * inl a : DualNumber K) = inr a := by
    rw [mul_comm, TrivSqZeroExt.inl_mul_inr]
    simp only [smul_eq_mul, mul_one]
  change (↑p.normUnit : DualNumber K) =
    inl (ScalarExtension.quadratic (T := K) (L.residualQuadratic D i) vx) +
      ε * inl (QuadraticMap.polar
        (ScalarExtension.quadratic (T := K) (L.residualQuadratic D i)) vx vw) at hn
  rw [heps] at hn
  exact hn

/-- The same stored unit inverse has its internally determined first-order coefficient. -/
theorem reflectionDualTensorPoint_inverseExpansion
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
  let τ := L.reflectionUnitReceivingParameter D i
    (L.reflectionDualParameter D i hi K x w hx)
  let c : K := ↑(hx.unit⁻¹)
  (↑(((pUniversal).map τ).normUnit⁻¹) : DualNumber K) =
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
  let τ := L.reflectionUnitReceivingParameter D i
    (L.reflectionDualParameter D i hi K x w hx)
  let p := (pUniversal).map τ
  let u := p.normUnit
  let c : K := ↑(hx.unit⁻¹)
  let qv := ScalarExtension.quadratic (T := K) (L.residualQuadratic D i) vx
  let bv := QuadraticMap.polar (ScalarExtension.quadratic (T := K) (L.residualQuadratic D i)) vx vw
  let candidate : DualNumber K := inl c - inr (c^2 * bv)
  have hnorm := L.reflectionDualTensorPoint_normExpansion D i K x w hi hx
  have hfst : fst (u : DualNumber K) = qv := by
    change fst (↑(p.normUnit) : DualNumber K) = qv
    rw [hnorm]
    simp only [fst_add, fst_inl, fst_inr, add_zero, qv]
  have hsnd : snd (u : DualNumber K) = bv := by
    change snd (↑(p.normUnit) : DualNumber K) = bv
    rw [hnorm]
    simp only [snd_add, snd_inl, snd_inr, zero_add, bv]
  have hc : c * qv = 1 := by
    have h := L.reflectionResidualUnitInverse D (T := K) i
      (L.reflectionCoordinateTensorPoint D i hi K x hx)
    rw [L.reflectionCoordinateTensorPoint_vector D i hi K x hx,
      L.reflectionCoordinateTensorPoint_inverseNorm D i hi K x hx] at h
    exact h
  have hleft := TrivSqZeroExt.mul_left_eq_one c (u : DualNumber K) (by rw [hfst]; exact hc)
  change ((inl c : DualNumber K) + inr (-(c * snd (u : DualNumber K) * c))) *
    (u : DualNumber K) = 1 at hleft
  rw [hsnd] at hleft
  have heq : (inl c : DualNumber K) + inr (-(c * bv * c)) = candidate := by
    apply TrivSqZeroExt.ext <;> simp [candidate, pow_two] <;> ring
  rw [heq] at hleft
  change (↑(u⁻¹) : DualNumber K) = candidate
  apply Units.inv_eq_of_mul_eq_one_right
  exact (mul_comm (u : DualNumber K) candidate).trans hleft

end LocalDensityMass.BasedLattice
