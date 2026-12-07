import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionResidualVectorNormCoefficient
import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionResidualVectorBinding

/-! Whole residual-vector comparison on the raw parameter ring. -/
noncomputable section
open IsLocalRing
open scoped TensorProduct
universe u
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (i : ℕ)
local notation "P" => MvPolynomial (Fin n) κ
local notation "C" => MvPolynomial (Fin (Module.finrank κ (L.Residual D i))) κ
local notation "q" => L.reflectionResidualNormPolynomial D i
local notation "p" => L.reflectionPolynomial D.uniformizer i D.uniformizer_irreducible.ne_zero
local notation "f" => MvPolynomial.map D.reduction p
local notation "R" => L.ReflectionOpenRing D.uniformizer i D.uniformizer_irreducible.ne_zero
local notation "B" => κ ⊗[A] R

/-- The coefficient map is the inverse of the base-change equivalence. -/
def reflectionResidualVectorCoefficientMap :
    letI : Algebra A κ := D.reduction.toAlgebra
    P →ₐ[κ] B := by
  letI : Algebra A κ := D.reduction.toAlgebra
  exact (L.reflectionOpenResidueEquiv D i).symm.toAlgHom.comp
    (Algebra.algHom κ P (Localization.Away f))

/-- Every polynomial coefficient follows the same tensor inclusion. -/
theorem reflectionResidualVectorCoefficientMap_algebraMap
    (a : MvPolynomial (Fin n) A) :
    letI : Algebra A κ := D.reduction.toAlgebra
    L.reflectionResidualVectorCoefficientMap D i (MvPolynomial.map D.reduction a) =
      (1 : κ) ⊗ₜ[A] (algebraMap (MvPolynomial (Fin n) A) R a) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  apply (L.reflectionOpenResidueEquiv D i).injective
  change L.reflectionOpenResidueEquiv D i
    ((L.reflectionOpenResidueEquiv D i).symm
      (algebraMap P (Localization.Away f) (MvPolynomial.map D.reduction a))) = _
  rw [AlgEquiv.apply_symm_apply]
  change _ = PrincipalOpen.baseChangeEquiv p
    ((1 : κ) ⊗ₜ[A] (algebraMap (MvPolynomial (Fin n) A) R a))
  have h := PrincipalOpen.baseChangeEquiv_tmul_algebraMap p (1 : κ) a
  change PrincipalOpen.baseChangeEquiv p
    ((1 : κ) ⊗ₜ[A] (algebraMap (MvPolynomial (Fin n) A) R a)) =
      algebraMap κ (Localization.Away f) 1 *
        algebraMap P (Localization.Away f) (MvPolynomial.map D.reduction a) at h
  rw [map_one, one_mul] at h
  exact h.symm

/-- The entire residual-vector polynomial triangle has its raw target. -/
theorem reflectionResidualVectorRawMap_polynomial :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI := L.residualModule D i
    (L.reflectionResidualVectorRawMap D i).comp
        (Algebra.algHom κ _ (Localization.Away (L.reflectionResidualNormPolynomial D i))) =
      (L.reflectionResidualVectorCoefficientMap D i).comp
        (L.reflectionResidualVectorPolynomialMap D i) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.residualModule D i
  apply AlgHom.ext
  intro a
  apply (L.reflectionOpenResidueEquiv D i).injective
  change (L.reflectionOpenResidueEquiv D i).toAlgHom
    (L.reflectionResidualVectorRawMap D i (algebraMap _ _ a)) =
      L.reflectionOpenResidueEquiv D i
        ((L.reflectionOpenResidueEquiv D i).symm
          (algebraMap P (Localization.Away f)
            (L.reflectionResidualVectorPolynomialMap D i a)))
  rw [AlgEquiv.apply_symm_apply]
  exact AlgHom.congr_fun (L.reflectionResidualVectorRawMap_comp D i) a

/-- The whole universal quotient vector is the tensor-point projection. -/
theorem reflectionResidualVectorRawMap_vector :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI := L.residualModule D i
    ScalarExtension.coordinateVector (L.residualQuadraticBasis D i)
        (fun j => L.reflectionResidualVectorRawMap D i
          (algebraMap C (Localization.Away q) (MvPolynomial.X j))) =
      L.residueTensorProjection D (T := B) i
        ((L.reflectionUniversalPoint D.uniformizer i D.uniformizer_irreducible.ne_zero).map
          (Algebra.TensorProduct.includeRight : R →ₐ[A] B)).vector := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.residualModule D i
  letI : Algebra A P := ((algebraMap κ P).comp D.reduction).toAlgebra
  letI : SMul A P := Algebra.toSMul
  letI : Module A P := Algebra.toModule
  letI : SMul κ P := Algebra.toSMul
  letI : Module κ P := Algebra.toModule
  letI : IsScalarTower A κ P := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let χ := L.reflectionResidualVectorCoefficientMap D i
  have hc : (fun j => L.reflectionResidualVectorRawMap D i
        (algebraMap C (Localization.Away q) (MvPolynomial.X j))) =
      (fun j => χ (L.reflectionResidualVectorCoordinates D i j)) := by
    funext j
    have h := AlgHom.congr_fun (L.reflectionResidualVectorRawMap_polynomial D i)
      (MvPolynomial.X j)
    change L.reflectionResidualVectorRawMap D i
        (algebraMap C (Localization.Away q) (MvPolynomial.X j)) =
      χ (MvPolynomial.aeval (L.reflectionResidualVectorCoordinates D i)
        (MvPolynomial.X j)) at h
    rw [MvPolynomial.aeval_X] at h
    exact h
  rw [hc, ← ScalarExtension.coordinateVector_natural]
  change ScalarExtension.map χ
    (ScalarExtension.coordinateVector (L.residualQuadraticBasis D i)
      (((L.residualQuadraticBasis D i).baseChange P).equivFun
        (L.residueTensorProjection D (T := P) i
          (ScalarExtension.coordinateVector
            (L.reflectionBasis D.uniformizer i D.uniformizer_irreducible.ne_zero)
            (MvPolynomial.X : Fin n → P))))) = _
  rw [ScalarExtension.coordinateVector_coordinates,
    L.residueTensorProjection_receiving_natural]
  apply congrArg (L.residueTensorProjection D (T := B) i)
  rw [ScalarExtension.coordinateVector_natural]
  change ScalarExtension.coordinateVector
      (L.reflectionBasis D.uniformizer i D.uniformizer_irreducible.ne_zero)
      (fun j => χ (MvPolynomial.X j)) =
    ScalarExtension.map Algebra.TensorProduct.includeRight
      (ScalarExtension.coordinateVector
        (L.reflectionBasis D.uniformizer i D.uniformizer_irreducible.ne_zero)
        (PrincipalOpen.coordinates p (AlgHom.id A R)))
  rw [ScalarExtension.coordinateVector_natural]
  congr 1
  funext j
  change χ (MvPolynomial.X j) =
    (1 : κ) ⊗ₜ[A] (algebraMap (MvPolynomial (Fin n) A) R (MvPolynomial.X j))
  have h := L.reflectionResidualVectorCoefficientMap_algebraMap D i (MvPolynomial.X j)
  rw [MvPolynomial.map_X] at h
  exact h

end LocalDensityMass.BasedLattice
