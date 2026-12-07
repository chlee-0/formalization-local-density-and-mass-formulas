import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionResidualVectorLocalization
import LocalDensityMass.Geometry.Components.ReflectionAndDickson.NaiveReflection

/-! The localized vector norm inverse is the stored coefficient
of the same universal tensor reflection. -/
noncomputable section
open IsLocalRing
open scoped TensorProduct
universe u
namespace LocalDensityMass.BasedLattice
variable {A F : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F] {n : ℕ}
variable (L : BasedLattice A F n)

/-- The represented universal point stores the canonical norm inverse. -/
theorem reflectionUniversalPoint_inverseNorm (π : A) (i : ℕ) (hπ : π ≠ 0) :
    (↑((L.reflectionUniversalPoint π i hπ).normUnit⁻¹) :
        L.ReflectionOpenRing π i hπ) =
      IsLocalization.Away.invSelf (L.reflectionPolynomial π i hπ) := by
  let p := L.reflectionPolynomial π i hπ
  let R := L.ReflectionOpenRing π i hπ
  let u := (L.reflectionUniversalPoint π i hπ).normUnit
  have hvalue : (u : R) = algebraMap (MvPolynomial (Fin n) A) R p := by
    change ((PrincipalOpen.coordinates_unit p (AlgHom.id A R)).unit : R) = _
    rw [IsUnit.unit_spec]
    exact (AlgHom.congr_fun
      (PrincipalOpen.restriction_eq_aeval p (AlgHom.id A R)) p).symm
  have hmul : (u : R) * IsLocalization.Away.invSelf p = 1 := by
    rw [hvalue]
    exact IsLocalization.Away.mul_invSelf p
  exact Units.inv_eq_of_mul_eq_one_right hmul

variable {κ : Type u} [Field κ] [Fintype κ] [CharP κ 2]
variable (D : DyadicBase A κ) (i : ℕ)
local notation "Rᵥ" => L.ReflectionOpenRing D.uniformizer i D.uniformizer_irreducible.ne_zero
local notation "pᵥ" => L.reflectionPolynomial D.uniformizer i D.uniformizer_irreducible.ne_zero
local notation "pUniversal" => L.reflectionUniversalPoint D.uniformizer i D.uniformizer_irreducible.ne_zero

/-- IncludeRight preserves the entire inverse stored by the point. -/
theorem reflectionRawTensorPoint_inverseNorm :
    letI : Algebra A κ := D.reduction.toAlgebra
    (↑(((pUniversal).map
        (Algebra.TensorProduct.includeRight : Rᵥ →ₐ[A] κ ⊗[A] Rᵥ)).normUnit⁻¹) :
        κ ⊗[A] Rᵥ) =
      (1 : κ) ⊗ₜ[A] (IsLocalization.Away.invSelf pᵥ : Rᵥ) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  change Algebra.TensorProduct.includeRight (↑((pUniversal).normUnit⁻¹) : Rᵥ) = _
  exact congrArg
    (Algebra.TensorProduct.includeRight (R := A) (A := κ) (B := Rᵥ))
    (L.reflectionUniversalPoint_inverseNorm D.uniformizer i
      D.uniformizer_irreducible.ne_zero)

/-- The localized coefficient equals the same raw tensor-point inverse. -/
theorem reflectionResidualVectorRawMap_inverseNorm :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI := L.residualModule D i
    L.reflectionResidualVectorRawMap D i
        (IsLocalization.Away.invSelf (L.reflectionResidualNormPolynomial D i)) =
      (↑(((pUniversal).map
        (Algebra.TensorProduct.includeRight : Rᵥ →ₐ[A] κ ⊗[A] Rᵥ)).normUnit⁻¹) :
        κ ⊗[A] Rᵥ) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.residualModule D i
  exact (L.reflectionResidualVectorRawMap_invSelf D i).trans
    (L.reflectionRawTensorPoint_inverseNorm D i).symm

end LocalDensityMass.BasedLattice
