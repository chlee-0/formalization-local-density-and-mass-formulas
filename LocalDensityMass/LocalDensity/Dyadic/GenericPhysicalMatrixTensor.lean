import LocalDensityMass.Foundations.FlatDescent.GenericFractionTensor
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-! Comparison for the whole R-left matrix tensor, not only
coordinate functions. -/
noncomputable section
open scoped TensorProduct Matrix
namespace LocalDensityMass.BasedLattice
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
  (q : Ideal (L.componentResidueRing D m)) [q.IsPrime]
  (hq : q ∈ minimalPrimes (L.componentResidueRing D m))
attribute [local instance] specialPrime_prime
local notation "Rₚ" => Localization.AtPrime (L.specialPrime D m q)

/-- Whole tensor comparison,through finite-Pi distribution and R tensor_A F ~= FracR. No receiving finite-dimensionality or basis is assumed. -/
def specialPhysicalMatrixTensorEquiv :
    letI : IsDomain Rₚ := L.specialPrime_domain D m q hq hm
    Rₚ ⊗[A] Matrix (Fin n) (Fin n) F ≃ₗ[Rₚ]
      Matrix (Fin n) (Fin n) (FractionRing Rₚ) := by
  letI : IsDomain Rₚ := L.specialPrime_domain D m q hq hm
  exact (TensorProduct.piRight A Rₚ Rₚ (fun _ : Fin n => Fin n → F)) ≪≫ₗ
    (LinearEquiv.piCongrRight fun _ : Fin n =>
      TensorProduct.piRight A Rₚ Rₚ (fun _ : Fin n => F)) ≪≫ₗ
    (LinearEquiv.piCongrRight fun _ : Fin n =>
      LinearEquiv.piCongrRight fun _ : Fin n =>
        (L.specialFractionTensorEquiv D m hm q hq).toLinearEquiv)

/-- Every pure tensor keeps both coefficient maps in their given order. -/
theorem specialPhysicalMatrixTensorEquiv_tmul (r : Rₚ)
    (M : Matrix (Fin n) (Fin n) F) :
    letI : IsDomain Rₚ := L.specialPrime_domain D m q hq hm
    L.specialPhysicalMatrixTensorEquiv D m hm q hq (r ⊗ₜ[A] M) =
      fun i j => algebraMap Rₚ (FractionRing Rₚ) r *
        L.specialFractionCoefficient D m hm q hq (M i j) := by
  letI : IsDomain Rₚ := L.specialPrime_domain D m q hq hm
  ext i j
  change L.specialFractionTensorEquiv D m hm q hq (r ⊗ₜ[A] M i j) = _
  exact L.specialFractionTensorEquiv_tmul D m hm q hq r (M i j)

/-- Entire inverse triangle for every matrix tensor. -/
theorem specialPhysicalMatrixTensorEquiv_left
    (t : Rₚ ⊗[A] Matrix (Fin n) (Fin n) F) :
    letI : IsDomain Rₚ := L.specialPrime_domain D m q hq hm
    (L.specialPhysicalMatrixTensorEquiv D m hm q hq).symm
      (L.specialPhysicalMatrixTensorEquiv D m hm q hq t) = t := by
  letI : IsDomain Rₚ := L.specialPrime_domain D m q hq hm
  exact (L.specialPhysicalMatrixTensorEquiv D m hm q hq).symm_apply_apply t

/-- Entire inverse triangle for every matrix over the same fraction field. -/
theorem specialPhysicalMatrixTensorEquiv_right :
    letI : IsDomain Rₚ := L.specialPrime_domain D m q hq hm
    ∀ M : Matrix (Fin n) (Fin n) (FractionRing Rₚ),
      L.specialPhysicalMatrixTensorEquiv D m hm q hq
        ((L.specialPhysicalMatrixTensorEquiv D m hm q hq).symm M) = M := by
  letI : IsDomain Rₚ := L.specialPrime_domain D m q hq hm
  exact (L.specialPhysicalMatrixTensorEquiv D m hm q hq).apply_symm_apply

end LocalDensityMass.BasedLattice
