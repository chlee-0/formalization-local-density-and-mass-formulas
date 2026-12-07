import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionResidualVectorPolynomial
import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionOpenBaseChange

/-! Localize the residual-vector quotient at its norm.
The raw target remains the tensor parameter ring. -/
noncomputable section
open Module IsLocalRing
open scoped TensorProduct
universe u
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
variable (L : BasedLattice A F n) (D : DyadicBase A κ) (i : ℕ)

local notation "Pᵥ" => MvPolynomial (Fin n) κ
local notation "Cᵥ" => MvPolynomial (Fin (Module.finrank κ (L.Residual D i))) κ
local notation "pᵥ" => L.reflectionPolynomial D.uniformizer i D.uniformizer_irreducible.ne_zero
local notation "fᵥ" => MvPolynomial.map D.reduction pᵥ
local notation "qᵥ" => L.reflectionResidualNormPolynomial D i
local notation "ψᵥ" => L.reflectionResidualVectorPolynomialMap D i
local notation "Rᵥ" => L.ReflectionOpenRing D.uniformizer i D.uniformizer_irreducible.ne_zero

/-- Localized evaluation uses the internally proved whole norm identity. -/
def reflectionResidualVectorLocalizedMap :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI := L.residualModule D i
    Localization.Away qᵥ →ₐ[κ] Localization.Away fᵥ := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.residualModule D i
  let j : Pᵥ →ₐ[κ] Localization.Away fᵥ := Algebra.algHom κ _ _
  have hunit : IsUnit ((j.comp ψᵥ) qᵥ) := by
    change IsUnit (algebraMap Pᵥ (Localization.Away fᵥ) (ψᵥ qᵥ))
    rw [L.reflectionResidualVectorPolynomialMap_norm D i]
    exact IsLocalization.Away.algebraMap_isUnit fᵥ
  exact IsLocalization.Away.liftAlgHom qᵥ hunit

/-- The full polynomial triangle includes every coefficient and coordinate. -/
theorem reflectionResidualVectorLocalizedMap_comp :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI := L.residualModule D i
    (L.reflectionResidualVectorLocalizedMap D i).comp
        (Algebra.algHom κ Cᵥ (Localization.Away qᵥ)) =
      (Algebra.algHom κ Pᵥ (Localization.Away fᵥ)).comp ψᵥ := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.residualModule D i
  apply AlgHom.ext
  intro a
  let j : Pᵥ →ₐ[κ] Localization.Away fᵥ := Algebra.algHom κ _ _
  have hunit : IsUnit ((j.comp ψᵥ) qᵥ) := by
    change IsUnit (algebraMap Pᵥ (Localization.Away fᵥ) (ψᵥ qᵥ))
    rw [L.reflectionResidualVectorPolynomialMap_norm D i]
    exact IsLocalization.Away.algebraMap_isUnit fᵥ
  change IsLocalization.Away.lift qᵥ hunit
    (algebraMap Cᵥ (Localization.Away qᵥ) a) = (j.comp ψᵥ) a
  exact IsLocalization.Away.lift_eq qᵥ hunit a

/-- The entire localized map preserves the canonical inverse of the norm. -/
theorem reflectionResidualVectorLocalizedMap_invSelf :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI := L.residualModule D i
    L.reflectionResidualVectorLocalizedMap D i
        (IsLocalization.Away.invSelf qᵥ) =
      (IsLocalization.Away.invSelf fᵥ : Localization.Away fᵥ) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.residualModule D i
  let g := L.reflectionResidualVectorLocalizedMap D i
  have hq : g (algebraMap Cᵥ (Localization.Away qᵥ) qᵥ) =
      algebraMap Pᵥ (Localization.Away fᵥ) fᵥ := by
    have h := AlgHom.congr_fun
      (L.reflectionResidualVectorLocalizedMap_comp D i) qᵥ
    change g (algebraMap Cᵥ (Localization.Away qᵥ) qᵥ) =
      algebraMap Pᵥ (Localization.Away fᵥ) (ψᵥ qᵥ) at h
    rw [L.reflectionResidualVectorPolynomialMap_norm D i] at h
    exact h
  apply (IsLocalization.Away.algebraMap_isUnit fᵥ).mul_left_cancel
  calc
    algebraMap Pᵥ (Localization.Away fᵥ) fᵥ * g (IsLocalization.Away.invSelf qᵥ) =
        g (algebraMap Cᵥ (Localization.Away qᵥ) qᵥ *
          IsLocalization.Away.invSelf qᵥ) := by rw [map_mul, hq]
    _ = 1 := by rw [IsLocalization.Away.mul_invSelf, map_one]
    _ = algebraMap Pᵥ (Localization.Away fᵥ) fᵥ *
        IsLocalization.Away.invSelf fᵥ := (IsLocalization.Away.mul_invSelf fᵥ).symm

/-- The vector-open map lands in the same raw tensor parameter ring. -/
def reflectionResidualVectorRawMap :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI := L.residualModule D i
    Localization.Away qᵥ →ₐ[κ] κ ⊗[A] Rᵥ := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.residualModule D i
  exact (L.reflectionOpenResidueEquiv D i).symm.toAlgHom.comp
    (L.reflectionResidualVectorLocalizedMap D i)

/-- The localization equivalence identifies the whole raw triangle. -/
theorem reflectionResidualVectorRawMap_comp :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI := L.residualModule D i
    ((L.reflectionOpenResidueEquiv D i).toAlgHom.comp
        (L.reflectionResidualVectorRawMap D i)).comp
        (Algebra.algHom κ Cᵥ (Localization.Away qᵥ)) =
      (Algebra.algHom κ Pᵥ (Localization.Away fᵥ)).comp ψᵥ := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.residualModule D i
  have h := L.reflectionResidualVectorLocalizedMap_comp D i
  apply AlgHom.ext
  intro a
  simpa only [AlgHom.comp_apply, reflectionResidualVectorRawMap,
    AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply] using AlgHom.congr_fun h a

/-- The inverse is the tensor coefficient, also in the zero ring. -/
theorem reflectionResidualVectorRawMap_invSelf :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI := L.residualModule D i
    L.reflectionResidualVectorRawMap D i
        (IsLocalization.Away.invSelf qᵥ) =
      (1 : κ) ⊗ₜ[A] (IsLocalization.Away.invSelf pᵥ : Rᵥ) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.residualModule D i
  let e := L.reflectionOpenResidueEquiv D i
  have hp : e ((1 : κ) ⊗ₜ[A] (algebraMap (MvPolynomial (Fin n) A) Rᵥ pᵥ)) =
      algebraMap Pᵥ (Localization.Away fᵥ) fᵥ := by
    change PrincipalOpen.baseChangeEquiv pᵥ
      ((1 : κ) ⊗ₜ[A] (algebraMap (MvPolynomial (Fin n) A) Rᵥ pᵥ)) = _
    have h := PrincipalOpen.baseChangeEquiv_tmul_algebraMap pᵥ (1 : κ) pᵥ
    change PrincipalOpen.baseChangeEquiv pᵥ
      ((1 : κ) ⊗ₜ[A] (algebraMap (MvPolynomial (Fin n) A) Rᵥ pᵥ)) =
        algebraMap κ (Localization.Away fᵥ) 1 *
          algebraMap Pᵥ (Localization.Away fᵥ) fᵥ at h
    rw [map_one, one_mul] at h
    exact h
  have hinv : e ((1 : κ) ⊗ₜ[A] (IsLocalization.Away.invSelf pᵥ : Rᵥ)) =
      (IsLocalization.Away.invSelf fᵥ : Localization.Away fᵥ) := by
    have hraw := congrArg
      (Algebra.TensorProduct.includeRight (R := A) (A := κ) (B := Rᵥ))
      (IsLocalization.Away.mul_invSelf pᵥ :
        algebraMap (MvPolynomial (Fin n) A) Rᵥ pᵥ *
          IsLocalization.Away.invSelf pᵥ = 1)
    have he := congrArg e hraw
    simp only [map_mul, map_one, Algebra.TensorProduct.includeRight_apply] at he
    rw [hp] at he
    apply (IsLocalization.Away.algebraMap_isUnit fᵥ).mul_left_cancel
    exact he.trans (IsLocalization.Away.mul_invSelf fᵥ).symm
  apply e.injective
  change e (e.symm (L.reflectionResidualVectorLocalizedMap D i
    (IsLocalization.Away.invSelf qᵥ))) = _
  rw [e.apply_symm_apply, L.reflectionResidualVectorLocalizedMap_invSelf D i]
  exact hinv.symm

end LocalDensityMass.BasedLattice
