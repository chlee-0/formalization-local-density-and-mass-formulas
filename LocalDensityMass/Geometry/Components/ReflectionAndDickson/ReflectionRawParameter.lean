import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionUniversalUnit
import LocalDensityMass.Geometry.Components.ReflectionAndDickson.ReflectionOpenBaseChange
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.TensorProduct.Maps

/-! Same active reflection fibre, its entire nilradical quotient,
and localized and scalar-extended parameter algebras. -/
noncomputable section
open IsLocalRing
open scoped TensorProduct
universe u
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (i : ℕ)
  (hi : i ∈ L.residualIndices D)
local notation "R" => L.ReflectionOpenRing D.uniformizer i D.uniformizer_irreducible.ne_zero
local notation "B" => κ ⊗[A] R
local notation "Bred" => B ⧸ nilradical B

include hi in
/-- The active raw fibre has zero entire nilradical, by its domain theorem. -/
theorem reflectionRawParameter_nilradical :
    letI : Algebra A κ := D.reduction.toAlgebra
    nilradical B = ⊥ := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI := L.reflectionOpenBaseChange_domain D i hi κ
  exact nilradical_eq_zero B

/-- The reduced quotient and same raw tensor ring are canonically equivalent. -/
def reflectionRawParameterEquiv :
    letI : Algebra A κ := D.reduction.toAlgebra
    Bred ≃ₐ[κ] B := by
  letI : Algebra A κ := D.reduction.toAlgebra
  exact (Ideal.quotientEquivAlgOfEq κ (L.reflectionRawParameter_nilradical D i hi)).trans
    (AlgEquiv.quotientBot κ B)

/-- Every raw tensor coefficient is recovered from its quotient class. -/
theorem reflectionRawParameterEquiv_mk :
    letI : Algebra A κ := D.reduction.toAlgebra
    ∀ b : B, L.reflectionRawParameterEquiv D i hi (Ideal.Quotient.mk (nilradical B) b) = b := by
  letI : Algebra A κ := D.reduction.toAlgebra
  intro b
  change AlgEquiv.quotientBot κ B
    (Ideal.quotientEquivAlgOfEq κ (L.reflectionRawParameter_nilradical D i hi)
      (Ideal.Quotient.mk (nilradical B) b)) = b
  rw [Ideal.quotientEquivAlgOfEq_mk, AlgEquiv.quotientBot_mk]

/-- The entire inverse is the nilradical quotient map, not a chosen identification. -/
theorem reflectionRawParameterEquiv_symm :
    letI : Algebra A κ := D.reduction.toAlgebra
    (L.reflectionRawParameterEquiv D i hi).symm.toAlgHom =
      Ideal.Quotient.mkₐ κ (nilradical B) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  apply AlgHom.ext
  intro b
  apply (L.reflectionRawParameterEquiv D i hi).injective
  exact ((L.reflectionRawParameterEquiv D i hi).apply_symm_apply b).trans
    (L.reflectionRawParameterEquiv_mk D i hi b).symm

/-- The entire localized parameter map becomes its tensor inclusion. -/
theorem reflectionRawParameterEquiv_parameter :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : IsScalarTower A κ Bred := inferInstance
    ((L.reflectionRawParameterEquiv D i hi).toAlgHom.restrictScalars A).comp
      (L.reflectionReducedParameterMap D i) =
      (Algebra.TensorProduct.includeRight : R →ₐ[A] B) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : IsScalarTower A κ Bred := inferInstance
  apply AlgHom.ext
  intro r
  change L.reflectionRawParameterEquiv D i hi
    (Ideal.Quotient.mk (nilradical B) ((1 : κ) ⊗ₜ[A] r)) = (1 : κ) ⊗ₜ[A] r
  exact L.reflectionRawParameterEquiv_mk D i hi _

/-- The same reduced parameter quotient is the mapped-polynomial principal open. -/
def reflectionRawParameterLocalizationEquiv :
    letI : Algebra A κ := D.reduction.toAlgebra
    Bred ≃ₐ[κ] Localization.Away (MvPolynomial.map D.reduction
      (L.reflectionPolynomial D.uniformizer i D.uniformizer_irreducible.ne_zero)) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  exact (L.reflectionRawParameterEquiv D i hi).trans (L.reflectionOpenResidueEquiv D i)

/-- The localization comparison retains every polynomial coefficient of the tensor. -/
theorem reflectionRawParameterLocalizationEquiv_mk_tmul :
    letI : Algebra A κ := D.reduction.toAlgebra
    ∀ (a : κ) (f : MvPolynomial (Fin n) A),
      L.reflectionRawParameterLocalizationEquiv D i hi
        (Ideal.Quotient.mk (nilradical B) (a ⊗ₜ[A] (algebraMap _ R f))) =
      algebraMap κ _ a * algebraMap _ _ (MvPolynomial.map D.reduction f) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  intro a f
  change L.reflectionOpenResidueEquiv D i
    (L.reflectionRawParameterEquiv D i hi
      (Ideal.Quotient.mk (nilradical B) (a ⊗ₜ[A] (algebraMap _ R f)))) = _
  rw [L.reflectionRawParameterEquiv_mk]
  exact PrincipalOpen.baseChangeEquiv_tmul_algebraMap _ a f

section BaseChange
variable (T : Type u) [CommRing T] [Algebra κ T]

/-- The entire quotient scalar extension is the same raw fibre over every receiving ring. -/
def reflectionRawParameterBaseChangeEquiv :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
    letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    T ⊗[κ] Bred ≃ₐ[T] T ⊗[A] R := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact (Algebra.TensorProduct.congr (AlgEquiv.refl : T ≃ₐ[T] T)
    (L.reflectionRawParameterEquiv D i hi)).trans
      (Algebra.TensorProduct.cancelBaseChange A κ T T R)

/-- All receiving scalars and localized coefficients follow the scalar tower. -/
theorem reflectionRawParameterBaseChangeEquiv_tmul_mk :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
    letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    ∀ (t : T) (a : κ) (r : R),
      L.reflectionRawParameterBaseChangeEquiv D i hi T
        (t ⊗ₜ[κ] (Ideal.Quotient.mk (nilradical B) (a ⊗ₜ[A] r))) =
      (a • t) ⊗ₜ[A] r := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  intro t a r
  simp only [reflectionRawParameterBaseChangeEquiv, AlgEquiv.trans_apply,
    Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul,
    AlgEquiv.coe_toAlgHom, AlgEquiv.coe_refl, L.reflectionRawParameterEquiv_mk,
    Algebra.TensorProduct.cancelBaseChange_tmul]
  rfl

/-- The complete inverse preserves the tensor and quotient class. -/
theorem reflectionRawParameterBaseChangeEquiv_symm_tmul :
    letI : Algebra A κ := D.reduction.toAlgebra
    letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
    letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    ∀ (t : T) (r : R),
      (L.reflectionRawParameterBaseChangeEquiv D i hi T).symm (t ⊗ₜ[A] r) =
      t ⊗ₜ[κ] (Ideal.Quotient.mk (nilradical B) ((1 : κ) ⊗ₜ[A] r)) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  letI : Algebra A T := ((algebraMap κ T).comp D.reduction).toAlgebra
  letI : IsScalarTower A κ T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  intro t r
  apply (L.reflectionRawParameterBaseChangeEquiv D i hi T).injective
  rw [(L.reflectionRawParameterBaseChangeEquiv D i hi T).apply_symm_apply,
    L.reflectionRawParameterBaseChangeEquiv_tmul_mk, one_smul]

end BaseChange
end LocalDensityMass.BasedLattice
