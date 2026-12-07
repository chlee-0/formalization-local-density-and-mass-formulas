import LocalDensityMass.Foundations.LocalFields.GenericLocalDVR
import Mathlib.RingTheory.Localization.BaseChange

/-! Scalar comparison of the fraction-field tensor product. R is not made into an F-algebra. -/
noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.BasedLattice
section FractionLocalization
variable {S K : Type*} [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
  [Field K] [Algebra S K] [IsFractionRing S K]

private theorem fraction_away_of_uniformizer (p : S) (hp : Irreducible p) :
    IsLocalization.Away p K := by
  have hpK : algebraMap S K p ≠ 0 := by
    intro h
    exact hp.ne_zero ((IsFractionRing.injective S K) (h.trans (map_zero _).symm))
  refine IsLocalization.Away.mk p (isUnit_iff_ne_zero.mpr hpK) ?_ ?_
  · intro z
    by_cases hz : z = 0
    · subst z
      exact ⟨0,0,by simp⟩
    obtain ⟨k,u,rfl⟩ :=
      IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible hp hz
    cases k with
    | ofNat k =>
      refine ⟨0,(u:S)*p^k,?_⟩
      simp [Units.smul_def,Algebra.smul_def,map_mul,map_pow]
    | negSucc k =>
      refine ⟨k+1,(u:S),?_⟩
      simp [Units.smul_def,Algebra.smul_def,zpow_negSucc,hpK,mul_assoc]
  · intro a b h
    exact ⟨0,by simpa using (IsFractionRing.injective S K h)⟩
end FractionLocalization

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

/-- Same F enters the fraction field through its universal pi map.
No F-algebra structure is asserted on the integral receiving ring R. -/
def specialFractionCoefficient :
    letI : IsDomain Rₚ := L.specialPrime_domain D m q hq hm
    F →ₐ[A] FractionRing Rₚ := by
  letI : IsDomain Rₚ := L.specialPrime_domain D m q hq hm
  letI : IsDiscreteValuationRing Rₚ := L.specialPrime_dvr D m q hq hm
  letI : IsLocalization.Away D.uniformizer F :=
    fraction_away_of_uniformizer D.uniformizer D.uniformizer_irreducible
  refine IsLocalization.Away.liftAlgHom (S := F)
    (f := Algebra.ofId A (FractionRing Rₚ)) D.uniformizer ?_
  apply isUnit_iff_ne_zero.mpr
  change algebraMap A (FractionRing Rₚ) D.uniformizer ≠ 0
  rw [IsScalarTower.algebraMap_apply A Rₚ (FractionRing Rₚ)]
  intro hz
  exact (L.specialPrime_uniformizer D m q hq hm).ne_zero
    ((IsFractionRing.injective Rₚ (FractionRing Rₚ))
      (hz.trans (map_zero (algebraMap Rₚ (FractionRing Rₚ))).symm))

/-- R-left generic tensor is canonical FracR,using OWN DVR/uniformizer.
An arbitrary torsion-free A-algebra would not justify this equivalence. -/
def specialFractionTensorEquiv :
    letI : IsDomain Rₚ := L.specialPrime_domain D m q hq hm
    Rₚ ⊗[A] F ≃ₐ[Rₚ] FractionRing Rₚ := by
  letI : IsDomain Rₚ := L.specialPrime_domain D m q hq hm
  letI : IsDiscreteValuationRing Rₚ := L.specialPrime_dvr D m q hq hm
  letI : IsLocalization.Away D.uniformizer F :=
    fraction_away_of_uniformizer D.uniformizer D.uniformizer_irreducible
  letI : IsLocalization.Away (algebraMap A Rₚ D.uniformizer) (FractionRing Rₚ) :=
    fraction_away_of_uniformizer _ (L.specialPrime_uniformizer D m q hq hm)
  -- The Away.tensor instance supplies this R-left tensor.
  -- No submonoid transport or additional receiving localization premise is needed.
  exact IsLocalization.algEquiv (Submonoid.powers (algebraMap A Rₚ D.uniformizer))
    (Rₚ ⊗[A] F) (FractionRing Rₚ)

/-- Integral coefficient path, before any physical tensor use. -/
theorem specialFractionCoefficient_integral (a : A) :
    letI : IsDomain Rₚ := L.specialPrime_domain D m q hq hm
    L.specialFractionCoefficient D m hm q hq (algebraMap A F a) =
      algebraMap A (FractionRing Rₚ) a := by
  letI : IsDomain Rₚ := L.specialPrime_domain D m q hq hm
  exact (L.specialFractionCoefficient D m hm q hq).commutes a

private theorem fraction_tensor_right (x : F) :
    letI : IsDomain Rₚ := L.specialPrime_domain D m q hq hm
    L.specialFractionTensorEquiv D m hm q hq (1 ⊗ₜ[A] x) =
      L.specialFractionCoefficient D m hm q hq x := by
  letI : IsDomain Rₚ := L.specialPrime_domain D m q hq hm
  letI : IsLocalization.Away D.uniformizer F :=
    fraction_away_of_uniformizer D.uniformizer D.uniformizer_irreducible
  let e := L.specialFractionTensorEquiv D m hm q hq
  let f := L.specialFractionCoefficient D m hm q hq
  have hh : e.toRingHom.comp
      (Algebra.TensorProduct.includeRight : F →ₐ[A] Rₚ ⊗[A] F).toRingHom =
        f.toRingHom := by
    apply IsLocalization.ringHom_ext (Submonoid.powers D.uniformizer)
    ext a
    change e (1 ⊗ₜ[A] algebraMap A F a) = f (algebraMap A F a)
    rw [← Algebra.TensorProduct.tmul_one_eq_one_tmul]
    calc
      e (algebraMap A Rₚ a ⊗ₜ[A] (1:F)) =
          algebraMap Rₚ (FractionRing Rₚ) (algebraMap A Rₚ a) := e.commutes _
      _ = algebraMap A (FractionRing Rₚ) a :=
        (IsScalarTower.algebraMap_apply A Rₚ (FractionRing Rₚ) a).symm
      _ = f (algebraMap A F a) := (f.commutes a).symm
  exact RingHom.congr_fun hh x

/-- All pure tensors retain both coefficient legs, with R on the left. -/
theorem specialFractionTensorEquiv_tmul (r : Rₚ) (x : F) :
    letI : IsDomain Rₚ := L.specialPrime_domain D m q hq hm
    L.specialFractionTensorEquiv D m hm q hq (r ⊗ₜ[A] x) =
      algebraMap Rₚ (FractionRing Rₚ) r *
        L.specialFractionCoefficient D m hm q hq x := by
  letI : IsDomain Rₚ := L.specialPrime_domain D m q hq hm
  let e := L.specialFractionTensorEquiv D m hm q hq
  rw [show r ⊗ₜ[A] x = (r ⊗ₜ[A] (1:F))*((1:Rₚ) ⊗ₜ[A] x) by
    rw [Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul],map_mul]
  rw [show e (r ⊗ₜ[A] (1:F)) = algebraMap Rₚ (FractionRing Rₚ) r from e.commutes r,
    L.fraction_tensor_right D m hm q hq]

/-- Entire inverse on the receiving coefficient map. -/
theorem specialFractionTensorEquiv_symm_left (r : Rₚ) :
    letI : IsDomain Rₚ := L.specialPrime_domain D m q hq hm
    (L.specialFractionTensorEquiv D m hm q hq).symm
      (algebraMap Rₚ (FractionRing Rₚ) r) = r ⊗ₜ[A] (1:F) := by
  letI : IsDomain Rₚ := L.specialPrime_domain D m q hq hm
  exact (L.specialFractionTensorEquiv D m hm q hq).symm.commutes r

/-- Entire inverse on the F coefficient map. -/
theorem specialFractionTensorEquiv_symm_right (x : F) :
    letI : IsDomain Rₚ := L.specialPrime_domain D m q hq hm
    (L.specialFractionTensorEquiv D m hm q hq).symm
      (L.specialFractionCoefficient D m hm q hq x) = (1:Rₚ) ⊗ₜ[A] x := by
  letI : IsDomain Rₚ := L.specialPrime_domain D m q hq hm
  apply (L.specialFractionTensorEquiv D m hm q hq).injective
  rw [AlgEquiv.apply_symm_apply,L.fraction_tensor_right D m hm q hq]

-- No physical exterior/tensor or Lie equality follows from these scalar comparisons.
end LocalDensityMass.BasedLattice
