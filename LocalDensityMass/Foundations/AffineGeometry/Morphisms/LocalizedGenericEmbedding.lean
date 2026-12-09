import LocalDensityMass.Foundations.CommutativeAlgebra.UniformGenericTorsion
import LocalDensityMass.Geometry.Smoothening.DilatationLocalization

/-! Localized coefficients embed into the same entire generic tensor.
Both coefficient maps and all fractions are retained, without a flatness claim. -/
noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.UniformGenericTorsion
variable (B : Type*) [CommRing B] [IsDomain B]
  (F : Type*) [Field F] [Algebra B F] [IsFractionRing B F]
  (R : Type*) [CommRing R] [Algebra B R]

omit [IsDomain B] in
/-- Nonzero base coefficient becomes a unit in the generic tensor. -/
theorem genericUnit (a : B) (ha : a ≠ 0) :
    IsUnit (FlatClosure.genericMap B F R (algebraMap B R a)) := by
  rw [(FlatClosure.genericMap B F R).commutes,
    IsScalarTower.algebraMap_apply B F (F ⊗[B] R)]
  have hF : algebraMap B F a ≠ 0 := by
    simpa only [map_zero] using (IsFractionRing.injective B F).ne ha
  exact (isUnit_iff_ne_zero.mpr hF).map (algebraMap F (F ⊗[B] R))

/-- The principal-localization map extends the same old coefficient hom. -/
def localizedMap (a : B) (ha : a ≠ 0) :
    Localization.Away (algebraMap B R a) →ₐ[B] F ⊗[B] R :=
  DilatationLocalization.awayPoint B R (algebraMap B R a) _
    (FlatClosure.genericMap B F R) (genericUnit B F R a ha)

omit [IsDomain B] in
@[simp] theorem localizedMap_coefficient (a : B) (ha : a ≠ 0) (r : R) :
    localizedMap B F R a ha (algebraMap R (Localization.Away (algebraMap B R a)) r) =
      FlatClosure.genericMap B F R r :=
  DilatationLocalization.awayPoint_apply _ _ _ _ _ _ _

omit [IsDomain B] in
/-- Exact kernel equality after inverting the uniform annihilator. -/
theorem coefficient_eq_zero_iff (a : B) (ha : a ≠ 0)
    (h : ∀ r : R, FlatClosure.genericMap B F R r = 0 → a • r = 0) (r : R) :
    algebraMap R (Localization.Away (algebraMap B R a)) r = 0 ↔
      FlatClosure.genericMap B F R r = 0 := by
  constructor
  · intro hr
    simpa only [localizedMap_coefficient,map_zero] using congrArg (localizedMap B F R a ha) hr
  · intro hr
    apply (IsLocalization.map_eq_zero_iff (Submonoid.powers (algebraMap B R a)) _ r).mpr
    refine ⟨⟨algebraMap B R a,by exact ⟨1,by simp⟩⟩,?_⟩
    simpa only [Algebra.smul_def] using h r hr

omit [IsDomain B] in
/-- The entire localization embeds into the same generic tensor, not just coefficients. -/
theorem localizedMap_injective (a : B) (ha : a ≠ 0)
    (h : ∀ r : R, FlatClosure.genericMap B F R r = 0 → a • r = 0) :
    Function.Injective (localizedMap B F R a ha) := by
  let S := Localization.Away (algebraMap B R a)
  let e := localizedMap B F R a ha
  have zero : ∀ z : S, e z = 0 → z = 0 := by
    intro z hz
    obtain ⟨r,s,rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers (algebraMap B R a)) z
    have ht := congrArg e (IsLocalization.mk'_spec S r s)
    rw [map_mul,hz,zero_mul,localizedMap_coefficient] at ht
    apply (IsLocalization.mk'_eq_zero_iff (M := Submonoid.powers (algebraMap B R a)) (S := S) r s).mpr
    refine ⟨⟨algebraMap B R a,by exact ⟨1,by simp⟩⟩,?_⟩
    simpa only [Algebra.smul_def] using h r ht.symm
  intro z w he
  apply sub_eq_zero.mp
  apply zero
  rw [map_sub,he,sub_self]

/-- Noetherian finite type gives denominator and a whole embedding. -/
theorem finiteType_embedding [IsNoetherianRing B] [Algebra.FiniteType B R] :
    ∃ a : B, ∃ ha : a ≠ 0,
      Function.Injective (localizedMap B F R a ha) ∧
      (∀ r : R, algebraMap R (Localization.Away (algebraMap B R a)) r = 0 ↔
        FlatClosure.genericMap B F R r = 0) ∧
      Module.IsTorsionFree B (Localization.Away (algebraMap B R a)) := by
  obtain ⟨a,ha,h,hT⟩ := finiteType_denominator B F R
  exact ⟨a,ha,localizedMap_injective B F R a ha h,
    coefficient_eq_zero_iff B F R a ha h,hT⟩
end LocalDensityMass.UniformGenericTorsion
