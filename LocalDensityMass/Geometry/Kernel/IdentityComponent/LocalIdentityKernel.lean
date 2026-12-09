import LocalDensityMass.Foundations.AffineGeometry.Morphisms.GenericIdentityLocalization

/-! A local kernel vanishes when formal smoothness supplies the local
Jacobian injection and the compatible point differential is injective. -/
noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.LocalIdentityKernel
open AffineEtaleReduction
universe u
variable {K R : Type u} [Field K] [CommRing R] [Algebra K R] [IsLocalRing R]

/-- The rational counit identifies the residue field, with its R-action. -/
def residueEquiv (ε : R →ₐ[K] K)
    (hε : RingHom.ker ε.toRingHom = IsLocalRing.maximalIdeal R) :
    letI : Algebra R K := ε.toAlgebra
    IsLocalRing.ResidueField R ≃ₐ[R] K := by
  letI : Algebra R K := ε.toAlgebra
  exact (Ideal.quotientEquivAlgOfEq R hε.symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective
      (f := Algebra.ofId R K) (RationalIdentity.counit_surjective ε))

/-- Local Nakayama at the same field-valued point reflects zero finite modules. -/
theorem subsingleton_of_point_tensor {M : Type u} [AddCommGroup M] [Module R M]
    [Module.Finite R M] (ε : R →ₐ[K] K)
    (hε : RingHom.ker ε.toRingHom = IsLocalRing.maximalIdeal R)
    (h : letI : Algebra R K := ε.toAlgebra; Subsingleton (K ⊗[R] M)) :
    Subsingleton M := by
  letI : Algebra R K := ε.toAlgebra
  letI : Subsingleton (K ⊗[R] M) := h
  haveI : Subsingleton (IsLocalRing.ResidueField R ⊗[R] M) :=
    (TensorProduct.congr (residueEquiv ε hε).toLinearEquiv
      (LinearEquiv.refl R M)).injective.subsingleton
  exact (IsLocalRing.subsingleton_tensorProduct (R := R) (M := M)).mp inferInstance

variable {S : Type u} [CommRing S] [Algebra K S] [IsLocalRing S]
variable [IsNoetherianRing R] [Algebra.FormallySmooth K R] [Algebra.FormallySmooth K S]
  [Module.Free R Ω[R⁄K]] [Module.Finite R Ω[R⁄K]]

/-- The local Jacobian criterion and point cotangent injection kill the
entire kernel ideal. No dimension or domain hypothesis is supplied. -/
theorem kernel_eq_bot (ε : R →ₐ[K] K) (η : S →ₐ[K] K) (f : R →ₐ[K] S)
    (hf : η.comp f = ε) (hs : Function.Surjective f)
    (hε : RingHom.ker ε.toRingHom = IsLocalRing.maximalIdeal R)
    (hη : RingHom.ker η.toRingHom = IsLocalRing.maximalIdeal S)
    (hd : Function.Injective (IdentityDifferential.map R ε η f hf)) :
    RingHom.ker f.toRingHom = ⊥ := by
  letI : Algebra R S := f.toAlgebra
  letI : IsScalarTower K R S := IsScalarTower.of_algebraMap_eq (fun a => by
    change algebraMap K S a = f (algebraMap K R a)
    exact (f.commutes a).symm)
  letI : Algebra S K := η.toAlgebra
  letI : Algebra R K := ε.toAlgebra
  letI : IsScalarTower R S K := IsScalarTower.of_algebraMap_eq (fun r => by
    change ε r = η (f r)
    exact (DFunLike.congr_fun hf r).symm)
  let I := RingHom.ker (algebraMap R S)
  have hfg : I.FG := IsNoetherian.noetherian _
  letI : Module.Finite R I := Module.Finite.of_fg hfg
  have hi := (Algebra.FormallySmooth.iff_injective_cotangentComplexBaseChange
    (R := K) (S := S) R K hs hfg hη.ge).mp inferInstance
  have hz : KaehlerDifferential.cotangentComplexBaseChange K S R K = 0 := by
    apply LinearMap.ext
    intro x
    change KaehlerDifferential.cotangentComplexBaseChange K S R K x = 0
    induction x using TensorProduct.induction_on with
    | zero => exact map_zero _
    | add x y hx hy => simp only [map_add, hx, hy, add_zero]
    | tmul a r =>
      rw [KaehlerDifferential.cotangentComplexBaseChange_tmul]
      have hrd : IdentityDifferential.d R ε (r : R) = 0 := by
        apply hd
        rw [IdentityDifferential.map_d, map_zero]
        have hr : f r = 0 := r.property
        rw [hr]
        exact map_zero (IdentityDifferential.dLinear S η)
      change a • IdentityDifferential.d R ε (r : R) = 0
      rw [hrd, smul_zero]
  haveI : Subsingleton (K ⊗[R] I) := ⟨fun x y => hi (by rw [hz]; rfl)⟩
  haveI : Subsingleton I := subsingleton_of_point_tensor ε hε inferInstance
  change I = ⊥
  exact Submodule.subsingleton_iff_eq_bot.mp inferInstance

end LocalDensityMass.LocalIdentityKernel
