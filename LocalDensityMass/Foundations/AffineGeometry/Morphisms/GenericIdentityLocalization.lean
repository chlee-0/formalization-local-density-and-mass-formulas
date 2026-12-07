import LocalDensityMass.Invariants.ZeroDefectComparison

/-! Rational-identity local rings and their compatible comparisons.
No regular-local dimension, domain, or smoothness hypothesis is assumed. -/
noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.RationalIdentity
universe u
variable {K R S : Type u} [Field K] [CommRing R] [CommRing S]
  [Algebra K R] [Algebra K S]

/-- The rational identity is the kernel of the field-valued counit. -/
def pointIdeal (ε : R →ₐ[K] K) : Ideal R := RingHom.ker ε.toRingHom

instance pointIdeal_prime (ε : R →ₐ[K] K) : (pointIdeal ε).IsPrime :=
  RingHom.ker_isPrime ε.toRingHom

/-- The field-valued counit is surjective on base scalars. -/
theorem counit_surjective (ε : R →ₐ[K] K) : Function.Surjective ε :=
  fun a => ⟨algebraMap K R a, ε.commutes a⟩

theorem pointIdeal_maximal (ε : R →ₐ[K] K) : (pointIdeal ε).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective ε.toRingHom (counit_surjective ε)

/-- Localization at the same counit kernel, rather than a separately chosen point. -/
abbrev PointRing (ε : R →ₐ[K] K) := Localization.AtPrime (pointIdeal ε)

/-- Every permitted denominator has nonzero counit and hence a unit value. -/
theorem denominator_unit (ε : R →ₐ[K] K) (s : (pointIdeal ε).primeCompl) :
    IsUnit (ε s) := by
  apply isUnit_iff_ne_zero.mpr
  exact s.property

/-- The rational counit extends to its local ring. -/
def localCounit (ε : R →ₐ[K] K) : PointRing ε →ₐ[K] K :=
  IsLocalization.liftAlgHom (M := (pointIdeal ε).primeCompl)
    (f := ε) (denominator_unit ε)

@[simp] theorem localCounit_algebraMap (ε : R →ₐ[K] K) (r : R) :
    localCounit ε (algebraMap R (PointRing ε) r) = ε r :=
  IsLocalization.lift_eq _ _

/-- The local point's entire kernel is the maximal ideal. -/
theorem localCounit_kernel (ε : R →ₐ[K] K) :
    RingHom.ker (localCounit ε).toRingHom = IsLocalRing.maximalIdeal (PointRing ε) :=
  IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective
    (localCounit ε).toRingHom (counit_surjective (localCounit ε)))

variable (ε : R →ₐ[K] K) (η : S →ₐ[K] K) (f : R →ₐ[K] S)
  (hf : η.comp f = ε)

include hf in
/-- Compatibility identifies the entire preimage of the rational identity ideal. -/
theorem pointIdeal_comap : pointIdeal ε = (pointIdeal η).comap f.toRingHom := by
  ext r
  change ε r = 0 ↔ η (f r) = 0
  exact (congrArg (fun z : R →ₐ[K] K => z r = 0) hf).symm.to_iff

/-- The comparison extends to both rational-identity local rings. -/
def comparison : PointRing ε →ₐ[K] PointRing η :=
  { __ := Localization.localRingHom (pointIdeal ε) (pointIdeal η) f.toRingHom
      (pointIdeal_comap ε η f hf)
    commutes' := fun a => by
      change Localization.localRingHom (pointIdeal ε) (pointIdeal η) f.toRingHom
        (pointIdeal_comap ε η f hf) (algebraMap K (PointRing ε) a) = _
      rw [IsScalarTower.algebraMap_apply K R (PointRing ε),
        Localization.localRingHom_to_map]
      have ha : f.toRingHom (algebraMap K R a) = algebraMap K S a := f.commutes a
      rw [ha, ← IsScalarTower.algebraMap_apply K S (PointRing η)] }

@[simp] theorem comparison_algebraMap (r : R) :
    comparison ε η f hf (algebraMap R (PointRing ε) r) =
      algebraMap S (PointRing η) (f r) :=
  Localization.localRingHom_to_map _ _ _ (pointIdeal_comap ε η f hf) _

/-- Literal localized fractions retain numerators and denominators. -/
theorem comparison_mk' (r : R) (s : (pointIdeal ε).primeCompl) :
    comparison ε η f hf (IsLocalization.mk' (PointRing ε) r s) =
      IsLocalization.mk' (PointRing η) (f r)
        (⟨f s, by
          intro hz
          apply s.property
          change ε s = 0
          exact (DFunLike.congr_fun hf (s : R)).symm.trans hz⟩ : (pointIdeal η).primeCompl) := by
  exact Localization.localRingHom_mk' _ _ _ (pointIdeal_comap ε η f hf) _ _

/-- The local comparison retains the same rational counits on the entire algebra. -/
theorem comparison_point : (localCounit η).comp (comparison ε η f hf) = localCounit ε := by
  apply IsLocalization.algHom_ext (W := (pointIdeal ε).primeCompl)
  ext r
  change localCounit η (comparison ε η f hf (algebraMap R (PointRing ε) r)) =
    localCounit ε (algebraMap R (PointRing ε) r)
  rw [comparison_algebraMap, localCounit_algebraMap, localCounit_algebraMap]
  exact DFunLike.congr_fun hf r

/-- Surjectivity is derived by lifting both literal fraction coordinates. -/
theorem comparison_surjective (hs : Function.Surjective f) :
    Function.Surjective (comparison ε η f hf) := by
  intro z
  obtain ⟨t, s, rfl⟩ := IsLocalization.exists_mk'_eq (pointIdeal η).primeCompl z
  obtain ⟨r, hr⟩ := hs t
  obtain ⟨q, hq⟩ := hs s
  have hqp : q ∈ (pointIdeal ε).primeCompl := by
    intro hzero
    apply s.property
    change η s = 0
    rw [← hq]
    exact (DFunLike.congr_fun hf q).trans hzero
  refine ⟨IsLocalization.mk' (PointRing ε) r ⟨q, hqp⟩, ?_⟩
  rw [comparison_mk', hr]
  congr 1
  exact Subtype.ext hq


/-- Localization at the counit prime preserves its augmented cotangent. -/
def cotangentEquiv (ε : R →ₐ[K] K) :
    AffineEtaleReduction.IdentityDifferential.Module (PointRing ε) (localCounit ε) ≃ₗ[K]
      AffineEtaleReduction.IdentityDifferential.Module R ε :=
  AffineEtaleReduction.IdentityDifferential.etaleCotangentEquiv R ε (localCounit ε)
    (by ext r; exact localCounit_algebraMap ε r)

@[simp] theorem cotangentEquiv_d (ε : R →ₐ[K] K) (r : R) :
    cotangentEquiv ε (AffineEtaleReduction.IdentityDifferential.d (PointRing ε)
      (localCounit ε) (algebraMap R (PointRing ε) r)) =
      AffineEtaleReduction.IdentityDifferential.d R ε r :=
  AffineEtaleReduction.IdentityDifferential.etaleCotangentEquiv_d _ _ _ _ _

/-- Inverse transport retains all coordinate differentials. -/
theorem cotangentEquiv_symm_d (ε : R →ₐ[K] K) (r : R) :
    (cotangentEquiv ε).symm (AffineEtaleReduction.IdentityDifferential.d R ε r) =
      AffineEtaleReduction.IdentityDifferential.d (PointRing ε) (localCounit ε)
        (algebraMap R (PointRing ε) r) := by
  apply (cotangentEquiv ε).injective
  rw [LinearEquiv.apply_symm_apply, cotangentEquiv_d]

/-- The augmented differential of the local comparison. -/
def differential :=
  AffineEtaleReduction.IdentityDifferential.map (PointRing ε) (localCounit ε)
    (localCounit η) (comparison ε η f hf) (comparison_point ε η f hf)

/-- The entire local differential square is the map in localization coordinates. -/
theorem cotangent_square :
    (cotangentEquiv η).toLinearMap.comp
      ((differential ε η f hf).comp (cotangentEquiv ε).symm.toLinearMap) =
      AffineEtaleReduction.IdentityDifferential.map R ε η f hf := by
  apply AffineEtaleReduction.IdentityDifferential.linearMap_ext
  intro r
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, cotangentEquiv_symm_d,
    differential, AffineEtaleReduction.IdentityDifferential.map_d,
    comparison_algebraMap, cotangentEquiv_d]

/-- Identity-localized maps are conjugate by the cotangent equivalences. -/
theorem differential_eq :
    differential ε η f hf = (cotangentEquiv η).symm.toLinearMap.comp
      ((AffineEtaleReduction.IdentityDifferential.map R ε η f hf).comp
        (cotangentEquiv ε).toLinearMap) := by
  apply LinearMap.ext
  intro x
  apply (cotangentEquiv η).injective
  have h := LinearMap.congr_fun (cotangent_square ε η f hf) (cotangentEquiv ε x)
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply] using h

/-- Proved cotangent bijectivity gives bijectivity at the same local points. -/
theorem differential_bijective
    (hb : Function.Bijective (AffineEtaleReduction.IdentityDifferential.map R ε η f hf)) :
    Function.Bijective (differential ε η f hf) := by
  rw [differential_eq]
  exact (cotangentEquiv η).symm.bijective.comp (hb.comp (cotangentEquiv ε).bijective)

end LocalDensityMass.RationalIdentity

namespace LocalDensityMass.AffineEtaleReduction.IdentityDifferential
attribute [local instance] Algebra.TensorProduct.rightAlgebra
universe u
variable {A R : Type u} [CommRing A] [CommRing R] [Algebra A R]
variable (R) (ε : R →ₐ[A] A) (F : Type u) [CommRing F] [Algebra A F]

/-- The counit gives the base ring action on the new scalar ring. -/
def scalarCounitAlgebra : Algebra R F :=
  ((algebraMap A F).comp ε.toRingHom).toAlgebra

/-- Scalar change of the same augmented cotangent, with counit actions. -/
def scalarCotangentEquiv : F ⊗[A] Module R ε ≃ₗ[F]
    Module (F ⊗[A] R) (tensorCounit R ε F) := by
  letI : Algebra R A := ε.toAlgebra
  letI : Algebra R F := scalarCounitAlgebra R ε F
  letI : IsScalarTower R A F := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : IsScalarTower A R F := IsScalarTower.of_algebraMap_eq (fun a => by
    change algebraMap A F a = algebraMap A F (ε (algebraMap A R a))
    rw [ε.commutes]; rfl)
  exact (TensorProduct.AlgebraTensorModule.cancelBaseChange R A F F Ω[R⁄A]).trans
    (SpecialFiberConormal.differentialEquiv A F R F)

/-- Scalar change retains every integral coordinate differential. -/
theorem scalarCotangentEquiv_tmul_d (a : F) (r : R) :
    scalarCotangentEquiv R ε F (a ⊗ₜ[A] d R ε r) =
      a • d (F ⊗[A] R) (tensorCounit R ε F) ((1 : F) ⊗ₜ[A] r) := by
  letI : Algebra R A := ε.toAlgebra
  letI : Algebra R F := scalarCounitAlgebra R ε F
  letI : IsScalarTower R A F := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : IsScalarTower A R F := IsScalarTower.of_algebraMap_eq (fun b => by
    change algebraMap A F b = algebraMap A F (ε (algebraMap A R b))
    rw [ε.commutes]; rfl)
  letI : Algebra (F ⊗[A] R) F := (tensorCounit R ε F).toAlgebra
  change (SpecialFiberConormal.differentialEquiv A F R F)
      ((TensorProduct.AlgebraTensorModule.cancelBaseChange R A F F Ω[R⁄A])
        (a ⊗ₜ[A] (1 ⊗ₜ[R] KaehlerDifferential.D A R r))) = _
  have hcan := TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul
    R A F (m := a) (n := KaehlerDifferential.D A R r) (a := (1 : A))
  rw [one_smul] at hcan
  rw [hcan]
  have hdiff := SpecialFiberConormal.differentialEquiv_tmul_D A F R F a r
  rw [hdiff]
  change a ⊗ₜ[F ⊗[A] R] KaehlerDifferential.D F (F ⊗[A] R) (1 ⊗ₜ[A] r) =
    a • ((1 : F) ⊗ₜ[F ⊗[A] R] KaehlerDifferential.D F (F ⊗[A] R) (1 ⊗ₜ[A] r))
  rw [TensorProduct.smul_tmul']
  simp only [smul_eq_mul, mul_one]

end LocalDensityMass.AffineEtaleReduction.IdentityDifferential

namespace LocalDensityMass.AffineEtaleReduction.IdentityDifferential
attribute [local instance] Algebra.TensorProduct.rightAlgebra
universe u
variable {A R S : Type u} [CommRing A] [CommRing R] [CommRing S]
  [Algebra A R] [Algebra A S]
variable (R) (ε : R →ₐ[A] A) (F : Type u) [CommRing F] [Algebra A F]
variable (η : S →ₐ[A] A) (f : R →ₐ[A] S) (hf : η.comp f = ε)

/-- The scalar extension of a compatible algebra comparison. -/
def scalarComparison : F ⊗[A] R →ₐ[F] F ⊗[A] S :=
  Algebra.TensorProduct.map (AlgHom.id F F) f

@[simp] theorem scalarComparison_tmul (a : F) (r : R) :
    scalarComparison R F f (a ⊗ₜ[A] r) = a ⊗ₜ[A] f r := rfl

include hf in
/-- The entire scalar comparison preserves the tensor counits. -/
theorem scalarComparison_point :
    (tensorCounit S η F).comp (scalarComparison R F f) = tensorCounit R ε F := by
  apply AlgHom.ext
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a r =>
    simp only [AlgHom.comp_apply, scalarComparison_tmul, tensorCounit_tmul]
    exact congrArg (fun z : A => a * algebraMap A F z) (DFunLike.congr_fun hf r)

/-- Algebra surjectivity remains surjective on the same scalar comparison. -/
theorem scalarComparison_surjective (hs : Function.Surjective f) :
    Function.Surjective (scalarComparison R F f) := by
  exact LinearMap.lTensor_surjective F hs

/-- Scalar cotangent equivalences retain the entire comparison differential square. -/
theorem scalarCotangent_square :
    (map (F ⊗[A] R) (tensorCounit R ε F) (tensorCounit S η F)
      (scalarComparison R F f) (scalarComparison_point R ε F η f hf)).comp
      (scalarCotangentEquiv R ε F).toLinearMap =
      (scalarCotangentEquiv S η F).toLinearMap.comp ((map R ε η f hf).baseChange F) := by
  apply tensorLinearMap_ext R ε F
  intro r
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, scalarCotangentEquiv_tmul_d,
    one_smul, map_d, scalarComparison_tmul, LinearMap.baseChange_tmul]

/-- Scalar change preserves cotangent bijectivity, with no chosen coordinate map. -/
theorem scalarDifferential_bijective
    (hb : Function.Bijective (map R ε η f hf)) :
    Function.Bijective (map (F ⊗[A] R) (tensorCounit R ε F) (tensorCounit S η F)
      (scalarComparison R F f) (scalarComparison_point R ε F η f hf)) := by
  let e := (LinearEquiv.ofBijective (map R ε η f hf) hb).baseChange A F _ _
  have hm : e.toLinearMap = (map R ε η f hf).baseChange F := rfl
  have hh := scalarCotangent_square R ε F η f hf
  rw [← hm] at hh
  have hbcomp : Function.Bijective
      ((map (F ⊗[A] R) (tensorCounit R ε F) (tensorCounit S η F)
        (scalarComparison R F f) (scalarComparison_point R ε F η f hf)).comp
        (scalarCotangentEquiv R ε F).toLinearMap) := by
    rw [hh]
    exact (scalarCotangentEquiv S η F).bijective.comp e.bijective
  exact IdentityRelationQuotient.bijective_of_comp_equiv _ _ hbcomp

end LocalDensityMass.AffineEtaleReduction.IdentityDifferential
