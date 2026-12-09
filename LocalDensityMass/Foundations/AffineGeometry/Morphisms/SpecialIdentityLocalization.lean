import LocalDensityMass.Foundations.AffineGeometry.Morphisms.GenericIdentityLocalization

/-! Special-identity local rings at the preimage of the local base maximal
ideal. All counits and comparison maps are literal. No smoothness is assumed. -/
noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.SpecialIdentity
universe u
variable {K R S : Type u} [CommRing K] [IsLocalRing K] [CommRing R] [CommRing S]
  [Algebra K R] [Algebra K S]

/-- The special identity is the preimage of the base maximal ideal under the counit. -/
def pointIdeal (ε : R →ₐ[K] K) : Ideal R :=
  (IsLocalRing.maximalIdeal K).comap ε.toRingHom

instance pointIdeal_prime (ε : R →ₐ[K] K) : (pointIdeal ε).IsPrime :=
  Ideal.comap_isPrime ε.toRingHom _

omit [IsLocalRing K] in
/-- The base-valued counit is surjective on base scalars. -/
theorem counit_surjective (ε : R →ₐ[K] K) : Function.Surjective ε :=
  fun a => ⟨algebraMap K R a, ε.commutes a⟩

theorem pointIdeal_maximal (ε : R →ₐ[K] K) : (pointIdeal ε).IsMaximal :=
  Ideal.comap_isMaximal_of_surjective ε.toRingHom (counit_surjective ε)

/-- Localization at the same counit maximal-ideal preimage, rather than a separately chosen point. -/
abbrev PointRing (ε : R →ₐ[K] K) := Localization.AtPrime (pointIdeal ε)

/-- Every permitted denominator has unit counit and hence a unit value. -/
theorem denominator_unit (ε : R →ₐ[K] K) (s : (pointIdeal ε).primeCompl) :
    IsUnit (ε s) := by
  have hs : ε (s : R) ∉ IsLocalRing.maximalIdeal K := s.property
  exact not_not.mp (by
    simpa only [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] using hs)

/-- The special counit extends to its local ring. -/
def localCounit (ε : R →ₐ[K] K) : PointRing ε →ₐ[K] K :=
  IsLocalization.liftAlgHom (M := (pointIdeal ε).primeCompl)
    (f := ε) (denominator_unit ε)

@[simp] theorem localCounit_algebraMap (ε : R →ₐ[K] K) (r : R) :
    localCounit ε (algebraMap R (PointRing ε) r) = ε r :=
  IsLocalization.lift_eq _ _

/-- The entire maximal-ideal preimage is the special local maximal ideal. -/
theorem localCounit_maximal (ε : R →ₐ[K] K) :
    (IsLocalRing.maximalIdeal K).comap (localCounit ε).toRingHom =
      IsLocalRing.maximalIdeal (PointRing ε) :=
  IsLocalRing.eq_maximalIdeal (Ideal.comap_isMaximal_of_surjective
    (localCounit ε).toRingHom (counit_surjective (localCounit ε)))

variable (ε : R →ₐ[K] K) (η : S →ₐ[K] K) (f : R →ₐ[K] S)
  (hf : η.comp f = ε)

include hf in
/-- Compatibility identifies the entire preimage of the special identity ideal. -/
theorem pointIdeal_comap : pointIdeal ε = (pointIdeal η).comap f.toRingHom := by
  ext r
  change ε r ∈ IsLocalRing.maximalIdeal K ↔ η (f r) ∈ IsLocalRing.maximalIdeal K
  exact (congrArg (fun z : R →ₐ[K] K => z r ∈ IsLocalRing.maximalIdeal K) hf).symm.to_iff

/-- The comparison extends to both special-identity local rings. -/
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
          change ε s ∈ IsLocalRing.maximalIdeal K
          rw [← DFunLike.congr_fun hf (s : R)]
          exact hz⟩ : (pointIdeal η).primeCompl) := by
  exact Localization.localRingHom_mk' _ _ _ (pointIdeal_comap ε η f hf) _ _

/-- The local comparison retains the same special counits on the entire algebra. -/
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
    change η s ∈ IsLocalRing.maximalIdeal K
    rw [← hq]
    exact (DFunLike.congr_fun hf q) ▸ hzero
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

end LocalDensityMass.SpecialIdentity

namespace LocalDensityMass.SpecialIdentity
open AffineEtaleReduction
universe u
variable {A R S F : Type u} [CommRing A] [IsLocalRing A] [CommRing R] [CommRing S]
  [Algebra A R] [Algebra A S] [Field F] [Algebra A F]
variable (ε : R →ₐ[A] A) (F)

abbrev GenericPoint := RationalIdentity.PointRing (IdentityDifferential.tensorCounit R ε F)

/-- Integral coefficients in the generic rational-identity local ring. -/
def genericCoefficients : R →ₐ[A] GenericPoint F ε :=
  (IsScalarTower.toAlgHom A (F ⊗[A] R) (GenericPoint F ε)).comp
    Algebra.TensorProduct.includeRight

omit [IsLocalRing A] in
@[simp] theorem genericCoefficients_apply (r : R) :
    genericCoefficients F ε r = algebraMap (F ⊗[A] R) (GenericPoint F ε) (1 ⊗ₜ[A] r) := rfl

/-- A unit integral counit stays nonzero at the generic point, hence its coefficient becomes a unit in the generic local algebra. -/
theorem generic_denominator_unit (s : (pointIdeal ε).primeCompl) :
    IsUnit (genericCoefficients F ε s) := by
  apply (IsLocalization.AtPrime.isUnit_to_map_iff (GenericPoint F ε)
    (RationalIdentity.pointIdeal (IdentityDifferential.tensorCounit R ε F)) _).mpr
  change IdentityDifferential.tensorCounit R ε F (1 ⊗ₜ[A] (s : R)) ≠ 0
  rw [IdentityDifferential.tensorCounit_tmul, one_mul]
  exact (denominator_unit ε s).map (algebraMap A F) |>.ne_zero

/-- The special identity maps to the generic rational identity by lifting
its unit-counit denominators. -/
def toGeneric : PointRing ε →ₐ[A] GenericPoint F ε :=
  IsLocalization.liftAlgHom (M := (pointIdeal ε).primeCompl)
    (f := genericCoefficients F ε) (generic_denominator_unit F ε)

@[simp] theorem toGeneric_algebraMap (r : R) :
    toGeneric F ε (algebraMap R (PointRing ε) r) = genericCoefficients F ε r :=
  IsLocalization.lift_eq _ _

/-- The entire generic point value is the fraction image of the same integral counit. -/
theorem toGeneric_point :
    ((RationalIdentity.localCounit (IdentityDifferential.tensorCounit R ε F)).restrictScalars A).comp
      (toGeneric F ε) = (IsScalarTower.toAlgHom A A F).comp (localCounit ε) := by
  apply IsLocalization.algHom_ext (W := (pointIdeal ε).primeCompl)
  ext r
  change RationalIdentity.localCounit _ (toGeneric F ε (algebraMap R (PointRing ε) r)) =
    algebraMap A F (localCounit ε (algebraMap R (PointRing ε) r))
  rw [toGeneric_algebraMap, genericCoefficients_apply, RationalIdentity.localCounit_algebraMap,
    IdentityDifferential.tensorCounit_tmul, one_mul, localCounit_algebraMap]

variable (η : S →ₐ[A] A) (f : R →ₐ[A] S) (hf : η.comp f = ε)

/-- The literal generic local comparison associated to the integral point square. -/
def genericComparison : GenericPoint F ε →ₐ[F] GenericPoint F η :=
  RationalIdentity.comparison (IdentityDifferential.tensorCounit R ε F)
    (IdentityDifferential.tensorCounit S η F)
    (IdentityDifferential.scalarComparison R F f)
    (IdentityDifferential.scalarComparison_point R ε F η f hf)

/-- The entire special/generic comparison square preserves coefficients. -/
theorem toGeneric_square :
    (toGeneric F η).comp (comparison ε η f hf) =
      ((RationalIdentity.comparison (IdentityDifferential.tensorCounit R ε F)
        (IdentityDifferential.tensorCounit S η F)
        (IdentityDifferential.scalarComparison R F f)
        (IdentityDifferential.scalarComparison_point R ε F η f hf)).restrictScalars A).comp
          (toGeneric F ε) := by
  apply IsLocalization.algHom_ext (W := (pointIdeal ε).primeCompl)
  ext r
  change toGeneric F η (comparison ε η f hf (algebraMap R (PointRing ε) r)) =
    genericComparison F ε η f hf (toGeneric F ε (algebraMap R (PointRing ε) r))
  rw [comparison_algebraMap, toGeneric_algebraMap, toGeneric_algebraMap,
    genericCoefficients_apply, genericCoefficients_apply,
    genericComparison, RationalIdentity.comparison_algebraMap]
  rfl

/-- Generic injectivity annihilates the image of every special comparison kernel element. -/
theorem kernel_toGeneric_zero
    (hi : Function.Injective (RationalIdentity.comparison
      (IdentityDifferential.tensorCounit R ε F) (IdentityDifferential.tensorCounit S η F)
      (IdentityDifferential.scalarComparison R F f)
      (IdentityDifferential.scalarComparison_point R ε F η f hf)))
    (z : PointRing ε) (hz : comparison ε η f hf z = 0) : toGeneric F ε z = 0 := by
  apply hi
  have h := DFunLike.congr_fun (toGeneric_square F ε η f hf) z
  change toGeneric F η (comparison ε η f hf z) = genericComparison F ε η f hf (toGeneric F ε z) at h
  rw [hz, map_zero] at h
  exact h.symm.trans (map_zero _).symm

/-- Reflecting the established generic kernel zero requires injectivity
of the special-to-generic map. This hypothesis is not derived from smoothness here. -/
theorem comparison_injective_of_toGeneric
    (hi : Function.Injective (RationalIdentity.comparison
      (IdentityDifferential.tensorCounit R ε F) (IdentityDifferential.tensorCounit S η F)
      (IdentityDifferential.scalarComparison R F f)
      (IdentityDifferential.scalarComparison_point R ε F η f hf)))
    (hj : Function.Injective (toGeneric F ε)) : Function.Injective (comparison ε η f hf) := by
  intro x y hxy
  apply hj
  apply hi
  have hx := DFunLike.congr_fun (toGeneric_square F ε η f hf) x
  have hy := DFunLike.congr_fun (toGeneric_square F ε η f hf) y
  exact hx.symm.trans ((congrArg (toGeneric F η) hxy).trans hy)

end LocalDensityMass.SpecialIdentity
