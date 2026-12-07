import LocalDensityMass.Foundations.CotangentTheory.IdentityJacobianChart

/-! Cotangent comparisons at the extended chart augmentations.
These results concern the identity point. A comparison over the entire
contracted center is a separate obligation. -/
noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.AffineEtaleReduction.IdentityDifferential
universe u
variable {A : Type u} [CommRing A]
variable (R : Type u) [CommRing R] [Algebra A R] (ε : R →ₐ[A] A)
variable {S : Type u} [CommRing S] [Algebra A S]

/-- A surjective compatible algebra map gives a surjective point map. -/
theorem map_surjective (εS : S →ₐ[A] A) (f : R →ₐ[A] S)
    (hf : εS.comp f = ε) (hs : Function.Surjective f) :
    Function.Surjective (map R ε εS f hf) := by
  apply LinearMap.range_eq_top.mp
  apply top_unique
  rw [← span_range_d S εS]
  apply Submodule.span_le.mpr
  rintro _ ⟨s, rfl⟩
  obtain ⟨r, rfl⟩ := hs s
  exact ⟨d R ε r, map_d R ε εS f hf r⟩

variable [Algebra R S] [IsScalarTower A R S] [Algebra.FormallyEtale R S]
variable (εS : S →ₐ[A] A)
variable (hε : εS.comp (IsScalarTower.toAlgHom A R S) = ε)

/-- Formal étaleness preserves the same augmented cotangent module, with
the scalar tower derived from compatibility of the augmentations. -/
def etaleCotangentEquiv : Module S εS ≃ₗ[A] Module R ε := by
  letI : Algebra S A := εS.toAlgebra
  letI : Algebra R A := ε.toAlgebra
  letI : IsScalarTower R S A := IsScalarTower.of_algebraMap_eq' (by
    ext r
    exact (DFunLike.congr_fun hε r).symm)
  exact ((KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale A R S).symm.baseChange S A _ _).trans
    (TensorProduct.AlgebraTensorModule.cancelBaseChange R S A A Ω[R⁄A])

/-- The equivalence retains differentials of coordinates. -/
theorem etaleCotangentEquiv_d (r : R) :
    etaleCotangentEquiv R ε εS hε (d S εS (algebraMap R S r)) = d R ε r := by
  letI : Algebra S A := εS.toAlgebra
  letI : Algebra R A := ε.toAlgebra
  letI : IsScalarTower R S A := IsScalarTower.of_algebraMap_eq' (by
    ext r
    exact (DFunLike.congr_fun hε r).symm)
  change (TensorProduct.AlgebraTensorModule.cancelBaseChange R S A A Ω[R⁄A])
    ((1 : A) ⊗ₜ[S] (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale A R S).symm
      (KaehlerDifferential.D A S (algebraMap R S r))) = _
  rw [KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
    TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, one_smul]
  rfl


/-- The differential map of an étale comparison is the inverse of
the constructed cotangent equivalence, rather than a supplied certificate. -/
theorem etale_map_eq :
    map R ε εS (IsScalarTower.toAlgHom A R S) hε =
      (etaleCotangentEquiv R ε εS hε).symm.toLinearMap := by
  apply linearMap_ext R ε
  intro r
  apply (etaleCotangentEquiv R ε εS hε).injective
  rw [map_d, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
  exact etaleCotangentEquiv_d R ε εS hε r

theorem etale_map_bijective :
    Function.Bijective (map R ε εS (IsScalarTower.toAlgHom A R S) hε) := by
  rw [etale_map_eq R ε εS hε]
  exact (etaleCotangentEquiv R ε εS hε).symm.bijective
end LocalDensityMass.AffineEtaleReduction.IdentityDifferential

namespace LocalDensityMass.IdentityJacobianChart
open AffineEtaleReduction IdentityPresentationJacobian IdentityJacobianMinor
universe u
variable {A : Type u} [CommRing A] {B : Type u} [CommRing B] [Algebra A B]
variable [IsNoetherianRing A] {N s : ℕ} (H : Algebra.Generators A B (Fin N))
  (b : Fin s ↪ Fin (equations H).1) (c : Fin s ↪ Fin N)
  (ε : B →ₐ[A] A) (hε : IsUnit (ε (quotientMap H b (minorImage H b c))))

/-- The same localized smooth-chart comparison is surjective on identity
differentials before any residue extension or rank argument. -/
theorem comparisonDifferential_surjective :
    Function.Surjective (comparisonDifferential H b c ε hε) :=
  IdentityDifferential.map_surjective _ _ _ _ rfl (comparison_surjective H b c)

/-- Localizing the algebra at its counit-unit minor preserves its
augmented differential module. The open need not be a group. -/
def originalCotangentEquiv :
    IdentityDifferential.Module (Initial H b c) (localizedAugmentation H b c ε hε) ≃ₗ[A]
      IdentityDifferential.Module B ε := by
  letI : Algebra.FormallyEtale B (Initial H b c) :=
    Algebra.FormallyEtale.of_isLocalization (Submonoid.powers (quotientMap H b (minorImage H b c)))
  exact IdentityDifferential.etaleCotangentEquiv B ε (localizedAugmentation H b c ε hε)
    (by ext x; exact localizedAugmentation_apply H b c ε hε x)

@[simp] theorem originalCotangentEquiv_d (x : B) :
    originalCotangentEquiv H b c ε hε
      (IdentityDifferential.d (Initial H b c) (localizedAugmentation H b c ε hε)
        (algebraMap B (Initial H b c) x)) = IdentityDifferential.d B ε x := by
  exact IdentityDifferential.etaleCotangentEquiv_d B ε _ _ x

/-- The chart differential followed by the derived localization
identification, with the augmentation as target. -/
def chartDifferential :
    IdentityDifferential.Module (Ambient H b c)
        ((localizedAugmentation H b c ε hε).comp (comparison H b c)) →ₗ[A]
      IdentityDifferential.Module B ε :=
  (originalCotangentEquiv H b c ε hε).toLinearMap ∘ₗ comparisonDifferential H b c ε hε

theorem chartDifferential_surjective : Function.Surjective (chartDifferential H b c ε hε) :=
  (originalCotangentEquiv H b c ε hε).surjective.comp
    (comparisonDifferential_surjective H b c ε hε)

@[simp] theorem chartDifferential_d (f : H.Ring) :
    chartDifferential H b c ε hε
      (IdentityDifferential.d (Ambient H b c)
        ((localizedAugmentation H b c ε hε).comp (comparison H b c))
        (algebraMap (Quotient H b) (Ambient H b c) (Ideal.Quotient.mk _ f))) =
      IdentityDifferential.d B ε (MvPolynomial.aeval H.val f) := by
  rw [chartDifferential, LinearMap.comp_apply, comparisonDifferential_d]
  exact originalCotangentEquiv_d H b c ε hε (MvPolynomial.aeval H.val f)

variable (k : Type u) [Field k] [Algebra A k]

/-- The complementary coordinate basis computes the ambient identity
dimension, including empty selections and the zero-dimensional case. -/
theorem ambient_identity_finrank :
    Module.finrank k (k ⊗[A] IdentityDifferential.Module (Ambient H b c)
      ((localizedAugmentation H b c ε hε).comp (comparison H b c))) = N - s := by
  classical
  letI : Algebra (Ambient H b c) A :=
    ((localizedAugmentation H b c ε hε).comp (comparison H b c)).toAlgebra
  let β : Module.Basis
      ((Set.range (ambientPresentation H b c).map)ᶜ : Set (Unit ⊕ Fin N)) A
      (IdentityDifferential.Module (Ambient H b c)
        ((localizedAugmentation H b c ε hε).comp (comparison H b c))) :=
    (ambientDifferentialBasis H b c).baseChange A
  let γ : Module.Basis
      ((Set.range (ambientPresentation H b c).map)ᶜ : Set (Unit ⊕ Fin N)) k
      (k ⊗[A] IdentityDifferential.Module (Ambient H b c)
        ((localizedAugmentation H b c ε hε).comp (comparison H b c))) :=
    β.baseChange k
  have hd := Module.finrank_eq_card_basis γ
  simpa only [Fintype.card_compl_set, Set.card_range_of_injective (ambientPresentation H b c).map_inj,
    Fintype.card_sum, Fintype.card_unit, Fintype.card_fin, Nat.add_sub_add_left] using hd

variable [Algebra.FiniteType A B]

/-- The real chart map becomes bijective at the residue identity when the
selected equation count is the identity rank defect. Stages
derive this equality from the Jacobian rows. -/
theorem residue_chartDifferential_bijective
    (hr : s + Module.finrank k (k ⊗[A] IdentityDifferential.Module B ε) = N) :
    Function.Bijective ((chartDifferential H b c ε hε).baseChange k) := by
  letI : Algebra.IsStandardSmooth A (Ambient H b c) := ambient_standardSmooth H b c
  have hs := LinearMap.lTensor_surjective k (chartDifferential_surjective H b c ε hε)
  have hd : Module.finrank k (k ⊗[A] IdentityDifferential.Module (Ambient H b c)
      ((localizedAugmentation H b c ε hε).comp (comparison H b c))) =
      Module.finrank k (k ⊗[A] IdentityDifferential.Module B ε) := by
    rw [ambient_identity_finrank H b c ε hε k, ← hr, Nat.add_sub_cancel_left]
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mpr hs, hs⟩

/-- The same comparison into the localized chart is itself an
isomorphism at the residue identity, before transporting its target back to R. -/
theorem residue_comparisonDifferential_bijective
    (hr : s + Module.finrank k (k ⊗[A] IdentityDifferential.Module B ε) = N) :
    Function.Bijective ((comparisonDifferential H b c ε hε).baseChange k) := by
  have he : Function.Bijective
      ((originalCotangentEquiv H b c ε hε).toLinearMap.baseChange k) := by
    change Function.Bijective ((originalCotangentEquiv H b c ε hε).baseChange A k _ _)
    exact ((originalCotangentEquiv H b c ε hε).baseChange A k _ _).bijective
  apply (Function.Bijective.of_comp_iff' he _).mp
  have h := residue_chartDifferential_bijective H b c ε hε k hr
  simpa only [chartDifferential, LinearMap.baseChange_comp, LinearMap.coe_comp,
    LinearEquiv.coe_baseChange] using h

end LocalDensityMass.IdentityJacobianChart

namespace LocalDensityMass.BasedLattice
open AffineEtaleReduction IdentityPresentationJacobian IdentityJacobianMinor IdentityJacobianChart
universe u
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F] [Field κ] [Fintype κ] [CharP κ 2]
variable {n : ℕ}
attribute [local instance] CategoryTheory.Over.cartesianMonoidalCategory

/-- Every stage derives a smooth ambient chart whose comparison induces an isomorphism on residue identity differentials.
This assertion is at identity, not over the full contracted center. -/
theorem geometricDilatationStage_identityJacobian_cotangent
    (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ) :
    letI : Algebra A κ := D.reduction.toAlgebra
    let B := L.geometricDilatationStage D m
    let G := (SmoothCenterPresentation.finiteGenerators A B.carrier).2
    ∃ (r : ℕ) (a : Fin r ↪ Fin (equations G).1)
      (c : Fin r ↪ Fin (SmoothCenterPresentation.finiteGenerators A B.carrier).1)
      (hε : IsUnit (counit (A := A) B.carrier (quotientMap G a (minorImage G a c)))),
      Algebra.Smooth A (Ambient G a c) ∧
      Function.Bijective ((chartDifferential G a c (counit (A := A) B.carrier) hε).baseChange κ) ∧
      Function.Bijective ((comparisonDifferential G a c (counit (A := A) B.carrier) hε).baseChange κ) := by
  letI : Algebra A κ := D.reduction.toAlgebra
  let B := L.geometricDilatationStage D m
  let G := (SmoothCenterPresentation.finiteGenerators A B.carrier).2
  obtain ⟨r, a, c, _, _, hu, hr⟩ := L.geometricDilatationStage_identityJacobian_unitMinor D m
  exact ⟨r, a, c, hu, ambient_smooth G a c,
    residue_chartDifferential_bijective G a c (counit (A := A) B.carrier) hu κ hr,
    residue_comparisonDifferential_bijective G a c (counit (A := A) B.carrier) hu κ hr⟩
end LocalDensityMass.BasedLattice
