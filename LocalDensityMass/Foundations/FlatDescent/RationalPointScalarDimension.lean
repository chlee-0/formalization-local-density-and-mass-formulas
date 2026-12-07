import LocalDensityMass.Foundations.AffineGeometry.Morphisms.GroupGammaUnitDimension
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.RingTheory.KrullDimension.Field

/-! Scalar extension of a rational counit preserves its local dimension.
The whole extended counit ideal is retained, without taking a radical. This is
a dimension comparison for the whole finite-type group at its rational unit. -/
noncomputable section
open scoped TensorProduct

namespace LocalDensityMass.RationalPointScalarDimension
open AffineEtaleReduction
universe u
variable {k R E : Type u} [Field k] [CommRing R] [Algebra k R]
  [Field E] [Algebra k E]
variable (ε : R →ₐ[k] k)

/-- The counit quotient, with its coefficient map. -/
def counitQuotientEquiv : (R ⧸ RationalIdentity.pointIdeal ε) ≃ₐ[k] k :=
  Ideal.quotientKerAlgEquivOfSurjective (RationalIdentity.counit_surjective ε)

/-- The whole scalar-extended quotient is the receiving field. -/
def tensorQuotientEquiv :
    ((E ⊗[k] R) ⧸ (RationalIdentity.pointIdeal ε).map
      (Algebra.TensorProduct.includeRight : R →ₐ[k] E ⊗[k] R).toRingHom) ≃ₐ[E] E :=
  (Algebra.TensorProduct.tensorQuotientEquiv (R := k) E R E
    (RationalIdentity.pointIdeal ε)).symm.trans
    ((Algebra.TensorProduct.congr (AlgEquiv.refl : E ≃ₐ[E] E)
      (counitQuotientEquiv ε)).trans (Algebra.TensorProduct.rid k E E))

/-- All scalar and coordinate values of the quotient comparison. -/
theorem tensorQuotientEquiv_tmul (a : E) (r : R) :
    tensorQuotientEquiv (E := E) ε
      (Ideal.Quotient.mk _ (a ⊗ₜ[k] r)) = a * algebraMap k E (ε r) := by
  change (Algebra.TensorProduct.rid k E E)
    ((Algebra.TensorProduct.congr (AlgEquiv.refl : E ≃ₐ[E] E) (counitQuotientEquiv ε))
      ((Algebra.TensorProduct.tensorQuotientEquiv (R := k) E R E
        (RationalIdentity.pointIdeal ε)).symm (Ideal.Quotient.mk _ (a ⊗ₜ[k] r)))) = _
  rw [Algebra.TensorProduct.tensorQuotientEquiv_symm_apply_tmul,
    Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul]
  change (Algebra.TensorProduct.rid k E E) (a ⊗ₜ[k] ε r) = _
  rw [Algebra.TensorProduct.rid_tmul, Algebra.smul_def, mul_comm]

/-- The entire quotient evaluation is the same scalar counit. -/
theorem tensorQuotientEquiv_comp :
    (tensorQuotientEquiv (E := E) ε).toAlgHom.comp (Ideal.Quotient.mkₐ E _) =
      IdentityDifferential.tensorCounit R ε E := by
  apply AlgHom.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a r => exact tensorQuotientEquiv_tmul ε a r

/-- Exact scalar extension of the full counit kernel, including nilpotents. -/
theorem tensorCounit_kernel :
    RationalIdentity.pointIdeal (IdentityDifferential.tensorCounit R ε E) =
      (RationalIdentity.pointIdeal ε).map
        (Algebra.TensorProduct.includeRight : R →ₐ[k] E ⊗[k] R).toRingHom := by
  ext z
  change IdentityDifferential.tensorCounit R ε E z = 0 ↔ z ∈ _
  have h := congrArg (fun f : E ⊗[k] R →ₐ[E] E => f z)
    (tensorQuotientEquiv_comp (E := E) ε)
  change tensorQuotientEquiv ε (Ideal.Quotient.mk _ z) = _ at h
  rw [← h, ← map_zero (tensorQuotientEquiv (E := E) ε)]
  exact (tensorQuotientEquiv (E := E) ε).injective.eq_iff.trans
    Ideal.Quotient.eq_zero_iff_mem

/-- The rational counit prime is the exact preimage after extension. -/
theorem tensorCounit_comap : RationalIdentity.pointIdeal ε =
    (RationalIdentity.pointIdeal (IdentityDifferential.tensorCounit R ε E)).comap
      (Algebra.TensorProduct.includeRight : R →ₐ[k] E ⊗[k] R).toRingHom := by
  ext r
  change ε r = 0 ↔ IdentityDifferential.tensorCounit R ε E (1 ⊗ₜ[k] r) = 0
  rw [IdentityDifferential.tensorCounit_tmul, one_mul]
  simpa only [map_zero] using ((algebraMap k E).injective.eq_iff (a := ε r) (b := 0)).symm

/-- The ring map between the two rational counit localizations. -/
def localMap : RationalIdentity.PointRing ε →+*
    RationalIdentity.PointRing (IdentityDifferential.tensorCounit R ε E) :=
  Localization.localRingHom _ _
    (Algebra.TensorProduct.includeRight : R →ₐ[k] E ⊗[k] R).toRingHom
    (tensorCounit_comap (E := E) ε)

instance localMap_isLocalHom : IsLocalHom (localMap (E := E) ε) :=
  Localization.isLocalHom_localRingHom _ _ _ _

/-- The local map retains every numerator. -/
theorem localMap_algebraMap (r : R) :
    localMap (E := E) ε (algebraMap R _ r) =
      algebraMap (E ⊗[k] R) _ (1 ⊗ₜ[k] r) :=
  Localization.localRingHom_to_map _ _ _ _ r

/-- Both local counits commute on the entire localized ring, with the
receiving-field map on the coefficients. -/
theorem localMap_counit :
    (RationalIdentity.localCounit (IdentityDifferential.tensorCounit R ε E)).toRingHom.comp
      (localMap (E := E) ε) =
      (algebraMap k E).comp (RationalIdentity.localCounit ε).toRingHom := by
  apply IsLocalization.ringHom_ext (RationalIdentity.pointIdeal ε).primeCompl
  ext r
  change RationalIdentity.localCounit _ (localMap ε (algebraMap R _ r)) =
    algebraMap k E (RationalIdentity.localCounit ε (algebraMap R _ r))
  rw [localMap_algebraMap, RationalIdentity.localCounit_algebraMap,
    RationalIdentity.localCounit_algebraMap, IdentityDifferential.tensorCounit_tmul, one_mul]

/-- The same numerator and denominator survive the localization map. -/
theorem localMap_mk (r : R) (s : (RationalIdentity.pointIdeal ε).primeCompl) :
    localMap (E := E) ε (IsLocalization.mk' (RationalIdentity.PointRing ε) r s) =
      IsLocalization.mk' (RationalIdentity.PointRing (IdentityDifferential.tensorCounit R ε E))
        (1 ⊗ₜ[k] r)
        (⟨1 ⊗ₜ[k] (s : R), by
          intro hz
          apply s.property
          change ε s = 0
          apply (algebraMap k E).injective
          change IdentityDifferential.tensorCounit R ε E (1 ⊗ₜ[k] (s : R)) = 0 at hz
          simpa only [IdentityDifferential.tensorCounit_tmul, one_mul, map_zero] using hz⟩ :
          (RationalIdentity.pointIdeal (IdentityDifferential.tensorCounit R ε E)).primeCompl) :=
  Localization.localRingHom_mk' _ _ _ (tensorCounit_comap (E := E) ε) _ _

/-- In this rational scalar-extension fibre the extended maximal ideal is the
entire new maximal ideal. This is not asserted for an arbitrary group map. -/
theorem localMap_maximalIdeal :
    (IsLocalRing.maximalIdeal (RationalIdentity.PointRing ε)).map
      (localMap (E := E) ε) =
      IsLocalRing.maximalIdeal
        (RationalIdentity.PointRing (IdentityDifferential.tensorCounit R ε E)) := by
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (RationalIdentity.pointIdeal ε)
    (RationalIdentity.PointRing ε), Ideal.map_map]
  have hc : (localMap (E := E) ε).comp (algebraMap R _) =
      (algebraMap (E ⊗[k] R) _).comp
        (Algebra.TensorProduct.includeRight : R →ₐ[k] E ⊗[k] R).toRingHom := by
    ext r
    exact localMap_algebraMap ε r
  rw [hc, ← Ideal.map_map, ← tensorCounit_kernel ε]
  exact IsLocalization.AtPrime.map_eq_maximalIdeal _ _

/-- The right-factor scalar inclusion is flat. The proof uses the
library tensor-map flatness theorem and the left-identity equivalence. -/
theorem includeRight_flat :
    (Algebra.TensorProduct.includeRight : R →ₐ[k] E ⊗[k] R).toRingHom.Flat := by
  have hf : (Algebra.ofId k E).toRingHom.Flat := by
    change (algebraMap k E).Flat
    exact RingHom.flat_algebraMap_iff.mpr inferInstance
  have hg := RingHom.Flat.tensorProductMap (R := k) (S := k)
    (f := Algebra.ofId k E) (g := AlgHom.id k R) hf (RingHom.Flat.id R)
  have hl : (Algebra.TensorProduct.lid k R).symm.toRingHom.Flat :=
    RingHom.Flat.of_bijective (Algebra.TensorProduct.lid k R).symm.bijective
  have h := hl.comp hg
  have he : (Algebra.TensorProduct.map (Algebra.ofId k E) (AlgHom.id k R)).toRingHom.comp
      (Algebra.TensorProduct.lid k R).symm.toRingHom =
      (Algebra.TensorProduct.includeRight : R →ₐ[k] E ⊗[k] R).toRingHom := by
    ext r
    change algebraMap k E 1 ⊗ₜ[k] r = 1 ⊗ₜ[k] r
    rw [map_one]
  rw [he] at h
  exact h

/-- Field scalar extension, then point localization, is flat. -/
theorem localMap_flat : (localMap (E := E) ε).Flat :=
  (includeRight_flat (k := k) (R := R) (E := E)).localRingHom _ _
    (tensorCounit_comap (E := E) ε)

/-- Rational-point local dimension is unchanged by ANY receiving field extension.
Finite type derives both Noetherian inputs; no dimension or smoothness premise. -/
theorem localKrullDim [Algebra.FiniteType k R] :
    ringKrullDim (RationalIdentity.PointRing (IdentityDifferential.tensorCounit R ε E)) =
      ringKrullDim (RationalIdentity.PointRing ε) := by
  letI : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing k R
  letI : IsNoetherianRing (E ⊗[k] R) := Algebra.FiniteType.isNoetherianRing E _
  have h := FlatLocalDimension.dimension_add (localMap (E := E) ε) (localMap_flat ε)
  rw [localMap_maximalIdeal] at h
  letI := Ideal.Quotient.field (IsLocalRing.maximalIdeal
    (RationalIdentity.PointRing (IdentityDifferential.tensorCounit R ε E)))
  simpa only [ringKrullDim_eq_zero_of_field, add_zero] using h
end LocalDensityMass.RationalPointScalarDimension
