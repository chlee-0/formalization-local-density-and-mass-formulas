import LocalDensityMass.Foundations.Unipotence.NilpotentAugmentationDualQuotient
import LocalDensityMass.Foundations.FiniteGroups.FiniteArtinianLocalFactors

/-! Use the local residue map and its K-equivalence.
No supplied quotient,derivation,cotangent functional or field certificate. -/
noncomputable section
namespace LocalDensityMass.LocalArtinianDualQuotient
universe u
variable {K R : Type u} [Field K] [CommRing R] [Algebra K R] [IsLocalRing R]
  (e : IsLocalRing.ResidueField R ≃ₐ[K] K)

def augmentation : R →ₐ[K] K :=
  e.toAlgHom.comp (IsScalarTower.toAlgHom K R (IsLocalRing.ResidueField R))

theorem augmentation_ker : RingHom.ker (augmentation e).toRingHom = IsLocalRing.maximalIdeal R := by
  ext x
  change e (IsLocalRing.residue R x)=0 ↔ x ∈ IsLocalRing.maximalIdeal R
  constructor
  · intro h
    exact (IsLocalRing.residue_eq_zero_iff x).mp
      (e.injective (h.trans e.map_zero.symm))
  · intro h
    rw [(IsLocalRing.residue_eq_zero_iff x).mpr h,map_zero]

theorem augmentation_surjective : Function.Surjective (augmentation e) :=
  e.surjective.comp IsLocalRing.residue_surjective

/-- A nonfield local factor produces the dual-number quotient. -/
theorem exists_quotient (hn : IsNilpotent (IsLocalRing.maximalIdeal R)) (hR : ¬ IsField R) :
    ∃ f : R →ₐ[K] TrivSqZeroExt K K, Function.Surjective f ∧
      ∀ x, (f x).fst=augmentation e x := by
  apply NilpotentAugmentationDualQuotient.exists_quotient (augmentation e)
  · rwa [augmentation_ker]
  · rw [augmentation_ker]
    intro h
    exact hR (IsLocalRing.isField_iff_maximalIdeal_eq.mpr h)

include e in
/-- The no-quotient obstruction forces the same local ring to be K. -/
theorem equiv_of_no_quotient (hn : IsNilpotent (IsLocalRing.maximalIdeal R))
    (hno : ∀ f : R →ₐ[K] TrivSqZeroExt K K, ¬ Function.Surjective f) :
    Nonempty (R ≃ₐ[K] K) := by
  have hk : RingHom.ker (augmentation e).toRingHom = ⊥ := by
    by_contra hk
    obtain ⟨f,hf,_⟩ := NilpotentAugmentationDualQuotient.exists_quotient (augmentation e)
      (by rwa [augmentation_ker]) hk
    exact hno f hf
  exact ⟨AlgEquiv.ofBijective (augmentation e)
    ⟨(RingHom.injective_iff_ker_eq_bot _).mpr hk,augmentation_surjective e⟩⟩
end LocalDensityMass.LocalArtinianDualQuotient

namespace LocalDensityMass.FiniteArtinianLocalFields
universe u
variable {K R : Type u} [Field K] [CommRing R] [Algebra K R]

/-- Transparent statement that every maximal localization is the base field. -/
def localFields : Prop :=
  ∀ p : MaximalSpectrum R, Nonempty (Localization.AtPrime p.asIdeal ≃ₐ[K] K)

/-- Apply quotient production to the entire local-factor conclusion. -/
theorem of_localFactors (h : FiniteArtinianLocalFactors.localFactors (K := K) (R := R)) :
    localFields (K := K) (R := R) := by
  intro p
  obtain ⟨_,_,_,hn,⟨e⟩,hno⟩ := h p
  exact LocalArtinianDualQuotient.equiv_of_no_quotient e hn hno
end LocalDensityMass.FiniteArtinianLocalFields
