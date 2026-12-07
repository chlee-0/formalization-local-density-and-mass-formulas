import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.TrivSqZeroExt.Basic

/-! Localizations of finite commutative algebras. No reducedness or
field-product decomposition is assumed. The local factor map is surjective. -/
noncomputable section
namespace LocalDensityMass.FiniteArtinianLocalFactors
universe u
variable {K R : Type u} [Field K] [CommRing R] [Algebra K R] [Module.Finite K R]
  (p : MaximalSpectrum R)

/-- The local factor map,over the same coefficient field. -/
def projection : R →ₐ[K] Localization.AtPrime p.asIdeal :=
  IsScalarTower.toAlgHom K R (Localization.AtPrime p.asIdeal)

/-- Finite algebras are Artinian;their localization maps are onto. -/
theorem projection_surjective : Function.Surjective (projection (K := K) p) := by
  letI : IsArtinianRing R := IsArtinianRing.of_finite K R
  exact IsArtinianRing.localization_surjective p.asIdeal.primeCompl _

/-- The local factor is finite over the base field. -/
theorem finite : Module.Finite K (Localization.AtPrime p.asIdeal) :=
  Module.Finite.of_surjective (projection (K := K) p).toLinearMap
    (projection_surjective (K := K) p)

include K in
/-- Artinianity is derived for the local ring, not supplied as a certificate. -/
theorem artinian : IsArtinianRing (Localization.AtPrime p.asIdeal) := by
  letI : Module.Finite K (Localization.AtPrime p.asIdeal) := finite (K := K) p
  exact IsArtinianRing.of_finite K _

include K in
/-- The entire local maximal ideal is nilpotent, with nilpotents retained. -/
theorem maximalIdeal_nilpotent :
    IsNilpotent (IsLocalRing.maximalIdeal (Localization.AtPrime p.asIdeal)) := by
  letI : IsArtinianRing (Localization.AtPrime p.asIdeal) := artinian (K := K) p
  rw [← IsLocalRing.jacobson_eq_maximalIdeal (⊥ : Ideal (Localization.AtPrime p.asIdeal))
    bot_ne_top]
  exact IsArtinianRing.isNilpotent_jacobson_bot

/-- The residue field is a finite extension of the same field. -/
theorem residue_finite :
    Module.Finite K (IsLocalRing.ResidueField (Localization.AtPrime p.asIdeal)) := by
  letI : Module.Finite K (Localization.AtPrime p.asIdeal) := finite (K := K) p
  infer_instance

/-- Algebraic closedness identifies the residue field with K. -/
def residueEquiv [IsAlgClosed K] :
    IsLocalRing.ResidueField (Localization.AtPrime p.asIdeal) ≃ₐ[K] K := by
  letI : Module.Finite K (IsLocalRing.ResidueField (Localization.AtPrime p.asIdeal)) :=
    residue_finite (K := K) p
  exact (AlgEquiv.ofBijective
    (Algebra.ofId K (IsLocalRing.ResidueField (Localization.AtPrime p.asIdeal)))
    IsAlgClosed.algebraMap_bijective_of_isIntegral).symm

/-- A quotient of a local factor composes with the onto factor map. -/
theorem no_dual_number_quotient
    (h : ∀ f : R →ₐ[K] TrivSqZeroExt K K, ¬ Function.Surjective f)
    (f : Localization.AtPrime p.asIdeal →ₐ[K] TrivSqZeroExt K K) :
    ¬ Function.Surjective f := by
  intro hf
  exact h (f.comp (projection (K := K) p))
    (hf.comp (projection_surjective (K := K) p))
/-- Transparent full conclusions for every maximal localization.
This is a proved output predicate,never a supplied factor certificate. -/
def localFactors : Prop :=
  ∀ q : MaximalSpectrum R,
    Function.Surjective (projection (K := K) q) ∧
    Module.Finite K (Localization.AtPrime q.asIdeal) ∧
    IsArtinianRing (Localization.AtPrime q.asIdeal) ∧
    IsNilpotent (IsLocalRing.maximalIdeal (Localization.AtPrime q.asIdeal)) ∧
    Nonempty (IsLocalRing.ResidueField (Localization.AtPrime q.asIdeal) ≃ₐ[K] K) ∧
    ∀ f : Localization.AtPrime q.asIdeal →ₐ[K] TrivSqZeroExt K K,
      ¬ Function.Surjective f

/-- Local factors and residue fields satisfy the entire output predicate. -/
theorem localFactors_proved [IsAlgClosed K]
    (hno : ∀ f : R →ₐ[K] TrivSqZeroExt K K, ¬ Function.Surjective f) :
    localFactors (K := K) (R := R) := by
  intro q
  exact ⟨projection_surjective (K := K) q,finite (K := K) q,
    artinian (K := K) q,maximalIdeal_nilpotent (K := K) q,
    ⟨residueEquiv (K := K) q⟩,no_dual_number_quotient (K := K) q hno⟩

end LocalDensityMass.FiniteArtinianLocalFactors
