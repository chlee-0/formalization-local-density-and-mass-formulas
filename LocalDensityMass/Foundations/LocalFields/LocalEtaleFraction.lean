import LocalDensityMass.Foundations.LocalFields.LocalEtaleResidue
import LocalDensityMass.Foundations.LocalFields.FiniteExtension
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.NumberTheory.RamificationInertia.Unramified

/-! Fraction fields of the local finite étale algebras. Domainhood and
DVR structure are derived from the previous local theorem, not supplied.
Derived scalar structures remain local to avoid ambiguous base instances. -/
noncomputable section
namespace LocalDensityMass.LocalEtaleFraction
open IsLocalRing
open scoped TensorProduct
universe u
variable {A O : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
variable [CommRing O] [Algebra A O] [IsLocalRing O]
variable [Module.Finite A O] [Algebra.Etale A O]
variable (F : Type u) [Field F] [Algebra A F] [IsFractionRing A F]

/-- The base fraction field acts by its canonical localization map. -/
def fractionAlgebra : letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
    Algebra F (FractionRing O) := by
  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
  letI : Module.IsTorsionFree A O := LocalEtaleResidue.scalarTorsionFree
  letI := FractionRing.liftAlgebra A (FractionRing O)
  exact ((algebraMap (FractionRing A) (FractionRing O)).comp
    (FractionRing.algEquiv A F).symm.toRingHom).toAlgebra

/-- This base change agrees literally on integral base scalars. -/
theorem fraction_algebraMap (a : A) :
    letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
    letI := fractionAlgebra (A := A) (O := O) F
    algebraMap F (FractionRing O) (algebraMap A F a) = algebraMap A (FractionRing O) a := by
  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
  letI : Module.IsTorsionFree A O := LocalEtaleResidue.scalarTorsionFree
  letI := FractionRing.liftAlgebra A (FractionRing O)
  letI := FractionRing.isScalarTower_liftAlgebra A (FractionRing O)
  change algebraMap (FractionRing A) (FractionRing O)
    ((FractionRing.algEquiv A F).symm (algebraMap A F a)) = _
  rw [AlgEquiv.commutes, ← IsScalarTower.algebraMap_apply]

/-- The fraction-field action has the derived integral-base scalar tower. -/
theorem fractionTower :
    letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
    letI := fractionAlgebra (A := A) (O := O) F
    IsScalarTower A F (FractionRing O) := by
  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
  letI := fractionAlgebra (A := A) (O := O) F
  exact IsScalarTower.of_algebraMap_eq (fun a => (fraction_algebraMap F a).symm)

/-- Module finiteness gives the finite fraction-field extension. -/
theorem fractionFinite :
    letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
    letI := fractionAlgebra (A := A) (O := O) F
    FiniteDimensional F (FractionRing O) := by
  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
  letI : Module.IsTorsionFree A O := LocalEtaleResidue.scalarTorsionFree
  letI := FractionRing.liftAlgebra A (FractionRing O)
  letI := FractionRing.isScalarTower_liftAlgebra A (FractionRing O)
  haveI : FiniteDimensional (FractionRing A) (FractionRing O) := inferInstance
  letI := fractionAlgebra (A := A) (O := O) F
  apply Module.Finite.of_equiv_equiv (FractionRing.algEquiv A F).toRingEquiv
    (RingEquiv.refl (FractionRing O))
  ext x
  change algebraMap (FractionRing A) (FractionRing O)
    ((FractionRing.algEquiv A F).symm ((FractionRing.algEquiv A F) x)) = _
  simp

/-- The generic tensor algebra is the fraction field. -/
def tensorEquiv :
    letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
    letI := fractionAlgebra (A := A) (O := O) F
    F ⊗[A] O ≃ₐ[F] FractionRing O := by
  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
  letI : Module.IsTorsionFree A O := LocalEtaleResidue.scalarTorsionFree
  letI := fractionAlgebra (A := A) (O := O) F
  letI := fractionTower (A := A) (O := O) F
  exact Algebra.IsPushout.equiv A F O (FractionRing O)

/-- Pure tensors map to the product of the two field inclusions. -/
theorem tensorEquiv_tmul (a : F) (x : O) :
    letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
    letI := fractionAlgebra (A := A) (O := O) F
    tensorEquiv (A := A) F (a ⊗ₜ[A] x) =
      algebraMap F (FractionRing O) a * algebraMap O (FractionRing O) x := by
  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
  letI : Module.IsTorsionFree A O := LocalEtaleResidue.scalarTorsionFree
  letI := fractionAlgebra (A := A) (O := O) F
  letI := fractionTower (A := A) (O := O) F
  exact Algebra.IsPushout.equiv_tmul A F O (FractionRing O) a x

/-- Étaleness base changes along the literal tensor equivalence. -/
theorem fractionEtale :
    letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
    letI := fractionAlgebra (A := A) (O := O) F
    Algebra.Etale F (FractionRing O) := by
  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
  letI := fractionAlgebra (A := A) (O := O) F
  exact Algebra.Etale.of_equiv (tensorEquiv (A := A) (O := O) F)

/-- The finite field extension is separable, without CharZero input. -/
theorem fractionSeparable :
    letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
    letI := fractionAlgebra (A := A) (O := O) F
    Algebra.IsSeparable F (FractionRing O) := by
  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
  letI := fractionAlgebra (A := A) (O := O) F
  letI := fractionEtale (A := A) (O := O) F
  exact Algebra.FormallyUnramified.isSeparable F (FractionRing O)

/-- The extension degree is the rank of the integral local algebra. -/
theorem fraction_finrank :
    letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
    letI := fractionAlgebra (A := A) (O := O) F
    Module.finrank F (FractionRing O) = Module.finrank A O := by
  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
  letI : Module.IsTorsionFree A O := LocalEtaleResidue.scalarTorsionFree
  letI := fractionAlgebra (A := A) (O := O) F
  letI := fractionTower (A := A) (O := O) F
  exact Algebra.IsAlgebraic.finrank_of_isFractionRing A F O (FractionRing O)

/-- The local algebra is the integral closure in its fraction field. -/
theorem integralClosure : IsIntegralClosure O A (FractionRing O) := by
  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
  letI : IsDiscreteValuationRing O := LocalEtaleResidue.localDVR (A := A)
  infer_instance

/-- The integral-closure equivalence keeps the integral base algebra. -/
def integralClosureEquiv : O ≃ₐ[A] _root_.integralClosure A (FractionRing O) := by
  letI := integralClosure (A := A) (O := O)
  exact IsIntegralClosure.equiv A O (FractionRing O) _

/-- The integral-closure identification keeps the literal inclusion into the field. -/
theorem integralClosureEquiv_coe (x : O) :
    (integralClosureEquiv (A := A) x : FractionRing O) = algebraMap O (FractionRing O) x := by
  letI := integralClosure (A := A) (O := O)
  exact IsIntegralClosure.algebraMap_equiv A O (FractionRing O)
    (_root_.integralClosure A (FractionRing O)) x

/-- The current primed API is the ideal-power index along the
base scalar map, with no length-index comparison assumed. -/
theorem ramificationIndex_definition :
    Ideal.ramificationIdx' (maximalIdeal A) (maximalIdeal O) =
      sSup {m : ℕ | Ideal.map (algebraMap A O) (maximalIdeal A) ≤ maximalIdeal O ^ m} := rfl

/-- The ideal ramification index of the two maximal ideals is one. -/
theorem ramificationIndex_one :
    Ideal.ramificationIdx' (maximalIdeal A) (maximalIdeal O) = 1 := by
  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
  letI : IsDiscreteValuationRing O := LocalEtaleResidue.localDVR (A := A)
  letI : IsLocalHom (algebraMap A O) := LocalEtaleResidue.scalarLocalHom
  have hm : Ideal.map (algebraMap A O) (maximalIdeal A) = maximalIdeal O :=
    Algebra.FormallyUnramified.map_maximalIdeal
  have hn : maximalIdeal O ≠ ⊥ := fun h =>
    IsDiscreteValuationRing.not_isField O (isField_iff_maximalIdeal_eq.mpr h)
  have hs : Ideal.ramificationIdx' (maximalIdeal A)
      (Ideal.map (algebraMap A O) (maximalIdeal A)) = 1 :=
    Ideal.ramificationIdx'_map_self_eq_one (p := maximalIdeal A)
      (hm ▸ (maximalIdeal.isMaximal O).ne_top) (hm ▸ hn)
  exact (congrArg (fun q : Ideal O => Ideal.ramificationIdx' (maximalIdeal A) q = 1) hm).mp hs

variable [Algebra ℚ_[2] F]

/-- The dyadic base-field acts through the finite-extension inclusion. -/
def dyadicAlgebra :
    letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
    letI := fractionAlgebra (A := A) (O := O) F
    Algebra ℚ_[2] (FractionRing O) := by
  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
  letI := fractionAlgebra (A := A) (O := O) F
  exact ((algebraMap F (FractionRing O)).comp (algebraMap ℚ_[2] F)).toAlgebra

/-- The dyadic scalar tower is derived from those literal inclusions. -/
theorem dyadicTower :
    letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
    letI := fractionAlgebra (A := A) (O := O) F
    letI := dyadicAlgebra (A := A) (O := O) F
    IsScalarTower ℚ_[2] F (FractionRing O) := by
  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
  letI := fractionAlgebra (A := A) (O := O) F
  letI := dyadicAlgebra (A := A) (O := O) F
  exact IsScalarTower.of_algebraMap_eq (fun _ => rfl)

variable [FiniteDimensional ℚ_[2] F]

/-- The constructed fraction field is a finite dyadic extension. -/
theorem dyadicFinite :
    letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
    letI := fractionAlgebra (A := A) (O := O) F
    letI := dyadicAlgebra (A := A) (O := O) F
    FiniteDimensional ℚ_[2] (FractionRing O) := by
  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
  letI := fractionAlgebra (A := A) (O := O) F
  letI := dyadicAlgebra (A := A) (O := O) F
  letI := dyadicTower (A := A) (O := O) F
  letI := fractionFinite (A := A) (O := O) F
  exact Module.Finite.trans F (FractionRing O)

/-- Existing spectral-norm realization makes the new dyadic field complete
and proper. Identification of O with its norm-integer ring is not inferred. -/
theorem dyadicFieldFacts :
    letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
    letI := fractionAlgebra (A := A) (O := O) F
    letI := dyadicAlgebra (A := A) (O := O) F
    letI := dyadicFinite (A := A) (O := O) F
    letI := FiniteExtension.normedFieldStructure (FractionRing O)
    CompleteSpace (FractionRing O) ∧ ProperSpace (FractionRing O) := by
  letI : IsDomain O := LocalEtaleResidue.localDomain (A := A)
  letI := fractionAlgebra (A := A) (O := O) F
  letI := dyadicAlgebra (A := A) (O := O) F
  letI := dyadicFinite (A := A) (O := O) F
  exact ⟨FiniteExtension.complete_field (FractionRing O),
    FiniteExtension.proper (FractionRing O)⟩

end LocalDensityMass.LocalEtaleFraction
