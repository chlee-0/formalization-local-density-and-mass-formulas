import LocalDensityMass.Foundations.FlagVarieties.Families.FlagValuative
import LocalDensityMass.Foundations.LocalFields.ValuationDomination
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.ValuativeCriterion

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module MonoidalCategory
  CartesianMonoidalCategory Opposite IsLocalRing
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.ValuativeProper

/-- Valuative lifts give universal closedness for a quasi-compact morphism.
There is no new valuative class. No separatedness or reducedness is assumed on X or Y. -/
theorem universallyClosed_of_lifts {X Y : Scheme.{u}} (f : X ⟶ Y) [QuasiCompact f]
    (h : ∀ (R B : Type u) [CommRing R] [IsDomain R] [ValuationRing R]
      [Field B] [Algebra R B] [IsFractionRing R B]
      (t : Spec (CommRingCat.of R) ⟶ Y) (p : Spec (CommRingCat.of B) ⟶ X),
      p ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R B)) ≫ t →
      ∃ l : Spec (CommRingCat.of R) ⟶ X,
        Spec.map (CommRingCat.ofHom (algebraMap R B)) ≫ l = p ∧ l ≫ f = t) :
    UniversallyClosed f := by
  apply UniversallyClosed.of_valuativeCriterion f
  intro S
  obtain ⟨l, hl₁, hl₂⟩ := h S.R S.K S.i₂ S.i₁ S.commSq.w
  exact CommSq.HasLift.mk' ⟨l, hl₁, hl₂⟩

end LocalDensityMass.ValuativeProper

namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
attribute [local instance] graphChartCentralQGroup graphChartCentralQAffine graphChartCentralQFT
variable (K : Type u) [Field K] [Algebra κ K]
attribute [local instance] graphChartFieldQGroup graphChartFieldQAffine graphChartFieldQFT
variable [IsAlgClosed K]
open SubspaceGraphChart
attribute [local instance] ambientConnectedGroup quotientFieldAmbientConnectedInclusion_group
  quotientFieldFlagStabilizerConnectedGroup
local notation "SpecPoint" => 𝟙_ (Over (NaiveOrthogonal.Base (A := K)))
local notation "kTest" => NaiveOrthogonal.affineTest (A := K) K
variable (s : List (Submodule K (L.quotientFieldBorelLineIndex D m hm K → K)))
variable (bs : ∀ t : Fin s.length, Basis
    ((Fin (finrank K (s.get t))) ⊕ (Fin (finrank K (complement (s.get t))))) K
      (L.quotientFieldBorelLineIndex D m hm K → K))


/-- Universal closedness of the same whole flag Scheme. -/
theorem quotientFieldFiniteFlag_universallyClosed :
    UniversallyClosed (L.quotientFieldFiniteFlagSpace D m hm K s).hom := by
  letI : QuasiCompact (L.quotientFieldFiniteFlagSpace D m hm K s).hom :=
    L.quotientFieldFiniteFlag_quasiCompact D m hm K s
  apply ValuativeProper.universallyClosed_of_lifts
  intro R B _ _ _ _ _ _ t p hp
  exact (L.quotientFieldFiniteFlag_valuation_square D m hm K s t p hp).exists

/-- Properness of the same flag Scheme, with all ranks retained. -/
theorem quotientFieldFiniteFlag_proper :
    IsProper (L.quotientFieldFiniteFlagSpace D m hm K s).hom := by
  letI := L.quotientFieldFiniteFlag_universallyClosed D m hm K s
  letI := L.quotientFieldFiniteFlag_separated D m hm K s
  letI := L.quotientFieldFiniteFlag_locallyFiniteType D m hm K s
  exact ⟨⟩

/-- Every closed entire orbit is proper as its same Scheme. -/
theorem quotientFieldFlagClosedOrbit_proper
    (q : L.quotientFieldFlagClass D m hm K s (X := SpecPoint))
    (hc : IsClosed (Set.range (L.quotientFieldFlagClosedOrbitMap D m hm K s bs false q).left)) :
    IsProper (L.quotientFieldFlagOrbitScheme D m hm K s bs q).hom := by
  let j := L.quotientFieldFlagOrbitSchemeInclusion D m hm K s bs q
  letI : IsClosedImmersion j.left := L.quotientFieldFlagOrbitScheme_closed D m hm K s bs q hc
  letI := L.quotientFieldFiniteFlag_proper D m hm K s
  rw [← j.w]
  infer_instance

/-- Properness survives every Scheme base change of the same flag. -/
theorem quotientFieldFiniteFlagBaseChange_proper {Y : Scheme.{u}}
    (t : Y ⟶ NaiveOrthogonal.Base (A := K)) :
    IsProper (pullback.snd (L.quotientFieldFiniteFlagSpace D m hm K s).hom t) := by
  letI := L.quotientFieldFiniteFlag_proper D m hm K s
  infer_instance

variable (bs0 : ∀ t : Fin (L.quotientFieldBorelChevalleyFlag D m hm K).length, Basis
    ((Fin (finrank K ((L.quotientFieldBorelChevalleyFlag D m hm K).get t))) ⊕
      (Fin (finrank K (complement ((L.quotientFieldBorelChevalleyFlag D m hm K).get t))))) K
    (L.quotientFieldBorelLineIndex D m hm K → K))

/-- The auxiliary maximum orbit is proper by its closedness in the flag scheme. -/
theorem quotientFieldBorelProfileFlagMaximumOrbit_proper :
    IsProper (L.quotientFieldFlagOrbitScheme D m hm K _ bs0
      (L.quotientFieldBorelProfileFlagMaximumClass D m hm K bs0)).hom :=
  L.quotientFieldFlagClosedOrbit_proper D m hm K _ bs0 _
    (L.quotientFieldBorelProfileFlagMaximumClass_closed D m hm K bs0)

/-- Every base change of that same auxiliary orbit is natively proper. -/
theorem quotientFieldBorelProfileFlagMaximumOrbitBaseChange_proper {Y : Scheme.{u}}
    (t : Y ⟶ NaiveOrthogonal.Base (A := K)) :
    IsProper (pullback.snd (L.quotientFieldFlagOrbitScheme D m hm K _ bs0
      (L.quotientFieldBorelProfileFlagMaximumClass D m hm K bs0)).hom t) := by
  letI := L.quotientFieldBorelProfileFlagMaximumOrbit_proper D m hm K bs0
  infer_instance

end LocalDensityMass.BasedLattice
