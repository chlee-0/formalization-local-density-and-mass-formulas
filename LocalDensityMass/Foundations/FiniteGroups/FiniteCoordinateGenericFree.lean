import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Localization.Free

/-! Basis spreading for finite coordinate slices of the same algebra.
Algebra finite type is not confused with module finiteness of the whole algebra. -/
noncomputable section
open scoped nonZeroDivisors
namespace LocalDensityMass.FiniteCoordinateGenericFree
variable (B : Type*) [CommRing B] [IsDomain B] [IsNoetherianRing B]

/-- Finite modules a nonzero localized free denominator and exact generic rank. -/
theorem denominator (M : Type*) [AddCommGroup M] [Module B M] [Module.Finite B M] :
    ∃ a : B, a ≠ 0 ∧
      Module.Free (Localization.Away a) (LocalizedModule (Submonoid.powers a) M) ∧
      Module.finrank (Localization.Away a) (LocalizedModule (Submonoid.powers a) M) =
        Module.finrank (FractionRing B) (LocalizedModule B⁰ M) := by
  letI : Module.FinitePresentation B M := Module.finitePresentation_of_finite B M
  obtain ⟨a,ha,hF,hR⟩ := Module.FinitePresentation.exists_free_localizedModule_powers
    B⁰ (LocalizedModule.mkLinearMap B⁰ M) (FractionRing B)
  exact ⟨a,nonZeroDivisors.ne_zero ha,hF,hR⟩

/-- Comparison from a principal module localization to the same generic module. -/
def fractionLift (M : Type*) [AddCommGroup M] [Module B M] (a : B) (ha : a ∈ B⁰) :
    LocalizedModule (Submonoid.powers a) M →ₗ[B] LocalizedModule B⁰ M :=
  LocalizedModule.lift (Submonoid.powers a) (LocalizedModule.mkLinearMap B⁰ M)
    (fun t => IsLocalizedModule.map_units (LocalizedModule.mkLinearMap B⁰ M)
      ⟨t.val,SetLike.le_def.mp (Submonoid.powers_le.mpr ha) t.property⟩)

/-- Generic basis spreads to a localized basis with every vector equality. -/
theorem basis_denominator (M : Type*) [AddCommGroup M] [Module B M] [Module.Finite B M] :
    ∃ a : B, ∃ ha : a ∈ B⁰,
      ∃ b : Module.Basis (Module.Free.ChooseBasisIndex (FractionRing B) (LocalizedModule B⁰ M))
        (Localization.Away a) (LocalizedModule (Submonoid.powers a) M),
        ∀ i, fractionLift B M a ha (b i) =
          Module.Free.chooseBasis (FractionRing B) (LocalizedModule B⁰ M) i := by
  letI : Module.FinitePresentation B M := Module.finitePresentation_of_finite B M
  letI : Module.Finite (FractionRing B) (LocalizedModule B⁰ M) :=
    Module.Finite.of_isLocalizedModule B⁰ (Rₚ := FractionRing B) (LocalizedModule.mkLinearMap B⁰ M)
  exact Module.FinitePresentation.exists_basis_localizedModule_powers B⁰
    (LocalizedModule.mkLinearMap B⁰ M) (FractionRing B)
    (Module.Free.chooseBasis (FractionRing B) (LocalizedModule B⁰ M))

omit [IsDomain B] [IsNoetherianRing B] in
/-- Finite coordinate span, not a supplied whole-module finiteness certificate. -/
theorem finite_span (M : Type*) [AddCommGroup M] [Module B M] (s : Finset M) :
    Module.Finite B (Submodule.span B (s : Set M)) :=
  Module.Finite.span_of_finite B s.finite_toSet

/-- Every finite coordinate slice has its free principal localization. -/
theorem slice_denominator (M : Type*) [AddCommGroup M] [Module B M] (s : Finset M) :
    ∃ a : B, a ≠ 0 ∧
      Module.Free (Localization.Away a)
        (LocalizedModule (Submonoid.powers a) (Submodule.span B (s : Set M))) ∧
      Module.finrank (Localization.Away a)
        (LocalizedModule (Submonoid.powers a) (Submodule.span B (s : Set M))) =
      Module.finrank (FractionRing B) (LocalizedModule B⁰ (Submodule.span B (s : Set M))) := by
  letI := finite_span B M s
  exact denominator B _
/-- Localized inclusion of the coordinate span into its OLD ambient module. -/
def sliceInclusion (M : Type*) [AddCommGroup M] [Module B M] (s : Finset M) (a : B) :
    LocalizedModule (Submonoid.powers a) (Submodule.span B (s : Set M)) →ₗ[B]
      LocalizedModule (Submonoid.powers a) M :=
  IsLocalizedModule.map (Submonoid.powers a)
    (LocalizedModule.mkLinearMap _ (Submodule.span B (s : Set M)))
    (LocalizedModule.mkLinearMap _ M) (Submodule.subtype _)

omit [IsDomain B] [IsNoetherianRing B] in
/-- Whole localized inclusion is faithful, not just detection of selected coordinates. -/
theorem sliceInclusion_injective (M : Type*) [AddCommGroup M] [Module B M] (s : Finset M) (a : B) :
    Function.Injective (sliceInclusion B M s a) :=
  IsLocalizedModule.map_injective (Submonoid.powers a)
    (LocalizedModule.mkLinearMap _ (Submodule.span B (s : Set M)))
    (LocalizedModule.mkLinearMap _ M) (Submodule.subtype _) Subtype.val_injective

omit [IsDomain B] [IsNoetherianRing B] in
/-- Entire coordinate inclusion square commutes after localization. -/
theorem sliceInclusion_square (M : Type*) [AddCommGroup M] [Module B M] (s : Finset M) (a : B) :
    (sliceInclusion B M s a).comp (LocalizedModule.mkLinearMap _ _) =
      (LocalizedModule.mkLinearMap _ M).comp (Submodule.subtype (Submodule.span B (s : Set M))) :=
  IsLocalizedModule.map_comp _ _ _ _
/-- Complete finite-slice statement, retaining the localized inclusion. -/
def HasFreeSlices (M : Type*) [AddCommGroup M] [Module B M] : Prop :=
  ∀ s : Finset M, ∃ a : B, a ≠ 0 ∧
    Module.Free (Localization.Away a)
      (LocalizedModule (Submonoid.powers a) (Submodule.span B (s : Set M))) ∧
    Module.finrank (Localization.Away a)
      (LocalizedModule (Submonoid.powers a) (Submodule.span B (s : Set M))) =
      Module.finrank (FractionRing B) (LocalizedModule B⁰ (Submodule.span B (s : Set M))) ∧
    Function.Injective (sliceInclusion B M s a)

theorem free_slices (M : Type*) [AddCommGroup M] [Module B M] : HasFreeSlices B M := by
  intro s
  obtain ⟨a,ha,hF,hR⟩ := slice_denominator B M s
  exact ⟨a,ha,hF,hR,sliceInclusion_injective B M s a⟩

/-- Complete basis statement. Only the finite slice is claimed free. -/
def HasSpreadBases (M : Type*) [AddCommGroup M] [Module B M] : Prop :=
  ∀ s : Finset M,
    let N := Submodule.span B (s : Set M)
    ∃ a : B, ∃ ha : a ∈ B⁰,
      ∃ b : Module.Basis (Module.Free.ChooseBasisIndex (FractionRing B) (LocalizedModule B⁰ N))
        (Localization.Away a) (LocalizedModule (Submonoid.powers a) N),
        (∀ i, fractionLift B N a ha (b i) =
          Module.Free.chooseBasis (FractionRing B) (LocalizedModule B⁰ N) i) ∧
        Function.Injective (sliceInclusion B M s a)

theorem spread_bases (M : Type*) [AddCommGroup M] [Module B M] : HasSpreadBases B M := by
  intro s
  letI := finite_span B M s
  obtain ⟨a,ha,b,hb⟩ := basis_denominator B (Submodule.span B (s : Set M))
  exact ⟨a,ha,b,hb,sliceInclusion_injective B M s a⟩
end LocalDensityMass.FiniteCoordinateGenericFree
