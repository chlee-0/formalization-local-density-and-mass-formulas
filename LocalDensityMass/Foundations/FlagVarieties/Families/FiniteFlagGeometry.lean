import LocalDensityMass.Foundations.FlagVarieties.Families.FiniteFlagStabilizer
import LocalDensityMass.Foundations.FiniteGroups.FiniteSchemeProductBase
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated

/-! Finite flag QC, local finite type, Noetherian and universal base-change geometry. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory TopologicalSpace
open scoped CategoryTheory.MonObj TensorProduct
universe u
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


variable (s : List (Submodule K (L.quotientFieldBorelLineIndex D m hm K → K)))
attribute [local instance] quotientFieldGlobalIncidenceInclusion_mono

/-- The finite graph-product structure morphism. -/
abbrev quotientFieldFiniteFlagAmbientBase :=
  (L.quotientFieldFiniteFlagAmbient D m hm K s).hom

/-- The closed finite-flag structure morphism. -/
abbrev quotientFieldFiniteFlagBase :=
  (L.quotientFieldFiniteFlagSpace D m hm K s).hom

/-- Finite products retain local finite type at all varying ranks. -/
theorem quotientFieldFiniteFlagAmbient_locallyFiniteType :
    LocallyOfFiniteType (L.quotientFieldFiniteFlagAmbientBase D m hm K s) := by
  letI : MorphismProperty.RespectsIso (@LocallyOfFiniteType) :=
    MorphismProperty.respectsIso_of_isStableUnderComposition (by
      intro X Y f hf
      letI : IsIso f := hf
      infer_instance)
  apply FiniteSchemeProductBase.property (@LocallyOfFiniteType)
  intro i
  exact L.quotientFieldGraphGlued_locallyFiniteType D m hm K (s.get i)

/-- Finite products retain quasi-compactness, including the empty list. -/
theorem quotientFieldFiniteFlagAmbient_quasiCompact :
    QuasiCompact (L.quotientFieldFiniteFlagAmbientBase D m hm K s) := by
  letI : MorphismProperty.RespectsIso (@QuasiCompact) :=
    MorphismProperty.respectsIso_of_isStableUnderComposition (by
      intro X Y f hf
      letI : IsIso f := hf
      infer_instance)
  apply FiniteSchemeProductBase.property (@QuasiCompact)
  intro i
  exact L.quotientFieldGraphGlued_quasiCompact D m hm K (s.get i)

/-- Same whole closed incidence is locally finite type over same base field. -/
theorem quotientFieldFiniteFlag_locallyFiniteType :
    LocallyOfFiniteType (L.quotientFieldFiniteFlagBase D m hm K s) := by
  letI := L.quotientFieldFiniteFlagAmbient_locallyFiniteType D m hm K s
  letI := L.quotientFieldFiniteFlagInclusion_closed D m hm K s
  have h := Over.w (L.quotientFieldFiniteFlagInclusion D m hm K s)
  change LocallyOfFiniteType (L.quotientFieldFiniteFlagSpace D m hm K s).hom
  rw [← h]
  infer_instance

/-- Same whole closed incidence is quasi-compact over same base field. -/
theorem quotientFieldFiniteFlag_quasiCompact :
    QuasiCompact (L.quotientFieldFiniteFlagBase D m hm K s) := by
  letI := L.quotientFieldFiniteFlagAmbient_quasiCompact D m hm K s
  letI := L.quotientFieldFiniteFlagInclusion_closed D m hm K s
  have h := Over.w (L.quotientFieldFiniteFlagInclusion D m hm K s)
  change QuasiCompact (L.quotientFieldFiniteFlagSpace D m hm K s).hom
  rw [← h]
  infer_instance

/-- Compactness follows from quasi-compactness over the field. -/
theorem quotientFieldFiniteFlag_compact :
    CompactSpace (L.quotientFieldFiniteFlagSpace D m hm K s).left := by
  letI := L.quotientFieldFiniteFlag_quasiCompact D m hm K s
  exact QuasiCompact.compactSpace_of_compactSpace (L.quotientFieldFiniteFlagBase D m hm K s)

/-- Local Noetherian structure, without any separatedness assumption. -/
theorem quotientFieldFiniteFlag_locallyNoetherian :
    IsLocallyNoetherian (L.quotientFieldFiniteFlagSpace D m hm K s).left := by
  letI := L.quotientFieldFiniteFlag_locallyFiniteType D m hm K s
  exact LocallyOfFiniteType.isLocallyNoetherian (L.quotientFieldFiniteFlagBase D m hm K s)

/-- Same finite flag scheme is Noetherian, including rank-zero and empty lists. -/
theorem quotientFieldFiniteFlag_noetherian :
    IsNoetherian (L.quotientFieldFiniteFlagSpace D m hm K s).left :=
by
  letI := L.quotientFieldFiniteFlag_locallyNoetherian D m hm K s
  letI := L.quotientFieldFiniteFlag_compact D m hm K s
  exact {}

/-- The same underlying point space is Noetherian; orbit identification is separate. -/
theorem quotientFieldFiniteFlag_noetherianSpace :
    NoetherianSpace (L.quotientFieldFiniteFlagSpace D m hm K s).left := by
  letI := L.quotientFieldFiniteFlag_noetherian D m hm K s
  infer_instance

/-- Finite-type geometry gives Jacobson point space, not an orbit theorem. -/
theorem quotientFieldFiniteFlag_jacobsonSpace :
    JacobsonSpace (L.quotientFieldFiniteFlagSpace D m hm K s).left := by
  letI := L.quotientFieldFiniteFlag_locallyFiniteType D m hm K s
  exact LocallyOfFiniteType.jacobsonSpace (L.quotientFieldFiniteFlagBase D m hm K s)

/-- Quasi-separatedness follows from Noetherian geometry, not separatedness. -/
theorem quotientFieldFiniteFlag_quasiSeparated :
    QuasiSeparated (L.quotientFieldFiniteFlagBase D m hm K s) := by
  letI := L.quotientFieldFiniteFlag_noetherianSpace D m hm K s
  constructor
  infer_instance

/-- Over same Noetherian field base, local finite presentation holds. -/
theorem quotientFieldFiniteFlag_locallyFinitePresentation :
    LocallyOfFinitePresentation (L.quotientFieldFiniteFlagBase D m hm K s) := by
  letI := L.quotientFieldFiniteFlag_locallyFiniteType D m hm K s
  infer_instance

/-- Every Scheme base change retains local finite type. -/
theorem quotientFieldFiniteFlagBaseChange_locallyFiniteType {T : Scheme.{u}}
    (t : T ⟶ NaiveOrthogonal.Base (A := K)) :
    LocallyOfFiniteType (pullback.snd (L.quotientFieldFiniteFlagBase D m hm K s) t) := by
  letI := L.quotientFieldFiniteFlag_locallyFiniteType D m hm K s
  infer_instance

/-- Every Scheme base change retains quasi-compactness. -/
theorem quotientFieldFiniteFlagBaseChange_quasiCompact {T : Scheme.{u}}
    (t : T ⟶ NaiveOrthogonal.Base (A := K)) :
    QuasiCompact (pullback.snd (L.quotientFieldFiniteFlagBase D m hm K s) t) := by
  letI := L.quotientFieldFiniteFlag_quasiCompact D m hm K s
  infer_instance

/-- Every Scheme base change retains quasi-separatedness. -/
theorem quotientFieldFiniteFlagBaseChange_quasiSeparated {T : Scheme.{u}}
    (t : T ⟶ NaiveOrthogonal.Base (A := K)) :
    QuasiSeparated (pullback.snd (L.quotientFieldFiniteFlagBase D m hm K s) t) := by
  letI := L.quotientFieldFiniteFlag_quasiSeparated D m hm K s
  infer_instance

/-- Every Scheme base change retains local finite presentation. -/
theorem quotientFieldFiniteFlagBaseChange_locallyFinitePresentation {T : Scheme.{u}}
    (t : T ⟶ NaiveOrthogonal.Base (A := K)) :
    LocallyOfFinitePresentation (pullback.snd (L.quotientFieldFiniteFlagBase D m hm K s) t) := by
  letI := L.quotientFieldFiniteFlag_locallyFinitePresentation D m hm K s
  infer_instance

/-- Noetherian base changes give Noetherian flag schemes. The base premise is explicit. -/
theorem quotientFieldFiniteFlagBaseChange_noetherian {T : Scheme.{u}} [IsNoetherian T]
    (t : T ⟶ NaiveOrthogonal.Base (A := K)) :
    IsNoetherian (pullback (L.quotientFieldFiniteFlagBase D m hm K s) t) := by
  letI := L.quotientFieldFiniteFlagBaseChange_locallyFiniteType D m hm K s t
  letI := L.quotientFieldFiniteFlagBaseChange_quasiCompact D m hm K s t
  letI : IsLocallyNoetherian (pullback (L.quotientFieldFiniteFlagBase D m hm K s) t) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.snd _ _)
  letI : CompactSpace (pullback (L.quotientFieldFiniteFlagBase D m hm K s) t : Scheme.{u}) :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.snd _ _)
  exact {}

end LocalDensityMass.BasedLattice
