import LocalDensityMass.Foundations.FlagVarieties.Families.FiniteFlagGeometry
import LocalDensityMass.Foundations.FlagVarieties.SubspaceGraphSeparated

/-! Closed graph diagonals and separatedness of the same finite flags. -/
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


variable (W : Submodule K (L.quotientFieldBorelLineIndex D m hm K → K))

/-- Separatedness of the same graph scheme over same base field. -/
theorem quotientFieldGraphGlued_separated :
    IsSeparated (L.quotientFieldGraphGluedBase D m hm K W) :=
  SubspaceGraphChart.basisGluedBase_separated

/-- The relative graph diagonal is CLOSED, with whole scheme structure. -/
theorem quotientFieldGraphGlued_diagonal_closed :
    IsClosedImmersion (pullback.diagonal (L.quotientFieldGraphGluedBase D m hm K W)) :=
  SubspaceGraphChart.basisGluedBase_diagonal_closed

/-- Every Scheme base change of same graph scheme is separated. -/
theorem quotientFieldGraphGluedBaseChange_separated {T : Scheme.{u}}
    (t : T ⟶ NaiveOrthogonal.Base (A := K)) :
    IsSeparated (pullback.snd (L.quotientFieldGraphGluedBase D m hm K W) t) := by
  letI := L.quotientFieldGraphGlued_separated D m hm K W
  infer_instance

omit W
variable (s : List (Submodule K (L.quotientFieldBorelLineIndex D m hm K → K)))

/-- Finite product of same old varying-rank graph factors is separated. -/
theorem quotientFieldFiniteFlagAmbient_separated :
    IsSeparated (L.quotientFieldFiniteFlagAmbientBase D m hm K s) := by
  apply FiniteSchemeProductBase.property (@IsSeparated)
  intro i
  exact L.quotientFieldGraphGlued_separated D m hm K (s.get i)

/-- The whole old closed finite flag incidence is separated, including empty lists. -/
theorem quotientFieldFiniteFlag_separated :
    IsSeparated (L.quotientFieldFiniteFlagBase D m hm K s) := by
  letI := L.quotientFieldFiniteFlagAmbient_separated D m hm K s
  letI := L.quotientFieldFiniteFlagInclusion_closed D m hm K s
  have h := Over.w (L.quotientFieldFiniteFlagInclusion D m hm K s)
  change IsSeparated (L.quotientFieldFiniteFlagSpace D m hm K s).hom
  rw [← h]
  infer_instance

/-- The finite-flag relative diagonal is a whole closed immersion. -/
theorem quotientFieldFiniteFlag_diagonal_closed :
    IsClosedImmersion (pullback.diagonal (L.quotientFieldFiniteFlagBase D m hm K s)) := by
  letI := L.quotientFieldFiniteFlag_separated D m hm K s
  infer_instance

/-- Every Scheme base change of same finite flag scheme is separated. -/
theorem quotientFieldFiniteFlagBaseChange_separated {T : Scheme.{u}}
    (t : T ⟶ NaiveOrthogonal.Base (A := K)) :
    IsSeparated (pullback.snd (L.quotientFieldFiniteFlagBase D m hm K s) t) := by
  letI := L.quotientFieldFiniteFlag_separated D m hm K s
  infer_instance

/-- Its base-changed relative diagonal is closed on every Scheme base. -/
theorem quotientFieldFiniteFlagBaseChange_diagonal_closed {T : Scheme.{u}}
    (t : T ⟶ NaiveOrthogonal.Base (A := K)) :
    IsClosedImmersion (pullback.diagonal (pullback.snd (L.quotientFieldFiniteFlagBase D m hm K s) t)) := by
  letI := L.quotientFieldFiniteFlagBaseChange_separated D m hm K s t
  infer_instance

end LocalDensityMass.BasedLattice
