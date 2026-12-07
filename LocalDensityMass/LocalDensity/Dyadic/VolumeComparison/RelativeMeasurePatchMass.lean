import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.RelativeMeasurePatch
import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.RelativeMeasureNormalMass

/-! The relative-form law and ambient Jacobian law on a single piece give
the product law on measurable subsets by using the same recovery map. -/

noncomputable section

namespace LocalDensityMass.Manuscript.Section08

open FiniteExtension MeasureTheory Set
open scoped ENNReal Matrix.Norms.Elementwise

universe u

local instance choRelativePatchMassPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
variable (K : Type u) [Field K] [Algebra ℚ_[2] K] [FiniteDimensional ℚ_[2] K]
local instance choRelativePatchMassCharZero : CharZero K := charZero K
local instance choRelativePatchMassNormed : NontriviallyNormedField K := normedFieldStructure K
local instance choRelativePatchMassUltra : IsUltrametricDist K := ultrametric K
local instance choRelativePatchMassProper : ProperSpace K := proper K
local instance choRelativePatchMassDVR : IsDiscreteValuationRing (Integers K) := (integer_facts K).2.1
local instance choRelativePatchMassResidueFintype : Fintype (Residue K) := residueFintype K
local instance choRelativePatchMassResidueCharTwo : CharP (Residue K) 2 := residue_charTwo K

variable {n : ℕ} (L : BasedLattice (Integers K) K n)

local notation "A" => Integers K
local notation "G" => RelativeGramIsometryPoints K L
local notation "M" => Matrix (Fin n) (Fin n) K
local notation "W" => (Fin (orthogonalDimension n) → K)
local notation "U" => (BasedLattice.GramUpperIndex n → K)

variable [MeasurableSpace (Matrix (Fin n) (Fin n) K)]
  [BorelSpace (Matrix (Fin n) (Fin n) K)]
  [MeasurableSpace (Fin (orthogonalDimension n) → K)]
  [MeasurableSpace (BasedLattice.GramUpperIndex n → K)]
  [BorelSpace (BasedLattice.GramUpperIndex n → K)]
  [MeasurableSpace (RelativeGramIsometryPoints K L)]

/-- Integrate the supplied relative law on the preimage of a Borel subset
under the recovery map, agreeing with the Gram point on the piece. -/
theorem relativeMeasurePatch_mass
    {μM : Measure M} {μW : Measure W} {μU : Measure U} [SFinite μU] {μ : Measure G}
    (cover : DyadicGramRelativeChartCover K L (dyadicGramRelativeTubeValuation K L)
      (dyadicGramRelativeTubeProduct K L) μM μW μU μ)
    (r : ℕ) (hrC : cover.depth ≤ r) (i : Fin cover.size)
    (recover : W → G) (hMeas : Measurable recover)
    (hRecover : ∀ g ∈ cover.pieces i, recover (cover.coordinates i g) = g)
    {s : Set G} (hs : MeasurableSet s) :
    μM (choRelativeMeasurePatch K L cover r i (recover ⁻¹' s)) =
      μ (s ∩ cover.pieces i) * μU (relativeGramErrorBall K (n := n) r) := by
  let t := recover ⁻¹' s
  let R := (t ∩ cover.tangent_image i) ×ˢ relativeGramErrorBall K (n := n) r
  have ht : MeasurableSet t := hMeas hs
  have hR : MeasurableSet R :=
    (ht.inter (cover.tangent_measurable i)).prod (choRelativeNormalBall_measurable K r)
  have hInside : R ⊆ cover.derivative i '' Metric.closedBall 0 (cover.radius i) := by
    intro z hz
    exact cover.rectangle_inside r hrC i ⟨hz.1.2, hz.2⟩
  have h := Measure.map_apply_of_aemeasurable (cover.ambient_measurable i) hR
  rw [cover.ambient_law, cover.linear_law, Measure.restrict_apply hR,
    inter_eq_left.mpr hInside, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply₀ ((cover.ambient_measurable i).nullMeasurableSet_preimage hR),
    inter_comm ((cover.mixed i) ⁻¹' R)] at h
  have hpre : (cover.coordinates i) ⁻¹' t ∩ cover.pieces i = s ∩ cover.pieces i := by
    ext g
    constructor
    · rintro ⟨hg, hp⟩
      change recover (cover.coordinates i g) ∈ s at hg
      rw [hRecover g hp] at hg
      exact ⟨hg, hp⟩
    · rintro ⟨hg, hp⟩
      refine ⟨?_, hp⟩
      change recover (cover.coordinates i g) ∈ s
      rwa [hRecover g hp]
  have hrel := congrArg (fun ν : Measure W => ν t) (cover.relative_law i)
  rw [Measure.map_apply (cover.coordinates_measurable i) ht,
    Measure.restrict_apply (cover.coordinates_measurable i ht), hpre,
    Measure.smul_apply, smul_eq_mul, Measure.restrict_apply ht] at hrel
  rw [hrel, mul_assoc]
  simpa only [choRelativeMeasurePatch, t, R, Measure.prod_prod] using h.symm

end LocalDensityMass.Manuscript.Section08
