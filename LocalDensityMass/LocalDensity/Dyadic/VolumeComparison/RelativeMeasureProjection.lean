import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.RelativeMeasurePatchMass

/-! The finite nonzero normal factor of the product law can be cancelled.
The pieces of the chart cover give the normalized marginal law on all
Borel subsets of the Gram fibre. -/

noncomputable section

namespace LocalDensityMass.Manuscript.Section08

open FiniteExtension MeasureTheory Set Function
open scoped ENNReal Matrix.Norms.Elementwise
open LocalDensity (dvrCoordinateLattice)

universe u

local instance choRelativeProjectionPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
variable (K : Type u) [Field K] [Algebra ℚ_[2] K] [FiniteDimensional ℚ_[2] K]
local instance choRelativeProjectionCharZero : CharZero K := charZero K
local instance choRelativeProjectionNormed : NontriviallyNormedField K := normedFieldStructure K
local instance choRelativeProjectionUltra : IsUltrametricDist K := ultrametric K
local instance choRelativeProjectionProper : ProperSpace K := proper K
local instance choRelativeProjectionDVR : IsDiscreteValuationRing (Integers K) := (integer_facts K).2.1
local instance choRelativeProjectionResidueFintype : Fintype (Residue K) := residueFintype K
local instance choRelativeProjectionResidueCharTwo : CharP (Residue K) 2 := residue_charTwo K

variable {n : ℕ} (L : BasedLattice (Integers K) K n)

local notation "A" => Integers K
local notation "D" => base K
local notation "G" => RelativeGramIsometryPoints K L
local notation "T" r => RelativeGramTubePoints K L r
local notation "M" => Matrix (Fin n) (Fin n) K
local notation "W" => (Fin (orthogonalDimension n) → K)
local notation "Upper" => BasedLattice.GramUpperIndex n
local notation "U" => (Upper → K)

variable [MeasurableSpace (Matrix (Fin n) (Fin n) K)]
  [BorelSpace (Matrix (Fin n) (Fin n) K)]
  [MeasurableSpace (Fin (orthogonalDimension n) → K)]
  [MeasurableSpace (BasedLattice.GramUpperIndex n → K)]
  [BorelSpace (BasedLattice.GramUpperIndex n → K)]
  [MeasurableSpace (RelativeGramIsometryPoints K L)]
  [BorelSpace (RelativeGramIsometryPoints K L)]

variable {μM : Measure (Matrix (Fin n) (Fin n) K)}
  {μW : Measure (Fin (orthogonalDimension n) → K)}
  {μU : Measure (BasedLattice.GramUpperIndex n → K)}
  [μU.IsAddHaarMeasure] [SFinite μU] {μ : Measure (RelativeGramIsometryPoints K L)}

/-- Cancel the normal ball mass on an arbitrary Borel subset of a
relative-form piece. No determination of the total mass is used. -/
theorem relativeMeasure_projection_piece
    (cover : DyadicGramRelativeChartCover K L (dyadicGramRelativeTubeValuation K L)
      (dyadicGramRelativeTubeProduct K L) μM μW μU μ)
    (hU : μU (dvrCoordinateLattice (ι := Upper) A : Set U) = 1)
    (r : ℕ) (hr : dyadicGramRelativeTubeValuation K L + 2 * (base K).ramificationIndex + 1 ≤ r)
    (hrC : cover.depth ≤ r)
    (i : Fin cover.size) (recover : W → G) (hMeas : Measurable recover)
    (hRecover : ∀ g ∈ cover.pieces i, recover (cover.coordinates i g) = g)
    (hTube : ∀ x : T r, (dyadicGramRelativeTubeProduct K L r hr x).1 ∈ cover.pieces i →
      recover ((cover.mixed i (gramTubeInclusion K L r x)).1) =
        (dyadicGramRelativeTubeProduct K L r hr x).1)
    {s : Set G} (hs : MeasurableSet s) :
    gramTubeRelativeMeasure K L μM r hr (s ∩ cover.pieces i) =
      μ (s ∩ cover.pieces i) := by
  have hq : (Nat.card (Residue K) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := Residue K)).ne'
  rw [gramTubeRelativeMeasure_apply K L μM r hr (hs.inter (cover.pieces_measurable i)),
    relativeMeasurePatch_eq K L cover r hr hrC i recover hTube s,
    relativeMeasurePatch_mass K L cover r hrC i recover hMeas hRecover hs,
    choRelativeNormalBall_mass K μU hU r, mul_left_comm,
    ENNReal.mul_inv_cancel (pow_ne_zero _ hq) (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)),
    mul_one]

/-- The common relative-form measure is the normalized projection of the
Gram tube, given honest chart recovery on all pieces and on
the same tube. The pointwise hypotheses are the missing strengthened
form of the cover's relative_coordinates and tangential_fit fields. -/
theorem relativeMeasure_eq_projection
    (cover : DyadicGramRelativeChartCover K L (dyadicGramRelativeTubeValuation K L)
      (dyadicGramRelativeTubeProduct K L) μM μW μU μ)
    (hU : μU (dvrCoordinateLattice (ι := Upper) A : Set U) = 1)
    (r : ℕ) (hr : dyadicGramRelativeTubeValuation K L + 2 * (base K).ramificationIndex + 1 ≤ r)
    (hrC : cover.depth ≤ r)
    (recover : Fin cover.size → W → G) (hMeas : ∀ i, Measurable (recover i))
    (hRecover : ∀ i g, g ∈ cover.pieces i → recover i (cover.coordinates i g) = g)
    (hTube : ∀ i (x : T r), (dyadicGramRelativeTubeProduct K L r hr x).1 ∈ cover.pieces i →
      recover i ((cover.mixed i (gramTubeInclusion K L r x)).1) =
        (dyadicGramRelativeTubeProduct K L r hr x).1) :
    μ = gramTubeRelativeMeasure K L μM r hr := by
  apply Measure.ext
  intro s hs
  have hUnion : (⋃ i, s ∩ cover.pieces i) = s := by
    rw [← inter_iUnion, cover.pieces_cover, inter_univ]
  have hdisj : Pairwise (Disjoint on (fun i => s ∩ cover.pieces i)) := by
    intro i j hij
    exact (cover.pieces_disjoint hij).mono inter_subset_right inter_subset_right
  have hsets (i : Fin cover.size) : MeasurableSet (s ∩ cover.pieces i) :=
    hs.inter (cover.pieces_measurable i)
  calc
    μ s = ∑' i, μ (s ∩ cover.pieces i) := by
      rw [← measure_iUnion hdisj hsets, hUnion]
    _ = ∑' i, gramTubeRelativeMeasure K L μM r hr (s ∩ cover.pieces i) := by
      apply tsum_congr
      intro i
      exact (relativeMeasure_projection_piece K L cover hU r hr hrC
        i (recover i) (hMeas i) (hRecover i) (hTube i) hs).symm
    _ = gramTubeRelativeMeasure K L μM r hr s := by
      rw [← measure_iUnion hdisj hsets, hUnion]

end LocalDensityMass.Manuscript.Section08
