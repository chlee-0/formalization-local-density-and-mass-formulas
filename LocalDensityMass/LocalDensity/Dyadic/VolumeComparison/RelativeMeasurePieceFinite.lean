import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.DyadicGramTubeRelativeMeasure

/-! For the volume-form comparison in Cho, Theorem 3.25, a tangent image
is contained in the projection of a compact linear chart image. This
gives finiteness of the mass of each piece. -/

noncomputable section

namespace LocalDensityMass.Manuscript.Section08

open FiniteExtension MeasureTheory Set
open scoped ENNReal Matrix.Norms.Elementwise

universe u

local instance choRelativePieceFinitePrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
variable (K : Type u) [Field K] [Algebra ℚ_[2] K] [FiniteDimensional ℚ_[2] K]
local instance choRelativePieceFiniteCharZero : CharZero K := charZero K
local instance choRelativePieceFiniteNormed : NontriviallyNormedField K := normedFieldStructure K
local instance choRelativePieceFiniteUltra : IsUltrametricDist K := ultrametric K
local instance choRelativePieceFiniteProper : ProperSpace K := proper K
local instance choRelativePieceFiniteDVR : IsDiscreteValuationRing (Integers K) := (integer_facts K).2.1
local instance choRelativePieceFiniteResidueFintype : Fintype (Residue K) := residueFintype K
local instance choRelativePieceFiniteResidueCharTwo : CharP (Residue K) 2 := residue_charTwo K

variable {n : ℕ} (L : BasedLattice (Integers K) K n)

local notation "A" => Integers K
local notation "D" => base K
local notation "G" => RelativeGramIsometryPoints K L
local notation "M" => Matrix (Fin n) (Fin n) K
local notation "W" => (Fin (orthogonalDimension n) → K)
local notation "U" => (BasedLattice.GramUpperIndex n → K)

variable [MeasurableSpace (Matrix (Fin n) (Fin n) K)]
  [MeasurableSpace (Fin (orthogonalDimension n) → K)]
  [BorelSpace (Fin (orthogonalDimension n) → K)]
  [MeasurableSpace (BasedLattice.GramUpperIndex n → K)]
  [MeasurableSpace (RelativeGramIsometryPoints K L)]

/-- Each tangent image lies in the projection of a compact linear chart
image. Its Haar mass, hence the relative mass of its piece, is finite. -/
theorem choRelativeMeasure_piece_lt_top
    {b : ℕ}
    {E : ∀ r : ℕ, b + 2 * (base K).ramificationIndex + 1 ≤ r →
      RelativeGramTubePoints K L r ≃ₜ (G × RelativeGramErrorPoints K (n := n) r)}
    {μM : Measure M} {μW : Measure W} [μW.IsAddHaarMeasure]
    {μU : Measure U} {μ : Measure G}
    (cover : DyadicGramRelativeChartCover K L b E μM μW μU μ)
    (i : Fin cover.size) :
    μ (cover.pieces i) < ∞ := by
  letI choRelativePieceMatrixProper : ProperSpace M :=
    inferInstanceAs (ProperSpace (Fin n → Fin n → K))
  let B := (fun x : M => (cover.derivative i x).1) '' Metric.closedBall 0 (cover.radius i)
  have hB : IsCompact B :=
    (isCompact_closedBall _ _).image (cover.derivative i).continuous.fst
  have hz : (0 : U) ∈ relativeGramErrorBall K (n := n) cover.depth :=
    ⟨⟨0, fun p => (IsLocalRing.maximalIdeal A ^ cover.depth).zero_mem⟩, rfl⟩
  have hsub : cover.tangent_image i ⊆ B := by
    intro w hw
    obtain ⟨x, hx, heq⟩ := cover.rectangle_inside cover.depth le_rfl i
      (show (w, (0 : U)) ∈ cover.tangent_image i ×ˢ relativeGramErrorBall K (n := n) cover.depth
        from ⟨hw, hz⟩)
    exact ⟨x, hx, congrArg Prod.fst heq⟩
  have hmass := congrArg (fun ν : Measure W => ν univ) (cover.relative_law i)
  simp only [Measure.map_apply (cover.coordinates_measurable i) MeasurableSet.univ,
    preimage_univ, Measure.restrict_apply_univ, Measure.smul_apply, smul_eq_mul] at hmass
  rw [hmass]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top ((measure_mono hsub).trans_lt hB.measure_lt_top)

end LocalDensityMass.Manuscript.Section08
