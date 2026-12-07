import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.GramTubeVolumeComparison
import Mathlib.MeasureTheory.Measure.Comap

/-! Project the normalized measure of the integral Gram tube to the Gram
zero fibre. The normalizer removes the transverse mass when passing from
`eq:bilinear-density-definition` to `eq:smooth-model-density`. -/

noncomputable section

namespace LocalDensityMass.Manuscript.Section08

open FiniteExtension MeasureTheory Set Topology
open scoped ENNReal Matrix.Norms.Elementwise
open LocalDensity.Odd.GramTransverseCoordinates (gramTubeTargetLattice)

universe u

local instance gramTubeMeasurePrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
variable (K : Type u) [Field K] [Algebra ℚ_[2] K] [FiniteDimensional ℚ_[2] K]
local instance gramTubeMeasureCharZero : CharZero K := charZero K
local instance gramTubeMeasureNormed : NontriviallyNormedField K := normedFieldStructure K
local instance gramTubeMeasureUltra : IsUltrametricDist K := ultrametric K
local instance gramTubeMeasureProper : ProperSpace K := proper K
local instance gramTubeMeasureDVR : IsDiscreteValuationRing (Integers K) := (integer_facts K).2.1
local instance gramTubeMeasureResidueFintype : Fintype (Residue K) := residueFintype K
local instance gramTubeMeasureResidueCharTwo : CharP (Residue K) 2 := residue_charTwo K
local instance gramTubeMeasureCompactIntegers : CompactSpace (Integers K) :=
  NormedDyadicField.integer_compact K

variable {n : ℕ} (L : BasedLattice (Integers K) K n)

local notation "A" => Integers K
local notation "I" => IsLocalRing.maximalIdeal (Integers K)
local notation "MA" => Matrix (Fin n) (Fin n) A
local notation "M" => Matrix (Fin n) (Fin n) K
local notation "T" r => RelativeGramTubePoints K L r
local notation "G" => RelativeGramIsometryPoints K L

local instance gramTubeMeasureBorelSpace (r : ℕ) : MeasurableSpace (T r) := borel (T r)
local instance gramTubeMeasureBorel (r : ℕ) : BorelSpace (T r) := ⟨rfl⟩

/-- The integral matrix of a tube point as an ambient field matrix. -/
def gramTubeInclusion (r : ℕ) (x : T r) : M :=
  (Subring.subtype A).mapMatrix x.val

private theorem gramTube_ideal_isClosed (r : ℕ) : IsClosed ((I ^ r : Ideal A) : Set A) := by
  let π := (base K).uniformizer
  have hI : I ^ r = Ideal.span {π ^ r} := by
    rw [(base K).uniformizer_irreducible.maximalIdeal_eq, Ideal.span_singleton_pow]
  have hs : ((Ideal.span {π ^ r} : Ideal A) : Set A) = range (fun a : A => π ^ r * a) := by
    ext a
    rw [SetLike.mem_coe, Ideal.mem_span_singleton, mem_range]
    exact ⟨fun ⟨b, hb⟩ => ⟨b, hb.symm⟩, fun ⟨b, hb⟩ => ⟨b, hb.symm⟩⟩
  rw [hI, hs]
  exact (isCompact_range (continuous_const.mul continuous_id)).isClosed

private theorem gramTube_set_isClosed (r : ℕ) :
    IsClosed {Y : MA | ∀ i j : Fin n, (Y.transpose * L.gram * Y - L.gram) i j ∈ I ^ r} := by
  have hset : {Y : MA | ∀ i j : Fin n, (Y.transpose * L.gram * Y - L.gram) i j ∈ I ^ r} =
      ⋂ i : Fin n, ⋂ j : Fin n,
        (fun Y : MA => (Y.transpose * L.gram * Y - L.gram) i j) ⁻¹' ((I ^ r : Ideal A) : Set A) := by
    ext Y
    simp only [mem_setOf_eq, mem_iInter, mem_preimage, SetLike.mem_coe]
  have hc : Continuous (fun Y : MA => Y.transpose * L.gram * Y - L.gram) :=
    ((continuous_id.matrix_transpose.matrix_mul continuous_const).matrix_mul
      continuous_id).sub continuous_const
  rw [hset]
  exact isClosed_iInter fun i => isClosed_iInter fun j =>
    (gramTube_ideal_isClosed K r).preimage (hc.matrix_elem i j)

variable [MeasurableSpace (Matrix (Fin n) (Fin n) K)]

/-- The ambient inclusion sends Borel sets of the integral tube to Borel sets. -/
theorem measurableEmbedding_gramTubeInclusion [BorelSpace M] (r : ℕ) :
    MeasurableEmbedding (gramTubeInclusion K L r) := by
  letI gramChoIntegralMatricesCompact : CompactSpace MA :=
    inferInstanceAs (CompactSpace (Fin n → Fin n → A))
  letI gramChoTubeCompact : CompactSpace (T r) :=
    isCompact_iff_compactSpace.mp (gramTube_set_isClosed K L r).isCompact
  have hj : IsEmbedding (fun X : MA => X.map (Subtype.val : A → K)) :=
    IsEmbedding.subtypeVal.matrix_map
  change MeasurableEmbedding (fun x : T r => x.val.map (Subtype.val : A → K))
  exact ((hj.continuous.comp continuous_subtype_val).isClosedEmbedding
    (hj.injective.comp Subtype.val_injective)).measurableEmbedding

variable [MeasurableSpace (RelativeGramIsometryPoints K L)]

/-- Project matrix Haar on the depth-`r` tube to the isometry factor
and divide by the normalized volume `q ^ (-r * n(n+1)/2)` of the
transverse error ball. -/
def gramTubeRelativeMeasure (μM : Measure M) (r : ℕ)
    (hr : dyadicGramRelativeTubeValuation K L + 2 * (base K).ramificationIndex + 1 ≤ r) :
    Measure G :=
  ((Nat.card (Residue K) : ℝ≥0∞) ^ (r * (n * (n + 1) / 2))) •
    Measure.map (fun x => (dyadicGramRelativeTubeProduct K L r hr x).1)
      (Measure.comap (gramTubeInclusion K L r) μM)

/-- The normalized fibre mass on a Borel set is the ambient Haar mass of
its tube preimage multiplied by the inverse transverse volume. -/
theorem gramTubeRelativeMeasure_apply [BorelSpace M] [BorelSpace G]
    (μM : Measure M) (r : ℕ)
    (hr : dyadicGramRelativeTubeValuation K L + 2 * (base K).ramificationIndex + 1 ≤ r)
    {s : Set G} (hs : MeasurableSet s) :
    gramTubeRelativeMeasure K L μM r hr s =
      (Nat.card (Residue K) : ℝ≥0∞) ^ (r * (n * (n + 1) / 2)) *
        μM (gramTubeInclusion K L r '' ((fun x => (dyadicGramRelativeTubeProduct K L r hr x).1) ⁻¹' s)) := by
  have hProj : Measurable (fun x => (dyadicGramRelativeTubeProduct K L r hr x).1) :=
    (continuous_fst.comp (dyadicGramRelativeTubeProduct K L r hr).continuous).measurable
  have hj := measurableEmbedding_gramTubeInclusion K L r
  rw [gramTubeRelativeMeasure, Measure.smul_apply, smul_eq_mul,
    Measure.map_apply hProj hs,
    Measure.comap_apply _ hj.injective (fun t ht => hj.measurableSet_image.mpr ht) _ (hProj hs)]

/-- Finiteness comes from containment in the mass-one integral matrix lattice. -/
theorem gramTubeRelativeMeasure_isFiniteMeasure [BorelSpace M] [BorelSpace G] (μM : Measure M)
    (hM : μM (gramTubeTargetLattice n A : Set M) = 1)
    (r : ℕ) (hr : dyadicGramRelativeTubeValuation K L + 2 * (base K).ramificationIndex + 1 ≤ r) :
    IsFiniteMeasure (gramTubeRelativeMeasure K L μM r hr) := by
  refine ⟨?_⟩
  rw [gramTubeRelativeMeasure_apply K L μM r hr MeasurableSet.univ, preimage_univ]
  have hsub : gramTubeInclusion K L r '' univ ⊆ (gramTubeTargetLattice n A : Set M) := by
    rintro _ ⟨x, -, rfl⟩
    change (Subring.subtype A).mapMatrix x.val ∈ gramTubeTargetLattice n A
    exact AddSubgroup.mem_map.mpr ⟨x.val, AddSubgroup.mem_top _, rfl⟩
  have hle := (μM.mono hsub).trans_eq hM
  exact ENNReal.mul_lt_top (ENNReal.pow_lt_top (ENNReal.natCast_ne_top _).lt_top)
    (hle.trans_lt ENNReal.one_lt_top)

end LocalDensityMass.Manuscript.Section08
