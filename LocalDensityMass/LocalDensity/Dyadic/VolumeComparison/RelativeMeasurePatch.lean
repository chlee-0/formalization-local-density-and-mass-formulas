import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.GramTubeMeasure

/-! Borel subsets of the zero fibre correspond to subsets of the same
physical tube. Pointwise recovery on each piece gives this correspondence
for the product defined by the Gram error. -/

noncomputable section

namespace LocalDensityMass.Manuscript.Section08

open FiniteExtension MeasureTheory Set
open scoped ENNReal Matrix.Norms.Elementwise
open LocalDensity.Odd.GramTransverseCoordinates
  (gramTubeTargetLattice dvd_gramError_of_upper)

universe u

local instance choRelativePatchPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
variable (K : Type u) [Field K] [Algebra ℚ_[2] K] [FiniteDimensional ℚ_[2] K]
local instance choRelativePatchCharZero : CharZero K := charZero K
local instance choRelativePatchNormed : NontriviallyNormedField K := normedFieldStructure K
local instance choRelativePatchUltra : IsUltrametricDist K := ultrametric K
local instance choRelativePatchProper : ProperSpace K := proper K
local instance choRelativePatchDVR : IsDiscreteValuationRing (Integers K) := (integer_facts K).2.1
local instance choRelativePatchResidueFintype : Fintype (Residue K) := residueFintype K
local instance choRelativePatchResidueCharTwo : CharP (Residue K) 2 := residue_charTwo K
local instance choRelativePatchCompactIntegers : CompactSpace (Integers K) :=
  NormedDyadicField.integer_compact K

variable {n : ℕ} (L : BasedLattice (Integers K) K n)

local notation "A" => Integers K
local notation "D" => base K
local notation "I" => IsLocalRing.maximalIdeal A
local notation "MA" => Matrix (Fin n) (Fin n) A
local notation "M" => Matrix (Fin n) (Fin n) K
local notation "G" => RelativeGramIsometryPoints K L
local notation "T" r => RelativeGramTubePoints K L r
local notation "Upper" => BasedLattice.GramUpperIndex n
local notation "W" => (Fin (orthogonalDimension n) → K)
local notation "U" => (Upper → K)
local notation "J" => RingHom.mapMatrix (m := Fin n) (Subring.subtype A)

variable [MeasurableSpace (Matrix (Fin n) (Fin n) K)]
  [MeasurableSpace (Fin (orthogonalDimension n) → K)]
  [MeasurableSpace (BasedLattice.GramUpperIndex n → K)]
  [MeasurableSpace (RelativeGramIsometryPoints K L)]
variable {μM : Measure (Matrix (Fin n) (Fin n) K)}
  {μW : Measure (Fin (orthogonalDimension n) → K)}
  {μU : Measure (BasedLattice.GramUpperIndex n → K)}
  {μ : Measure (RelativeGramIsometryPoints K L)}

/-- The ambient patch above a subset of tangent coordinates, on the
normal error ball. -/
def choRelativeMeasurePatch
    (cover : DyadicGramRelativeChartCover K L (dyadicGramRelativeTubeValuation K L)
      (dyadicGramRelativeTubeProduct K L) μM μW μU μ)
    (r : ℕ) (i : Fin cover.size) (t : Set W) : Set M :=
  Metric.closedBall (cover.centre i) (cover.radius i) ∩
    cover.mixed i ⁻¹' ((t ∩ cover.tangent_image i) ×ˢ relativeGramErrorBall K (n := n) r)

private theorem choRelativePatch_normal_integral
    (cover : DyadicGramRelativeChartCover K L (dyadicGramRelativeTubeValuation K L)
      (dyadicGramRelativeTubeProduct K L) μM μW μU μ)
    (i : Fin cover.size) (Y : MA)
    (hY : J Y ∈ Metric.closedBall (cover.centre i) (cover.radius i)) :
    (cover.mixed i (J Y)).2 =
      fun p : Upper => ((Y.transpose * L.gram * Y - L.gram) p.val.1 p.val.2 : K) := by
  have h := cover.ambient_normal i (J Y) hY
  change (cover.mixed i (J Y)).2 =
    (fun p : Upper => ((J Y).transpose * J L.gram * J Y - J L.gram) p.val.1 p.val.2) at h
  have heq : (J Y).transpose * J L.gram * J Y - J L.gram =
      J (Y.transpose * L.gram * Y - L.gram) := by
    rw [map_sub, map_mul, map_mul] <;> rfl
  rw [h, heq] <;> rfl

private theorem choRelativePatch_in_tube
    (cover : DyadicGramRelativeChartCover K L (dyadicGramRelativeTubeValuation K L)
      (dyadicGramRelativeTubeProduct K L) μM μW μU μ)
    (r : ℕ) (i : Fin cover.size) (t : Set W)
    {Y : M} (hY : Y ∈ choRelativeMeasurePatch K L cover r i t) :
    ∃ x : T r, gramTubeInclusion K L r x = Y := by
  obtain ⟨Z, -, hZ⟩ := cover.ambient_integral i hY.1
  change J Z = Y at hZ
  subst Y
  obtain ⟨z, hz⟩ := hY.2.2
  rw [choRelativePatch_normal_integral K L cover i Z hY.1] at hz
  have hI : I ^ r = Ideal.span {(base K).uniformizer ^ r} := by
    rw [(base K).uniformizer_irreducible.maximalIdeal_eq, Ideal.span_singleton_pow]
  have hu : ∀ p : Upper, (base K).uniformizer ^ r ∣ (Z.transpose * L.gram * Z - L.gram) p.val.1 p.val.2 := by
    intro p
    have hp : z.val p = (Z.transpose * L.gram * Z - L.gram) p.val.1 p.val.2 :=
      Subtype.ext (congrFun hz p)
    exact Ideal.mem_span_singleton.mp (hI ▸ (hp ▸ z.property p))
  exact ⟨⟨Z, fun a b => hI.symm ▸ Ideal.mem_span_singleton.mpr
    (dvd_gramError_of_upper A (base K).uniformizer r L.gram Z L.gram_symmetric.eq hu a b)⟩, rfl⟩

private theorem choRelativePatch_normal_in_ball
    (cover : DyadicGramRelativeChartCover K L (dyadicGramRelativeTubeValuation K L)
      (dyadicGramRelativeTubeProduct K L) μM μW μU μ)
    (r : ℕ) (hr : dyadicGramRelativeTubeValuation K L + 2 * (base K).ramificationIndex + 1 ≤ r)
    (i : Fin cover.size) (x : T r)
    (hx : gramTubeInclusion K L r x ∈ Metric.closedBall (cover.centre i) (cover.radius i)) :
    (cover.mixed i (gramTubeInclusion K L r x)).2 ∈ relativeGramErrorBall K (n := n) r := by
  refine ⟨(dyadicGramRelativeTubeProduct K L r hr x).2, ?_⟩
  change (fun p : Upper => ((dyadicGramRelativeTubeProduct K L r hr x).2.val p : K)) =
    (cover.mixed i (J x.val)).2
  rw [choRelativePatch_normal_integral K L cover i x.val hx]
  exact funext fun p => congrArg (fun a : A => (a : K))
    (dyadicGramRelativeTubeProduct_error K L r hr x p)

/-- Recover all subsets of a piece, given the zero-slice recovery agreement
on the tube. The weaker whole-piece tangential_fit is used in
both directions. It alone would not identify arbitrary subsets. -/
theorem relativeMeasurePatch_eq
    (cover : DyadicGramRelativeChartCover K L (dyadicGramRelativeTubeValuation K L)
      (dyadicGramRelativeTubeProduct K L) μM μW μU μ)
    (r : ℕ) (hr : dyadicGramRelativeTubeValuation K L + 2 * (base K).ramificationIndex + 1 ≤ r)
    (hrC : cover.depth ≤ r) (i : Fin cover.size) (recover : W → G)
    (hTube : ∀ x : T r, (dyadicGramRelativeTubeProduct K L r hr x).1 ∈ cover.pieces i →
      recover ((cover.mixed i (gramTubeInclusion K L r x)).1) =
        (dyadicGramRelativeTubeProduct K L r hr x).1)
    (s : Set G) :
    gramTubeInclusion K L r ''
      ((fun x : T r => (dyadicGramRelativeTubeProduct K L r hr x).1) ⁻¹' (s ∩ cover.pieces i)) =
      choRelativeMeasurePatch K L cover r i (recover ⁻¹' s) := by
  ext Y
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨hball, ht⟩ := (cover.tangential_fit r hr hrC i x).mp hx.2
    refine ⟨hball, ⟨?_, ht⟩, choRelativePatch_normal_in_ball K L cover r hr i x hball⟩
    change recover ((cover.mixed i (gramTubeInclusion K L r x)).1) ∈ s
    rw [hTube x hx.2]
    exact hx.1
  · intro hY
    obtain ⟨x, rfl⟩ := choRelativePatch_in_tube K L cover r i (recover ⁻¹' s) hY
    have hx := (cover.tangential_fit r hr hrC i x).mpr ⟨hY.1, hY.2.1.2⟩
    refine ⟨x, ⟨?_, hx⟩, rfl⟩
    have hs : recover ((cover.mixed i (gramTubeInclusion K L r x)).1) ∈ s := hY.2.1.1
    rwa [hTube x hx] at hs

end LocalDensityMass.Manuscript.Section08
