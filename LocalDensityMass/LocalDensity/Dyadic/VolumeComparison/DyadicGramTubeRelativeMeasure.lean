import LocalDensityMass.Foundations.LocalFields.FiniteExtension
import LocalDensityMass.LocalDensity.Basic.DVRCoordinateHaar
import LocalDensityMass.LocalDensity.Dyadic.CongruenceCount
import LocalDensityMass.LocalDensity.Odd.GramTransverseTubeMass
import LocalDensityMass.Lattice.GramCountStabilization
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.LinearAlgebra.Matrix.StdBasis
import Mathlib.MeasureTheory.Measure.Haar.DistribChar

/-!
# From the dyadic relative form to the Gram-count limit

The all-matrix count of `eq:bilinear-density-definition` is the sum over
the reduction cylinders of the integral Gram tube. For the volume
interpretation in `eq:smooth-model-density`, subdivide that tube using
relative-form charts on a finite partition of the integral isometry group.

The local Jacobian and zero-fibre form laws use the same mixed chart with
the upper Gram error as normal coordinate. The real Jacobian laws in
Mathlib and TauCeti concern a different scalar field.
-/

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal Matrix.Norms.Elementwise NNReal Topology

namespace LocalDensityMass.Manuscript.Section08

open LocalDensityMass.FiniteExtension
open LocalDensity (dvrCoordinateLattice)
open LocalDensity.Odd.GramTransverseCoordinates
  (gramTubeTargetLattice integralTubeSet integralPart_mapMatrix dvd_gramError_of_upper
    integralTubeSet_measure_mul_card)

local instance dyadicGramTubeRelativeMeasure_inst1 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

variable (K : Type*) [Field K] [Algebra ℚ_[2] K] [FiniteDimensional ℚ_[2] K]

local instance dyadicGramTubeRelativeMeasure_inst2 : CharZero K := charZero K
local instance dyadicGramTubeRelativeMeasure_inst3 : NontriviallyNormedField K := normedFieldStructure K
local instance dyadicGramTubeRelativeMeasure_inst4 : IsUltrametricDist K := ultrametric K
local instance dyadicGramTubeRelativeMeasure_inst5 : ProperSpace K := proper K
local instance dyadicGramTubeRelativeMeasure_inst6 : IsDiscreteValuationRing (Integers K) := (integer_facts K).2.1
local instance dyadicGramTubeRelativeMeasure_inst7 : Finite (IsLocalRing.ResidueField (Integers K)) := (integer_facts K).2.2
local instance dyadicGramTubeRelativeMeasure_inst8 : Fintype (Residue K) := residueFintype K
local instance dyadicGramTubeRelativeMeasure_inst9 : CharP (Residue K) 2 := residue_charTwo K
local instance dyadicGramTubeRelativeMeasure_inst10 : CompactSpace (Integers K) := NormedDyadicField.integer_compact K

private abbrev gramTubeUniformizer : Integers K := DyadicBase.uniformizer (base K)

variable {n : ℕ} (L : BasedLattice (Integers K) K n)

local notation "A" => Integers K
local notation "π" => gramTubeUniformizer K
local notation "πK" => Subtype.val (gramTubeUniformizer K)
local notation "I" => IsLocalRing.maximalIdeal (Integers K)
local notation "M" => Matrix (Fin n) (Fin n) K
local notation "MA" => Matrix (Fin n) (Fin n) A
local notation "Upper" => BasedLattice.GramUpperIndex n
local notation "V" => Upper → K
local notation "W" => Fin (orthogonalDimension n) → K

private abbrev gramTubeEntryInclusion (rank : ℕ) :
    Matrix (Fin rank) (Fin rank) (Integers K) →+* Matrix (Fin rank) (Fin rank) K :=
  RingHom.mapMatrix (Subring.subtype (Integers K))

local notation "J" => gramTubeEntryInclusion K n

/-- The integral matrices in the Gram tube. -/
abbrev RelativeGramTubePoints (r : ℕ) :=
  {X : MA // ∀ i j : Fin n, (X.transpose * L.gram * X - L.gram) i j ∈ I ^ r}

/-- The zero fibre on the integral matrix space. -/
abbrev RelativeGramIsometryPoints :=
  {g : MA // g.transpose * L.gram * g = L.gram}

/-- The Gram-error factor of the tube product, including diagonal entries. -/
abbrev RelativeGramErrorPoints (r : ℕ) :=
  {y : Upper → A // ∀ p, y p ∈ I ^ r}

local notation "G" => RelativeGramIsometryPoints K L
local notation "T" => integralTubeSet A (BasedLattice.gram L) π

/-- The literal ideal-power error ball embedded in the field coordinates. -/
def relativeGramErrorBall (r : ℕ) : Set V :=
  range fun y : RelativeGramErrorPoints K (n := n) r => fun p => (y.val p : K)

private def fieldUpperError (X : M) : V :=
  fun p => (X.transpose * J L.gram * X - J L.gram) p.val.1 p.val.2

private theorem fieldUpperError_integral (Y : MA) :
    fieldUpperError K L (J Y) =
      fun p : Upper => ((Y.transpose * L.gram * Y - L.gram) p.val.1 p.val.2 : K) := by
  have h :
      (J Y).transpose * J L.gram * J Y - J L.gram =
        J (Y.transpose * L.gram * Y - L.gram) := by
    rw [map_sub, map_mul, map_mul] <;> rfl
  funext p
  exact congrArg (fun X : M => X p.val.1 p.val.2) h

private theorem tube_range (r : ℕ) :
    T r = range fun x : RelativeGramTubePoints K L r => J x.val := by
  have hI : I ^ r = Ideal.span {π ^ r} := by
    rw [(base K).uniformizer_irreducible.maximalIdeal_eq, Ideal.span_singleton_pow]
  ext X
  constructor
  · rintro ⟨hint, hupper⟩
    have h := dvd_gramError_of_upper A π r L.gram _ L.gram_symmetric.eq hupper
    refine ⟨⟨_, fun i j => hI.symm ▸ Ideal.mem_span_singleton.mpr (h i j)⟩, ?_⟩
    exact LocalDensity.Odd.GramTransverseCoordinates.mapMatrix_integralPart A hint
  · rintro ⟨⟨Y, hY⟩, rfl⟩
    refine ⟨fun i j => (Y i j).property, fun p => ?_⟩
    simpa only [integralPart_mapMatrix] using
      (Ideal.mem_span_singleton.mp (hI ▸ hY p.val.1 p.val.2))

private theorem errorBall_image (r : ℕ) :
    relativeGramErrorBall K (n := n) r =
      (fun x : V => fun p => πK ^ r * x p) ''
        (dvrCoordinateLattice (ι := Upper) A : Set V) := by
  have hI : I ^ r = Ideal.span {π ^ r} := by
    rw [(base K).uniformizer_irreducible.maximalIdeal_eq, Ideal.span_singleton_pow]
  ext y
  constructor
  · rintro ⟨⟨z, hz⟩, rfl⟩
    choose x hx using fun p => Ideal.mem_span_singleton.mp (hI ▸ hz p)
    refine ⟨fun p => (x p : K), ⟨x, trivial, rfl⟩, funext fun p => ?_⟩
    change πK ^ r * (x p : K) = (z p : K)
    rw [hx p, Subring.coe_mul, Subring.coe_pow]
  · rintro ⟨_, ⟨z, -, rfl⟩, rfl⟩
    refine ⟨⟨fun p => π ^ r * z p, fun p => hI.symm ▸
      Ideal.mem_span_singleton.mpr ⟨z p, rfl⟩⟩, funext fun p => ?_⟩
    change ((π ^ r * z p : A) : K) = πK ^ r * (z p : K)
    rw [Subring.coe_mul, Subring.coe_pow]

private theorem errorBall_isClosed (r : ℕ) :
    IsClosed (relativeGramErrorBall K (n := n) r) := by
  have h : relativeGramErrorBall K (n := n) r =
      range fun z : Upper → A => fun p => πK ^ r * (z p : K) := by
    rw [errorBall_image]
    ext y
    constructor
    · rintro ⟨_, ⟨z, -, rfl⟩, rfl⟩
      exact ⟨z, rfl⟩
    · rintro ⟨z, rfl⟩
      exact ⟨_, ⟨z, trivial, rfl⟩, rfl⟩
  rw [h]
  exact (isCompact_range (continuous_pi fun p =>
    continuous_const.mul (continuous_subtype_val.comp (continuous_apply p)))).isClosed

private theorem errorBall_measure [MeasurableSpace V] [BorelSpace V]
    (μV : Measure V) [μV.IsAddHaarMeasure]
    (hV : μV (dvrCoordinateLattice (ι := Upper) A : Set V) = 1) (r : ℕ) :
    μV (relativeGramErrorBall K (n := n) r) =
      ((Nat.card (Residue K) : ℝ≥0∞) ^ (r * (n * (n + 1) / 2)))⁻¹ := by
  have hAeq : (A : Set K) = Metric.closedBall 0 1 := by
    ext x
    change x ∈ NormedDyadicField.Integers K ↔ x ∈ Metric.closedBall (0 : K) 1
    simpa only [Metric.mem_closedBall, dist_zero_right] using
      (NormedDyadicField.integer_mem_iff K x)
  have hA : IsOpen (A : Set K) := by
    rw [hAeq]
    exact IsUltrametricDist.isOpen_closedBall _ one_ne_zero
  let f : V → V := fun x p => πK ^ r * x p
  have hf : Measurable f := (continuous_pi fun p =>
    continuous_const.mul (continuous_apply p)).measurable
  have hπK : πK ≠ 0 :=
    fun h => (base K).uniformizer_irreducible.ne_zero (Subtype.ext h)
  have hfinj : Injective f := by
    intro x y h
    exact funext fun p => mul_left_cancel₀ (pow_ne_zero r hπK) (congrFun h p)
  let B := relativeGramErrorBall K (n := n) r
  have hpre : f ⁻¹' B = (dvrCoordinateLattice (ι := Upper) A : Set V) := by
    rw [show B = f '' (dvrCoordinateLattice (ι := Upper) A : Set V) from errorBall_image K r,
      hfinj.preimage_image]
  have hm := LocalDensity.map_addHaar_uniformizerPow A hA π
    (base K).uniformizer_irreducible r μV hV
  have h := congrArg (fun μ : Measure V => μ B) hm
  change (Measure.map f μV) B = _ at h
  rw [Measure.map_apply hf (errorBall_isClosed K r).measurableSet, hpre, hV,
    Measure.smul_apply, smul_eq_mul, Nat.cast_pow, (base K).hankeQ_eq_card,
    gramUpperIndex_card, Nat.choose_two_right, Nat.add_sub_cancel,
    Nat.mul_comm (n + 1) n, ← Nat.card_eq_fintype_card] at h
  exact ENNReal.eq_inv_of_mul_eq_one_left ((mul_comm _ _).trans h.symm)

variable [mM : MeasurableSpace (Matrix (Fin n) (Fin n) K)]
  [bM : BorelSpace (Matrix (Fin n) (Fin n) K)]

/-- Sum the normalized ambient Haar masses of the literal Gram reduction fibres. -/
theorem dyadicGramTube_measure_eq_congruenceCount (μM : Measure M) [μM.IsAddHaarMeasure]
    (hM : μM (gramTubeTargetLattice n A : Set M) = 1) (r : ℕ) :
    μM (T r) = ((Nat.card (Residue K) : ℝ≥0∞) ^ (r * (n * n)))⁻¹ *
      (congruenceCount (base K) L r : ℝ≥0∞) := by
  have hm := integralTubeSet_measure_mul_card A μM hM π
    (base K).uniformizer_irreducible L.gram L.gram_symmetric.eq r
  rw [LocalDensity.Dyadic.congruenceCount_eq (base K) L,
    (base K).hankeQ_eq_card, ← Nat.card_eq_fintype_card, Nat.cast_pow] at hm
  have hq : (Nat.card (Residue K) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := Residue K)).ne'
  have htop : (Nat.card (Residue K) : ℝ≥0∞) ^ (r * (n * n)) ≠ ∞ := by
    rw [← Nat.cast_pow]
    exact ENNReal.natCast_ne_top _
  rw [mul_comm, ← div_eq_mul_inv]
  exact (ENNReal.eq_div_iff (pow_ne_zero _ hq) htop).2 ((mul_comm _ _).trans hm)

/-- The same fibre identity in the real normalization of the density sequence. -/
theorem dyadicGramTube_measureReal_eq_congruenceCount (μM : Measure M) [μM.IsAddHaarMeasure]
    (hM : μM (gramTubeTargetLattice n A : Set M) = 1) (r : ℕ) :
    (μM (T r)).toReal =
      (Nat.card (Residue K) : ℝ) ^ (-((r * (n * n) : ℕ) : ℤ)) *
        (congruenceCount (base K) L r : ℝ) := by
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow,
    ENNReal.toReal_natCast, zpow_neg, zpow_natCast] using
    congrArg ENNReal.toReal (dyadicGramTube_measure_eq_congruenceCount K L μM hM r)

variable [mW : MeasurableSpace (Fin (orthogonalDimension n) → K)]
  [bW : BorelSpace (Fin (orthogonalDimension n) → K)]
  [mV : MeasurableSpace (BasedLattice.GramUpperIndex n → K)]
  [bV : BorelSpace (BasedLattice.GramUpperIndex n → K)]
  [mG : MeasurableSpace (RelativeGramIsometryPoints K L)]
  [bG : BorelSpace (RelativeGramIsometryPoints K L)]

/-- Local chart data for the relative form and the mixed Jacobian.

The ambient law is the local transport on a closed ball by the mixed
chart, compared to its linear derivative. The linear and relative laws use
the same coefficient of the ambient/target relative top form. The tangential
fit connects the isometry factor to the local chart. -/
structure DyadicGramRelativeChartCover (b : ℕ)
    (E : ∀ r : ℕ, b + 2 * (base K).ramificationIndex + 1 ≤ r →
      RelativeGramTubePoints K L r ≃ₜ (G × RelativeGramErrorPoints K (n := n) r))
    (μM : Measure M) (μW : Measure W) (μV : Measure V) (μrel : Measure G) where
  size : ℕ
  pieces : Fin size → Set G
  pieces_measurable : ∀ i, MeasurableSet (pieces i)
  pieces_disjoint : Pairwise (Disjoint on pieces)
  pieces_cover : (⋃ i, pieces i) = univ
  coordinates : Fin size → G → W
  coordinates_measurable : ∀ i, Measurable (coordinates i)
  tangent_image : Fin size → Set W
  tangent_measurable : ∀ i, MeasurableSet (tangent_image i)
  tangent_normalized : μW (dvrCoordinateLattice (ι := Fin (orthogonalDimension n)) A : Set W) = 1
  mixed : Fin size → M → W × V
  centre : Fin size → M
  radius : Fin size → ℝ
  derivative : Fin size → M ≃L[K] (W × V)
  strict_derivative : ∀ i, HasStrictFDerivAt (mixed i) (derivative i).toContinuousLinearMap (centre i)
  centred : ∀ i, mixed i (centre i) = 0
  entry_order : Fin (orthogonalDimension n) ⊕ Upper ≃ Fin n × Fin n
  relative_coefficient : Fin size → Kˣ
  coefficient_eq : ∀ i, (relative_coefficient i : K) =
    ((Matrix.stdBasis K (Fin n) (Fin n)).reindex entry_order.symm).det
      (fun p => (derivative i).symm
        (Sum.elim (fun j => (Pi.single j 1, 0)) (fun j => (0, Pi.single j 1)) p))
  relative_coordinates : ∀ i g, g ∈ pieces i → coordinates i g = (mixed i (J g.val)).1
  relative_law : ∀ i, Measure.map (coordinates i) (μrel.restrict (pieces i)) =
    (distribHaarChar K (relative_coefficient i) : ℝ≥0∞) • μW.restrict (tangent_image i)
  ambient_integral : ∀ i, Metric.closedBall (centre i) (radius i) ⊆
    (gramTubeTargetLattice n A : Set M)
  ambient_normal : ∀ i X, X ∈ Metric.closedBall (centre i) (radius i) →
    (mixed i X).2 = fieldUpperError K L X
  ambient_measurable : ∀ i, AEMeasurable (mixed i)
    (μM.restrict (Metric.closedBall (centre i) (radius i)))
  ambient_law : ∀ i, Measure.map (mixed i)
      (μM.restrict (Metric.closedBall (centre i) (radius i))) =
    (Measure.map (derivative i) μM).restrict
      (derivative i '' Metric.closedBall 0 (radius i))
  linear_law : ∀ i, Measure.map (derivative i) μM =
    (distribHaarChar K (relative_coefficient i) : ℝ≥0∞) • (μW.prod μV)
  depth : ℕ
  rectangle_inside : ∀ r, depth ≤ r → ∀ i,
    tangent_image i ×ˢ relativeGramErrorBall K (n := n) r ⊆
      derivative i '' Metric.closedBall 0 (radius i)
  tangential_fit : ∀ r (hr : b + 2 * (base K).ramificationIndex + 1 ≤ r), depth ≤ r →
    ∀ i (x : RelativeGramTubePoints K L r),
      (E r hr x).1 ∈ pieces i ↔
        J x.val ∈ Metric.closedBall (centre i) (radius i) ∧
          (mixed i (J x.val)).1 ∈ tangent_image i

section ChartPatches

variable {μM : Measure (Matrix (Fin n) (Fin n) K)}
  {μW : Measure (Fin (orthogonalDimension n) → K)}
  {μV : Measure (BasedLattice.GramUpperIndex n → K)}
  {μrel : Measure (RelativeGramIsometryPoints K L)} {b : ℕ}
  {E : ∀ r : ℕ, b + 2 * (base K).ramificationIndex + 1 ≤ r →
    RelativeGramTubePoints K L r ≃ₜ
      (RelativeGramIsometryPoints K L × RelativeGramErrorPoints K (n := n) r)}
  (C : DyadicGramRelativeChartCover K L b E μM μW μV μrel)

private def chartRectangle (r : ℕ) (i : Fin C.size) : Set (W × V) :=
  C.tangent_image i ×ˢ relativeGramErrorBall K (n := n) r

private def chartPatch (r : ℕ) (i : Fin C.size) : Set M :=
  Metric.closedBall (C.centre i) (C.radius i) ∩ (C.mixed i) ⁻¹' chartRectangle K L C r i

private theorem chartRectangle_measurable (r : ℕ) (i : Fin C.size) :
    MeasurableSet (chartRectangle K L C r i) :=
  (C.tangent_measurable i).prod (errorBall_isClosed K r).measurableSet

private theorem chartPatch_subset_tube (r : ℕ) (i : Fin C.size) :
    chartPatch K L C r i ⊆ T r := by
  intro X hX
  obtain ⟨Y, -, hY⟩ := C.ambient_integral i hX.1
  change J Y = X at hY
  subst X
  have hy : fieldUpperError K L (J Y) ∈ relativeGramErrorBall K (n := n) r :=
    (C.ambient_normal i _ hX.1) ▸ hX.2.2
  obtain ⟨z, hz⟩ := hy
  refine ⟨fun i j => (Y i j).property, ?_⟩
  rw [integralPart_mapMatrix]
  have hI : I ^ r = Ideal.span {π ^ r} := by
    rw [(base K).uniformizer_irreducible.maximalIdeal_eq, Ideal.span_singleton_pow]
  intro p
  rw [fieldUpperError_integral] at hz
  have hz' : z.val p = (Y.transpose * L.gram * Y - L.gram) p.val.1 p.val.2 :=
    Subtype.ext (congrFun hz p)
  exact Ideal.mem_span_singleton.mp (hI ▸ (hz' ▸ z.property p))

private theorem chartPatch_nullMeasurable (r : ℕ) (i : Fin C.size) :
    NullMeasurableSet (chartPatch K L C r i) μM := by
  have hB : @MeasurableSet M mM (Metric.closedBall (C.centre i) (C.radius i)) :=
    @measurableSet_closedBall M _ mM (@BorelSpace.opensMeasurable M _ mM bM)
      (C.centre i) (C.radius i)
  have h := (nullMeasurableSet_restrict (μ := μM) hB.nullMeasurableSet).mp
    ((C.ambient_measurable i).nullMeasurableSet_preimage (chartRectangle_measurable K L C r i))
  simpa only [chartPatch, inter_comm] using h

private theorem chartPatch_measure [SFinite μV] (r : ℕ) (hrC : C.depth ≤ r) (i : Fin C.size) :
    μM (chartPatch K L C r i) = μrel (C.pieces i) * μV (relativeGramErrorBall K (n := n) r) := by
  let R := chartRectangle K L C r i
  have hR : MeasurableSet R := chartRectangle_measurable K L C r i
  have hInside : R ⊆ C.derivative i '' Metric.closedBall 0 (C.radius i) :=
    C.rectangle_inside r hrC i
  have h := Measure.map_apply_of_aemeasurable (C.ambient_measurable i) hR
  rw [C.ambient_law, C.linear_law, Measure.restrict_apply hR,
    inter_eq_left.mpr hInside, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply₀ ((C.ambient_measurable i).nullMeasurableSet_preimage hR),
    inter_comm ((C.mixed i) ⁻¹' R)] at h
  have hrel := congrArg (fun μ : Measure W => μ univ) (C.relative_law i)
  simp only [Measure.map_apply (C.coordinates_measurable i) MeasurableSet.univ, preimage_univ,
    Measure.restrict_apply_univ, Measure.smul_apply, smul_eq_mul] at hrel
  rw [hrel, mul_assoc]
  simpa only [chartPatch, R, chartRectangle, Measure.prod_prod] using h.symm

private theorem deepTube_measure [SFinite μV]
    (hUp : ∀ r hr (X : RelativeGramTubePoints K L r) (p : Upper),
      (E r hr X).2.val p = (X.val.transpose * L.gram * X.val - L.gram) p.val.1 p.val.2)
    (r : ℕ) (hrE : b + 2 * (base K).ramificationIndex + 1 ≤ r) (hrC : C.depth ≤ r) :
    μM (T r) = μrel univ * μV (relativeGramErrorBall K (n := n) r) := by
  let patch := chartPatch K L C r
  have hfit (x : RelativeGramTubePoints K L r) (i : Fin C.size) :
      J x.val ∈ patch i ↔ (E r hrE x).1 ∈ C.pieces i := by
    constructor
    · exact fun hx => (C.tangential_fit r hrE hrC i x).mpr ⟨hx.1, hx.2.1⟩
    · intro hx
      obtain ⟨hball, ht⟩ := (C.tangential_fit r hrE hrC i x).mp hx
      refine ⟨hball, ht, (E r hrE x).2, ?_⟩
      rw [C.ambient_normal i _ hball, fieldUpperError_integral]
      exact funext fun p => congrArg (fun a : A => (a : K)) (hUp r hrE x p)
  have hcover : T r = ⋃ i, patch i := by
    ext X
    constructor
    · intro hx
      rw [tube_range K L] at hx
      obtain ⟨x, rfl⟩ := hx
      have hc : (E r hrE x).1 ∈ ⋃ i, C.pieces i := by
        rw [C.pieces_cover] <;> trivial
      obtain ⟨i, hi⟩ := mem_iUnion.mp hc
      exact mem_iUnion.mpr ⟨i, (hfit x i).mpr hi⟩
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact chartPatch_subset_tube K L C r i hi
  have hdisj : Pairwise (Disjoint on patch) := by
    intro i j hij
    refine Set.disjoint_left.mpr fun X hi hj => ?_
    have hx := chartPatch_subset_tube K L C r i hi
    rw [tube_range K L] at hx
    obtain ⟨x, rfl⟩ := hx
    exact Set.disjoint_left.mp (C.pieces_disjoint hij) ((hfit x i).mp hi) ((hfit x j).mp hj)
  rw [hcover, measure_iUnion₀ (hdisj.mono (fun _ _ h => h.aedisjoint))
      (chartPatch_nullMeasurable K L C r),
    ← C.pieces_cover, measure_iUnion C.pieces_disjoint C.pieces_measurable]
  simp only [patch, chartPatch_measure K L C r hrC, tsum_fintype, Finset.sum_mul]

end ChartPatches

include bG bW in
/-- Recover the half-normalized Gram density from the relative-form mass
using the Gram-tube product coordinates and the local mixed-chart Jacobian. -/
theorem dyadicGramTubeRelativeMeasure
    (μM : Measure M) [μM.IsAddHaarMeasure]
    (hM : μM (gramTubeTargetLattice n A : Set M) = 1)
    (μW : Measure W) [μW.IsAddHaarMeasure] (μV : Measure V) [μV.IsAddHaarMeasure] [SFinite μV]
    (hV : μV (dvrCoordinateLattice (ι := Upper) A : Set V) = 1)
    (μrel : Measure G)
    (b : ℕ) (_hb : IsDiscreteValuationRing.addVal A L.gram.det = (b : ℕ∞))
    (E : ∀ r : ℕ, b + 2 * (base K).ramificationIndex + 1 ≤ r →
      RelativeGramTubePoints K L r ≃ₜ (G × RelativeGramErrorPoints K (n := n) r))
    (hUp : ∀ r hr (X : RelativeGramTubePoints K L r) (p : Upper),
      (E r hr X).2.val p = (X.val.transpose * L.gram * X.val - L.gram) p.val.1 p.val.2)
    (C : DyadicGramRelativeChartCover K L b E μM μW μV μrel) :
    Tendsto (fun r : ℕ => (Nat.card (Residue K) : ℝ) ^ (r * (n * (n + 1) / 2)) *
      (μM (T r)).toReal) atTop (𝓝 (μrel univ).toReal) ∧
    HasLocalDensity (base K) L ((1 / 2 : ℝ) * (μrel univ).toReal) := by
  classical
  have hq : (Nat.card (Residue K) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := Residue K)).ne'
  have hconstant : ∀ᶠ r : ℕ in atTop,
      (Nat.card (Residue K) : ℝ) ^ (r * (n * (n + 1) / 2)) *
        (μM (T r)).toReal = (μrel univ).toReal := by
    refine eventually_atTop.mpr ⟨max (b + 2 * (base K).ramificationIndex + 1) C.depth, ?_⟩
    intro r hr
    have hrE : b + 2 * (base K).ramificationIndex + 1 ≤ r := (le_max_left _ _).trans hr
    have hrC : C.depth ≤ r := (le_max_right _ _).trans hr
    rw [deepTube_measure K L C hUp r hrE hrC, errorBall_measure K μV hV r, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_pow, ENNReal.toReal_natCast]
    rw [mul_left_comm, mul_inv_cancel₀ (pow_ne_zero _ hq), mul_one]
  have hl : Tendsto (fun r : ℕ => (Nat.card (Residue K) : ℝ) ^
      (r * (n * (n + 1) / 2)) * (μM (T r)).toReal) atTop (𝓝 (μrel univ).toReal) :=
    (Filter.tendsto_congr' hconstant).mpr tendsto_const_nhds
  refine ⟨hl, ?_⟩
  have hsplit : n * n = n * (n + 1) / 2 + orthogonalDimension n := by
    simpa only [Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_comm (n + 1) n] using
      gram_index_split n
  have heq (r : ℕ) :
      (Nat.card (Residue K) : ℝ) ^ (r * (n * (n + 1) / 2)) * (μM (T r)).toReal =
        unhalvedDensitySequence (base K) L r := by
    rw [dyadicGramTube_measureReal_eq_congruenceCount K L μM hM r, ← mul_assoc,
      ← zpow_natCast (Nat.card (Residue K) : ℝ) (r * (n * (n + 1) / 2)), ← zpow_add₀ hq]
    unfold unhalvedDensitySequence
    rw [← Nat.card_eq_fintype_card]
    have hexp : ((r * (n * (n + 1) / 2) : ℕ) : ℤ) - ((r * (n * n) : ℕ) : ℤ) =
        -((r * orthogonalDimension n : ℕ) : ℤ) := by
      have hscaled := congrArg (fun t : ℕ => ((r * t : ℕ) : ℤ)) hsplit
      change ((r * (n * n) : ℕ) : ℤ) =
        ((r * (n * (n + 1) / 2 + orthogonalDimension n) : ℕ) : ℤ) at hscaled
      rw [Nat.mul_add, Nat.cast_add] at hscaled
      rw [hscaled]
      ring
    rw [← sub_eq_add_neg, hexp]
  have hu : Tendsto (unhalvedDensitySequence (base K) L) atTop (𝓝 (μrel univ).toReal) :=
    (Filter.tendsto_congr' (Eventually.of_forall heq)).mp hl
  change Tendsto (fun r => (1 / 2 : ℝ) * unhalvedDensitySequence (base K) L r) atTop _
  exact tendsto_const_nhds.mul hu

end LocalDensityMass.Manuscript.Section08
