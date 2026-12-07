import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.ChartBalls
import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.ChartTube
import LocalDensityMass.LocalDensity.Dyadic.RelativeCover

/-! Glue the relative-form measure on the corrected Gram charts of Cho, Theorem 3.25. -/

noncomputable section

open Function Metric MeasureTheory Set
open scoped ENNReal Matrix.Norms.Elementwise

namespace LocalDensityMass.Manuscript.Section08

open FiniteExtension LocalDensity.GramMapDifferential
open LocalDensity (dvrCoordinateLattice)
open LocalDensity.Odd.GramTransverseCoordinates (gramTubeTargetLattice)

local instance actualCoverPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
variable (K : Type*) [Field K] [Algebra ℚ_[2] K] [FiniteDimensional ℚ_[2] K]

attribute [local instance] LocalDensityMass.FiniteExtension.normedFieldStructure
local instance actualCoverCharZero : CharZero K := FiniteExtension.charZero K
local instance actualCoverComplete : CompleteSpace K := complete_field K
local instance actualCoverUltra : IsUltrametricDist K := ultrametric K
local instance actualCoverProper : ProperSpace K := proper K
local instance actualCoverDVR : IsDiscreteValuationRing (Integers K) :=
  (integer_facts K).2.1
local instance actualCoverResidueFintype : Fintype (Residue K) := residueFintype K
local instance actualCoverResidueCharTwo : CharP (Residue K) 2 := residue_charTwo K

variable {n : ℕ} (L : BasedLattice (Integers K) K n)

local notation "A" => Integers K
local notation "M" => Matrix (Fin n) (Fin n) K
local notation "W" => (Fin (orthogonalDimension n) → K)
local notation "U" => (BasedLattice.GramUpperIndex n → K)
local notation "G" => RelativeGramIsometryPoints K L
local notation "J" => RingHom.mapMatrix (m := Fin n) (Subring.subtype A)
local notation "S" => J L.gram
local notation "E" => dyadicGramRelativeTubeProduct K L
local notation "R₀" => (dyadicGramRelativeTubeValuation K L + 2 * DyadicBase.ramificationIndex (base K) + 1)
local notation "centreAt[" g "]" => choRelativeCoverCentre K L g
local notation "derivativeAt[" g "]" => choRelativeCoverDerivative K L g
local notation "mixedAt[" g "]" => choRelativeCoverMixed K L g
local notation "ballAt[" g ", " t "]" => closedBall centreAt[g] t
local notation "sliceAt[" g ", " t "]" => relativeGramTangentSlice derivativeAt[g] t

variable [mM : MeasurableSpace (Matrix (Fin n) (Fin n) K)]
  [mW : MeasurableSpace (Fin (orthogonalDimension n) → K)]
  [mU : MeasurableSpace (BasedLattice.GramUpperIndex n → K)]
  [mG : MeasurableSpace (RelativeGramIsometryPoints K L)]

/-- A relative-form chart cover together with its measurable zero-slice inverses. -/
structure RelativeCover (μM : Measure M) (μW : Measure W) (μU : Measure U) where
  relative : Σ μ : Measure G, DyadicGramRelativeChartCover K L
    (dyadicGramRelativeTubeValuation K L) E μM μW μU μ
  recover : Fin relative.2.size → W → G
  recover_measurable : ∀ i, Measurable (recover i)
  recover_coordinates : ∀ i g, g ∈ relative.2.pieces i →
    recover i (relative.2.coordinates i g) = g
  tube_coordinates : ∀ i r (hr : R₀ ≤ r) (x : RelativeGramTubePoints K L r),
    (relative.2.mixed i (J x.val)).1 = relative.2.coordinates i (E r hr x).1

private theorem extendZeroSliceInverse {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {P : Set X} {T : Set Y} (hT : MeasurableSet T) (e : P ≃ᵐ T) (g₀ : X)
    (coord : X → Y) (hCoord : ∀ x : P, coord x.val = (e x).val) :
    ∃ recover : Y → X, Measurable recover ∧ ∀ g ∈ P, recover (coord g) = g := by
  obtain ⟨recover, hm, he⟩ := (MeasurableEmbedding.subtype_coe hT).exists_measurable_extend
    (g := fun x : T => (e.symm x).val) (measurable_subtype_coe.comp e.symm.measurable)
    (fun _ => ⟨g₀⟩)
  refine ⟨recover, hm, fun g hg => ?_⟩
  rw [hCoord ⟨g, hg⟩]
  exact (congrFun he (e ⟨g, hg⟩)).trans (congrArg Subtype.val (e.symm_apply_apply ⟨g, hg⟩))

variable [bM : @BorelSpace (Matrix (Fin n) (Fin n) K) _ mM]
  [bW : @BorelSpace (Fin (orthogonalDimension n) → K) _ mW]
  [bU : @BorelSpace (BasedLattice.GramUpperIndex n → K) _ mU]
  [bG : @BorelSpace (RelativeGramIsometryPoints K L) _ mG]

set_option maxHeartbeats 700000 in
/-- On a common family of balls, keep the zero-slice charts and
their weights and use the corrected Gram coordinates for the ambient laws. -/
def relativeCoverOnPieces
    (μM : Measure M) (μW : Measure W) (μU : Measure U)
    (hW : μW (dvrCoordinateLattice (ι := Fin (orthogonalDimension n)) A : Set W) = 1)
    (P : RelativeCoverPieces K L)
    (hBij : ∀ i, BijOn mixedAt[P.point i] ballAt[P.point i, P.radius i]
      (derivativeAt[P.point i] '' closedBall 0 (P.radius i)))
    (hAmbient : ∀ i, ChartBallLaws K L μM μW μU (P.point i) (P.radius i)) :
    RelativeCover K L μM μW μU := by
  classical
  let piece (i : Fin P.size) := {g : G | J g.val ∈ ballAt[P.point i, P.radius i]}
  let slice (i : Fin P.size) := sliceAt[P.point i, P.radius i]
  let coord (i : Fin P.size) (g : G) : W := (mixedAt[P.point i] (J g.val)).1
  let coefficient (i : Fin P.size) := relativeGramMixedCoefficient derivativeAt[P.point i]
  let weight (i : Fin P.size) : ℝ≥0∞ := distribHaarChar K (coefficient i)
  have hPiece (i : Fin P.size) : MeasurableSet (piece i) :=
    (isClosed_closedBall.preimage (relativeGramIsometry_continuous_embedding K L)).measurableSet
  have hSlice (i : Fin P.size) : MeasurableSet (slice i) :=
    (relativeGramTangentSlice_isClosed derivativeAt[P.point i] (P.radius i)).measurableSet
  have hDisj : Pairwise (Disjoint on piece) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun g hi hj => Set.disjoint_left.mp (P.disjoint hij) hi hj
  have hCover : (⋃ i, piece i) = univ :=
    eq_univ_of_forall fun g => mem_iUnion.mpr (P.covers g)
  have hCoord (i : Fin P.size) : Measurable (coord i) :=
    (((relativeGramMixed_continuous S centreAt[P.point i]
      (relativeGramCentre_normal_det_isUnit K L (P.point i))).comp
      (relativeGramIsometry_continuous_embedding K L)).fst).measurable
  have hZero (i : Fin P.size) :
      ∃ e : piece i ≃ᵐ slice i, ∀ x : piece i, coord i x.val = (e x).val := by
    obtain ⟨e, he⟩ := relativeGramZeroFibre_homeomorph K L centreAt[P.point i]
      (relativeGramCentre_normal_det_isUnit K L (P.point i)) (P.radius i)
      (hAmbient i).ambient_integral (hBij i)
    exact ⟨e.toMeasurableEquiv, fun x => (he x).symm⟩
  let chart (i : Fin P.size) := (hZero i).choose
  let μ := choRelativeCoverMeasure piece slice chart μW weight
  have hRelative := relativeGramZeroFibre_measure piece slice hPiece hSlice hDisj coord hCoord
    chart (fun i => (hZero i).choose_spec) μW weight
  have hRecovery (i : Fin P.size) :=
    extendZeroSliceInverse (hSlice i) (chart i) (P.point i) (coord i) (hZero i).choose_spec
  have hTube (i : Fin P.size) (r : ℕ) (hr : R₀ ≤ r) (x : RelativeGramTubePoints K L r) :
      (chartMixed K L (P.point i) (J x.val)).1 = coord i (E r hr x).1 :=
    chartMixed_tube_tangent K L (P.point i) r hr x
  have hBall (i : Fin P.size) :=
    tube_ball_eventually K L centreAt[P.point i] (P.radius_pos i)
  let dRec (i : Fin P.size) := (hAmbient i).rectangle_inside.choose
  let dBall (i : Fin P.size) := (hBall i).choose
  let depth := max (Finset.univ.sup dRec) (Finset.univ.sup dBall)
  have hrRec (i : Fin P.size) : dRec i ≤ depth :=
    (Finset.le_sup (f := dRec) (Finset.mem_univ i)).trans (le_max_left _ _)
  have hrBall (i : Fin P.size) : dBall i ≤ depth :=
    (Finset.le_sup (f := dBall) (Finset.mem_univ i)).trans (le_max_right _ _)
  refine ⟨⟨μ, {
    size := P.size
    pieces := piece
    pieces_measurable := hPiece
    pieces_disjoint := hDisj
    pieces_cover := hCover
    coordinates := coord
    coordinates_measurable := hCoord
    tangent_image := slice
    tangent_measurable := hSlice
    tangent_normalized := hW
    mixed := fun i => chartMixed K L (P.point i)
    centre := fun i => centreAt[P.point i]
    radius := P.radius
    derivative := fun i => chartDerivative K L (P.point i)
    strict_derivative := fun i => (hAmbient i).strict_derivative
    centred := fun i => (hAmbient i).centred
    entry_order := relativeGramEntryOrder n
    relative_coefficient := coefficient
    coefficient_eq := ?_
    relative_coordinates := ?_
    relative_law := hRelative
    ambient_integral := fun i => (hAmbient i).ambient_integral
    ambient_normal := fun i X hX => (hAmbient i).ambient_normal X hX
    ambient_measurable := fun i => (hAmbient i).ambient_measurable
    ambient_law := fun i => (hAmbient i).ambient_law
    linear_law := fun i => (hAmbient i).linear_law
    depth := depth
    rectangle_inside := fun r hr i => (hAmbient i).rectangle_inside.choose_spec r ((hrRec i).trans hr)
    tangential_fit := ?_
  }⟩, fun i => (hRecovery i).choose, fun i => (hRecovery i).choose_spec.1,
    fun i => (hRecovery i).choose_spec.2, hTube⟩
  · intro i
    change (coefficient i : K) = _
    rw [show coefficient i = relativeGramMixedCoefficient (chartDerivative K L (P.point i))
      from (chartDerivative_coefficient K L (P.point i)).symm]
    exact relativeGramMixedCoefficient_eq (chartDerivative K L (P.point i))
  · intro i g _
    exact (congrArg Prod.fst (chartMixed_eq_on_gram K L (P.point i)
      (sub_eq_zero.mpr (relativeGramCentre_gram K L g)))).symm
  · intro r hrE hr i x
    have h := (hBall i).choose_spec r ((hrBall i).trans hr) hrE x
    change (E r hrE x).1 ∈ piece i ↔
      J x.val ∈ ballAt[P.point i, P.radius i] ∧ (chartMixed K L (P.point i) (J x.val)).1 ∈ slice i
    constructor
    · intro hg
      refine ⟨h.mp hg, ?_⟩
      rw [hTube i r hrE x, (hZero i).choose_spec ⟨(E r hrE x).1, hg⟩]
      exact (chart i ⟨(E r hrE x).1, hg⟩).property
    · exact fun hx => h.mpr hx.1

set_option maxHeartbeats 500000 in
/-- On the same balls the two ambient charts induce the same relative measure. -/
theorem relativeCover_measure_on_pieces_eq
    (μM : Measure M) (μW : Measure W) (μU : Measure U)
    (hW : μW (dvrCoordinateLattice (ι := Fin (orthogonalDimension n)) A : Set W) = 1)
    (P : RelativeCoverPieces K L)
    (hBij : ∀ i, BijOn mixedAt[P.point i] ballAt[P.point i, P.radius i]
      (derivativeAt[P.point i] '' closedBall 0 (P.radius i)))
    (hAmbient : ∀ i, ChartBallLaws K L μM μW μU (P.point i) (P.radius i))
    (hRaw : ∀ i, RelativeCoverAmbientLaws K L μM μW μU (P.point i) (P.radius i)) :
    (relativeCoverOnPieces K L μM μW μU hW P hBij hAmbient).relative.1 =
      (ofInputsRelativeCoverOnPieces K L μM μW μU hW P hBij hRaw).1 := rfl

/-- Choose a finite disjoint family on which both the zero-slice chart and
the corrected ambient Haar laws hold. -/
def relativeCover
    (μM : Measure M) [μM.IsAddHaarMeasure] (μW : Measure W) [μW.IsAddHaarMeasure]
    (μU : Measure U) [μU.IsAddHaarMeasure]
    (hM : μM (gramTubeTargetLattice n A : Set M) = 1)
    (hW : μW (dvrCoordinateLattice (ι := Fin (orthogonalDimension n)) A : Set W) = 1)
    (hU : μU (dvrCoordinateLattice (ι := BasedLattice.GramUpperIndex n) A : Set U) = 1) :
    RelativeCover K L μM μW μU := by
  classical
  choose ρ hρ hLaw using chartBallLaws_exists K L μM μW μU hM hW hU
  choose σ hσ hBij using choRelativeCoverMixed_bijOn_smallBall K L
  let r (g : G) := min (ρ g) (σ g)
  have hr (g : G) : 0 < r g := lt_min (hρ g) (hσ g)
  let hPieces := choRelativeCoverPieces_exists K L r hr
  let P := hPieces.choose
  have hP := hPieces.choose_spec
  refine relativeCoverOnPieces K L μM μW μU hW P ?_ ?_
  · intro i
    rw [hP i]
    exact hBij (P.point i) _ (hr _) (min_le_right _ _)
  · intro i
    rw [hP i]
    exact hLaw (P.point i) _ (hr _) (min_le_left _ _)

/-- The measure and corrected chart cover on the Gram product. -/
def dyadicGramRelativeChartCover
    (μM : Measure M) [μM.IsAddHaarMeasure] (μW : Measure W) [μW.IsAddHaarMeasure]
    (μU : Measure U) [μU.IsAddHaarMeasure]
    (hM : μM (gramTubeTargetLattice n A : Set M) = 1)
    (hW : μW (dvrCoordinateLattice (ι := Fin (orthogonalDimension n)) A : Set W) = 1)
    (hU : μU (dvrCoordinateLattice (ι := BasedLattice.GramUpperIndex n) A : Set U) = 1) :
    Σ μ : Measure G, DyadicGramRelativeChartCover K L
      (dyadicGramRelativeTubeValuation K L) E μM μW μU μ :=
  (relativeCover K L μM μW μU hM hW hU).relative

end LocalDensityMass.Manuscript.Section08
