import LocalDensityMass.LocalDensity.Dyadic.RelativeCoverFit
import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.RelativeCoverMeasure
import LocalDensityMass.LocalDensity.Dyadic.RelativeCoverZeroFibre

/-! The relative-form cover for the Cho volume comparison in
`eq:smooth-model-density` constructs the measure on the integral Gram
isometries. The ambient measure laws use the same mixed map, derivative,
and closed ball. -/

noncomputable section

open Function Metric MeasureTheory Set
open scoped ENNReal Matrix.Norms.Elementwise

namespace LocalDensityMass.Manuscript.Section08

open FiniteExtension
open LocalDensity (dvrCoordinateLattice)
open LocalDensity.Odd.GramTransverseCoordinates (gramTubeTargetLattice)

local instance choRelativeCoverPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
variable (K : Type*) [Field K] [Algebra ℚ_[2] K] [FiniteDimensional ℚ_[2] K]

attribute [local instance] LocalDensityMass.FiniteExtension.normedFieldStructure
local instance choRelativeCoverCharZero : CharZero K := FiniteExtension.charZero K
local instance choRelativeCoverComplete : CompleteSpace K := complete_field K
local instance choRelativeCoverUltra : IsUltrametricDist K := ultrametric K
local instance choRelativeCoverProper : ProperSpace K := proper K
local instance choRelativeCoverDVR : IsDiscreteValuationRing (Integers K) :=
  (integer_facts K).2.1
local instance choRelativeCoverResidueFintype : Fintype (Residue K) := residueFintype K

variable {n : ℕ} (L : BasedLattice (Integers K) K n)

local notation "A" => Integers K
local notation "M" => Matrix (Fin n) (Fin n) K
local notation "W" => (Fin (orthogonalDimension n) → K)
local notation "U" => (BasedLattice.GramUpperIndex n → K)
local notation "G" => RelativeGramIsometryPoints K L
local notation "J" => RingHom.mapMatrix (m := Fin n) (Subring.subtype A)
local notation "S" => J L.gram
local notation "E" => dyadicGramRelativeTubeProduct K L
local notation "centreAt[" g "]" => choRelativeCoverCentre K L g
local notation "derivativeAt[" g "]" => choRelativeCoverDerivative K L g
local notation "mixedAt[" g "]" => choRelativeCoverMixed K L g
local notation "ballAt[" g ", " t "]" => closedBall centreAt[g] t
local notation "sliceAt[" g ", " t "]" => relativeGramTangentSlice derivativeAt[g] t

variable [mM : MeasurableSpace (Matrix (Fin n) (Fin n) K)]
  [mW : MeasurableSpace (Fin (orthogonalDimension n) → K)]
  [mU : MeasurableSpace (BasedLattice.GramUpperIndex n → K)]
  [mG : MeasurableSpace (RelativeGramIsometryPoints K L)]

/-- The six ambient change-of-variables laws for a mixed chart
centered at an integral isometry. -/
structure RelativeCoverAmbientLaws
    (μM : @Measure M mM) (μW : @Measure W mW) (μU : @Measure U mU)
    (g : RelativeGramIsometryPoints K L) (t : ℝ) : Prop where
  ambient_law : Measure.map mixedAt[g] (μM.restrict ballAt[g, t]) =
    (Measure.map derivativeAt[g] μM).restrict (derivativeAt[g] '' closedBall 0 t)
  linear_law : Measure.map derivativeAt[g] μM =
    (distribHaarChar K (relativeGramMixedCoefficient derivativeAt[g]) : ℝ≥0∞) • (μW.prod μU)
  ambient_measurable : AEMeasurable mixedAt[g] (μM.restrict ballAt[g, t])
  ambient_integral : ballAt[g, t] ⊆ (gramTubeTargetLattice n A : Set M)
  ambient_normal : ∀ X ∈ ballAt[g, t], (mixedAt[g] X).2 =
    fun p => (X.transpose * S * X - S) p.val.1 p.val.2
  rectangle_inside : ∃ depth : ℕ, ∀ r ≥ depth,
    sliceAt[g, t] ×ˢ relativeGramErrorBall K (n := n) r ⊆ derivativeAt[g] '' closedBall 0 t

/-- Take a finite disjoint subcover after shrinking to radii on which both
the mixed-chart inverse and the supplied ambient laws apply. -/
theorem relativeCoverPieces
    (μM : @Measure M mM) (μW : @Measure W mW) (μU : @Measure U mU)
    (hAmbient : ∀ g : G, ∃ ρ : ℝ, 0 < ρ ∧ ∀ t : ℝ, 0 < t → t ≤ ρ →
      RelativeCoverAmbientLaws K L μM μW μU g t) :
    ∃ P : RelativeCoverPieces K L,
      (∀ i, BijOn mixedAt[P.point i] ballAt[P.point i, P.radius i]
        (derivativeAt[P.point i] '' closedBall 0 (P.radius i))) ∧
      ∀ i, RelativeCoverAmbientLaws K L μM μW μU (P.point i) (P.radius i) := by
  classical
  choose ρ hρ hLaw using hAmbient
  choose σ hσ hBij using choRelativeCoverMixed_bijOn_smallBall K L
  let r (g : G) := min (ρ g) (σ g)
  have hr (g : G) : 0 < r g := lt_min (hρ g) (hσ g)
  obtain ⟨P, hP⟩ := choRelativeCoverPieces_exists K L r hr
  refine ⟨P, ?_, ?_⟩
  · intro i
    rw [hP i]
    exact hBij (P.point i) _ (hr _) (min_le_right _ _)
  · intro i
    rw [hP i]
    exact hLaw (P.point i) _ (hr _) (min_le_left _ _)

/-- On the specified finite family, return the relative-form measure and
its chart cover as a dependent pair. Its pieces are the intersections of
the isometries with the specified balls. -/
def ofInputsRelativeCoverOnPieces
    [bM : @BorelSpace (Matrix (Fin n) (Fin n) K) _ mM]
    [bW : @BorelSpace (Fin (orthogonalDimension n) → K) _ mW]
    [bU : @BorelSpace (BasedLattice.GramUpperIndex n → K) _ mU]
    [bG : @BorelSpace (RelativeGramIsometryPoints K L) _ mG]
    (μM : @Measure M mM) (μW : @Measure W mW) (μU : @Measure U mU)
    (hW : μW (dvrCoordinateLattice (ι := Fin (orthogonalDimension n)) A : Set W) = 1)
    (P : RelativeCoverPieces K L)
    (hBij : ∀ i, BijOn mixedAt[P.point i] ballAt[P.point i, P.radius i]
      (derivativeAt[P.point i] '' closedBall 0 (P.radius i)))
    (hAmbient : ∀ i, RelativeCoverAmbientLaws K L μM μW μU (P.point i) (P.radius i)) :
    Σ μ : @Measure G mG, DyadicGramRelativeChartCover K L
      (dyadicGramRelativeTubeValuation K L) E μM μW μU μ := by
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
  let dRec (i : Fin P.size) := (hAmbient i).rectangle_inside.choose
  have hRec (i : Fin P.size) := (hAmbient i).rectangle_inside.choose_spec
  have hFit (i : Fin P.size) :=
    relativeGramTubeProduct_tangential_fit K L centreAt[P.point i]
      (relativeGramCentre_normal_det_isUnit K L (P.point i)) (P.radius_pos i)
      (hBij i).mapsTo (dRec i) (hRec i)
  let dFit (i : Fin P.size) := (hFit i).choose
  let depth := max (Finset.univ.sup dRec) (Finset.univ.sup dFit)
  have hr₁ (i : Fin P.size) : dRec i ≤ depth :=
    (Finset.le_sup (f := dRec) (Finset.mem_univ i)).trans (le_max_left _ _)
  have hr₂ (i : Fin P.size) : dFit i ≤ depth :=
    (Finset.le_sup (f := dFit) (Finset.mem_univ i)).trans (le_max_right _ _)
  have hS : Matrix.IsSymm S := congrArg (fun X => J X) L.gram_symmetric.eq
  exact ⟨μ, {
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
    mixed := fun i => mixedAt[P.point i]
    centre := fun i => centreAt[P.point i]
    radius := P.radius
    derivative := fun i => derivativeAt[P.point i]
    strict_derivative := fun i => relativeGramMixed_strictDerivative S centreAt[P.point i]
      (relativeGramCentre_normal_det_isUnit K L (P.point i)) hS
    centred := fun i => relativeGramMixed_center S centreAt[P.point i]
      (relativeGramCentre_normal_det_isUnit K L (P.point i))
      (relativeGramCentre_gram K L (P.point i))
    entry_order := relativeGramEntryOrder n
    relative_coefficient := coefficient
    coefficient_eq := fun i => relativeGramMixedCoefficient_eq derivativeAt[P.point i]
    relative_coordinates := fun _ _ _ => rfl
    relative_law := hRelative
    ambient_integral := fun i => (hAmbient i).ambient_integral
    ambient_normal := fun i X hX => (hAmbient i).ambient_normal X hX
    ambient_measurable := fun i => (hAmbient i).ambient_measurable
    ambient_law := fun i => (hAmbient i).ambient_law
    linear_law := fun i => (hAmbient i).linear_law
    depth := depth
    rectangle_inside := fun r hr i => hRec i r ((hr₁ i).trans hr)
    tangential_fit := fun r hrE hr i x => (hFit i).choose_spec r ((hr₂ i).trans hr) hrE x
  }⟩

/-- The Gram product admits a finite relative-form cover, given the
ambient laws on sufficiently small chart balls at every isometry. -/
def ofInputsDyadicGramRelativeChartCover
    [bM : @BorelSpace (Matrix (Fin n) (Fin n) K) _ mM]
    [bW : @BorelSpace (Fin (orthogonalDimension n) → K) _ mW]
    [bU : @BorelSpace (BasedLattice.GramUpperIndex n → K) _ mU]
    [bG : @BorelSpace (RelativeGramIsometryPoints K L) _ mG]
    (μM : @Measure M mM) (μW : @Measure W mW) (μU : @Measure U mU)
    (hW : μW (dvrCoordinateLattice (ι := Fin (orthogonalDimension n)) A : Set W) = 1)
    (hAmbient : ∀ g : G, ∃ ρ : ℝ, 0 < ρ ∧ ∀ t : ℝ, 0 < t → t ≤ ρ →
      RelativeCoverAmbientLaws K L μM μW μU g t) :
    Σ μ : @Measure G mG, DyadicGramRelativeChartCover K L
      (dyadicGramRelativeTubeValuation K L) E μM μW μU μ := by
  have hPieces : ∃ P : RelativeCoverPieces K L,
      (∀ i, BijOn mixedAt[P.point i] ballAt[P.point i, P.radius i]
        (derivativeAt[P.point i] '' closedBall 0 (P.radius i))) ∧
      ∀ i, RelativeCoverAmbientLaws K L μM μW μU (P.point i) (P.radius i) :=
    relativeCoverPieces K L μM μW μU hAmbient
  exact ofInputsRelativeCoverOnPieces K L μM μW μU hW hPieces.choose
    hPieces.choose_spec.1 hPieces.choose_spec.2

end LocalDensityMass.Manuscript.Section08
