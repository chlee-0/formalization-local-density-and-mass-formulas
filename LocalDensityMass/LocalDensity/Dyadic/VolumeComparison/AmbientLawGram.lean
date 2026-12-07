import LocalDensityMass.LocalDensity.Dyadic.AmbientChangeOfVariables
import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.AmbientMixedGram
import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.AmbientGramRectangles
import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.AmbientLinearGram
import Mathlib.Topology.MetricSpace.Ultra.Pi

/-! The closed-ball Haar laws for the mixed Gram chart in the volume
comparison of Cho, Theorem 3.25. -/

noncomputable section

open MeasureTheory Metric Set
open scoped Matrix.Norms.Elementwise ENNReal

namespace LocalDensityMass.Manuscript.Section08

open FiniteExtension GramTubeSupport
open LocalDensity (dvrCoordinateLattice)
open LocalDensity.Odd.GramTransverseCoordinates (gramTubeTargetLattice)

universe u

local instance choGramAmbientPrime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
variable (K : Type u) [Field K] [Algebra ℚ_[2] K] [FiniteDimensional ℚ_[2] K]
local instance choGramAmbientNormed : NontriviallyNormedField K := normedFieldStructure K
local instance choGramAmbientCharZero : CharZero K := charZero K
local instance choGramAmbientUltra : IsUltrametricDist K := ultrametric K
local instance choGramAmbientProper : ProperSpace K := proper K

variable {n : ℕ} (L : BasedLattice (Integers K) K n)
local notation "A" => Integers K
local notation "M" => Matrix (Fin n) (Fin n) K
local notation "I" => Fin (orthogonalDimension n)
local notation "U" => BasedLattice.GramUpperIndex n
local notation "W" => I → K
local notation "V" => U → K
local notation "J" => RingHom.mapMatrix (m := Fin n) (Subring.subtype (Integers K))
local notation "S" => J L.gram

local instance choGramAmbientMatrixUltra : IsUltrametricDist M :=
  inferInstanceAs (IsUltrametricDist (Fin n → Fin n → K))

local instance choGramAmbientMatrixProper : ProperSpace M :=
  inferInstanceAs (ProperSpace (Fin n → Fin n → K))

variable [mM : MeasurableSpace (Matrix (Fin n) (Fin n) K)]
  [bM : BorelSpace (Matrix (Fin n) (Fin n) K)]
  [MeasurableSpace (Fin (orthogonalDimension n) → K)] [BorelSpace (Fin (orthogonalDimension n) → K)]
  [MeasurableSpace (BasedLattice.GramUpperIndex n → K)]
  [BorelSpace (BasedLattice.GramUpperIndex n → K)]

private theorem centre_error_eq_zero (g : RelativeGramIsometryPoints K L) :
    gramError S (J g.val) = 0 := by
  have hg := congrArg J g.property
  rw [map_mul, map_mul] at hg
  change (J g.val).transpose * S * J g.val = S at hg
  exact sub_eq_zero.mpr hg

/-- Local analytic fields at a centre in the Gram fibre. The cover
supplies the tangent-coordinate jet and its identification with the
invertible mixed derivative, and the tangent image on the zero slice. -/
theorem gram_ambientFields
    (g : RelativeGramIsometryPoints K L) (t : M → W) (t' : M →L[K] W)
    (ht : HasStrictFDerivAt t t' (J g.val))
    (D : M ≃L[K] W × V)
    (hJet : D.toContinuousLinearMap = choGramMixedJet K S (J g.val) t')
    (order : I ⊕ U ≃ Fin n × Fin n) (a : Kˣ)
    (ha : (a : K) =
      ((Matrix.stdBasis K (Fin n) (Fin n)).reindex order.symm).det
        (fun p => D.symm
          (Sum.elim (fun j => (Pi.single j 1, 0)) (fun j => (0, Pi.single j 1)) p)))
    (μM : Measure M) (μW : Measure W) (μV : Measure V)
    [hHaarM : μM.IsAddHaarMeasure] [μW.IsAddHaarMeasure] [μV.IsAddHaarMeasure]
    (hM : μM (gramTubeTargetLattice n A : Set M) = 1)
    (hW : μW (dvrCoordinateLattice (ι := I) A : Set W) = 1)
    (hV : μV (dvrCoordinateLattice (ι := U) A : Set V) = 1) :
    let f := choGramMixed K S (J g.val) t
    HasStrictFDerivAt f D.toContinuousLinearMap (J g.val) ∧ f (J g.val) = 0 ∧
    Measure.map D μM = (distribHaarChar K a : ℝ≥0∞) • μW.prod μV ∧
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ r : ℝ, 0 < r → r ≤ ρ →
      let ball := closedBall (J g.val) r
      let image := D '' closedBall 0 r
      ball ⊆ (gramTubeTargetLattice n A : Set M) ∧
      (∀ X ∈ ball, (f X).2 = fun p => (X.transpose * S * X - S) p.val.1 p.val.2) ∧
      BijOn f ball image ∧ AEMeasurable f (μM.restrict ball) ∧
      Measure.map f (μM.restrict ball) = (Measure.map D μM).restrict image ∧
      ∀ T : Set W, (∀ w ∈ T, (w, (0 : V)) ∈ image) →
        ∃ d : ℕ, ∀ s : ℕ, d ≤ s → T ×ˢ relativeGramErrorBall K (n := n) s ⊆ image := by
  intro f
  have hg := centre_error_eq_zero K L g
  have hf : HasStrictFDerivAt f D.toContinuousLinearMap (J g.val) := by
    rw [hJet]
    exact choGramMixed_strictDerivative K S (J g.val) t t' hg ht
  have hzero : f (J g.val) = 0 := choGramMixed_centred K S (J g.val) t hg
  have bTarget : BorelSpace (W × V) := inferInstance
  obtain ⟨ρ, hρ, hball⟩ :=
    @choAmbient_strict K M (W × V) _ (inferInstance : NormedAddCommGroup M)
      _ _ _ mM bM (inferInstance : NormedAddCommGroup (W × V)) _ _ bTarget
      μM hHaarM f D (J g.val) hf hzero
  refine ⟨hf, hzero, choGram_linear_law K order D a ha μM μW μV hM hW hV,
    min ρ 1, lt_min hρ zero_lt_one, fun r hr hradius => ?_⟩
  obtain ⟨hbij, hmeas, hmap⟩ := hball r hr.le (hradius.trans (min_le_left _ _))
  exact ⟨choGram_ambient_integral K g.val r (hradius.trans (min_le_right _ _)),
    fun X _ => choGramMixed_normal K S (J g.val) t X,
    hbij, hmeas, hmap, fun T hT => choGram_rectangle_inside K D r hr T hT⟩

end LocalDensityMass.Manuscript.Section08
