import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.GramTubeAction
import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.GramTubeMeasure
import LocalDensityMass.LocalDensity.Odd.GramTransverseIsometryTranslation

/-! Left invariance of the normalized tube projection in the Cho comparison
of `eq:smooth-model-density`. -/

noncomputable section

namespace LocalDensityMass.Manuscript.Section08

open FiniteExtension MeasureTheory Set
open scoped ENNReal Matrix.Norms.Elementwise
open LocalDensity.Odd.GramTransverseCoordinates
  (gramTubeTargetLattice leftMulContinuousAddEquiv map_leftMul_addHaar_eq)

universe u

local instance gramTubeInvariantPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
variable (K : Type u) [Field K] [Algebra ℚ_[2] K] [FiniteDimensional ℚ_[2] K]
local instance gramTubeInvariantCharZero : CharZero K := charZero K
local instance gramTubeInvariantNormed : NontriviallyNormedField K := normedFieldStructure K
local instance gramTubeInvariantUltra : IsUltrametricDist K := ultrametric K
local instance gramTubeInvariantProper : ProperSpace K := proper K
local instance gramTubeInvariantDVR : IsDiscreteValuationRing (Integers K) := (integer_facts K).2.1
local instance gramTubeInvariantResidueFintype : Fintype (Residue K) := residueFintype K
local instance gramTubeInvariantResidueCharTwo : CharP (Residue K) 2 := residue_charTwo K

variable {n : ℕ} (L : BasedLattice (Integers K) K n)

local notation "A" => Integers K
local notation "G" => RelativeGramIsometryPoints K L
local notation "M" => Matrix (Fin n) (Fin n) K
local notation "P" => NaiveOrthogonal.Point L.gram A
local notation "J" => RingHom.mapMatrix (m := Fin n) (Subring.subtype A)

private theorem image_preimage_of_equivariant
    {α β γ : Type*} (a : β → β) (b : α ≃ α) (f : γ → γ)
    (j : α → β) (q : α → γ)
    (hj : ∀ x, a (j x) = j (b x)) (hq : ∀ x, q (b x) = f (q x)) (s : Set γ) :
    a '' (j '' (q ⁻¹' (f ⁻¹' s))) = j '' (q ⁻¹' s) := by
  rw [← image_comp, show a ∘ j = j ∘ b from funext hj, image_comp]
  congr 1
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    change q (b y) ∈ s
    rw [hq]
    exact hy
  · intro hx
    refine ⟨b.symm x, ?_, b.apply_symm_apply x⟩
    change f (q (b.symm x)) ∈ s
    rwa [← hq, b.apply_symm_apply]

private theorem gramIntegers_isOpen : IsOpen (A : Set K) := by
  have hball : (A : Set K) = Metric.closedBall 0 1 := by
    ext x
    change x ∈ A ↔ dist x 0 ≤ 1
    rw [NormedDyadicField.integer_mem_iff K x, dist_zero_right]
  rw [hball]
  exact IsUltrametricDist.isOpen_closedBall 0 one_ne_zero

variable [MeasurableSpace (Matrix (Fin n) (Fin n) K)]

private theorem gramAmbient_left_image_mass [BorelSpace M]
    (μM : Measure M) [μM.IsAddHaarMeasure]
    (hM : μM (gramTubeTargetLattice n A : Set M) = 1)
    (p : P) (s : Set M) :
    μM ((fun Y : M => J p.matrix * Y) '' s) = μM s := by
  have hgh : J p.matrix * J p.inverse = 1 := by rw [← map_mul, p.mul_inverse, map_one]
  have hhg : J p.inverse * J p.matrix = 1 := by rw [← map_mul, p.inverse_mul, map_one]
  let a : M ≃ᵐ M := (leftMulContinuousAddEquiv _ _ hgh hhg).toHomeomorph.toMeasurableEquiv
  have hmap : Measure.map a μM = μM :=
    map_leftMul_addHaar_eq A (gramIntegers_isOpen K) μM hM _ _ hgh hhg
      (fun i j => (p.matrix i j).property) (fun i j => (p.inverse i j).property)
  change μM (a '' s) = μM s
  calc
    μM (a '' s) = (Measure.map a μM) (a '' s) := congrArg (fun ν : Measure M => ν (a '' s)) hmap.symm
    _ = μM s := by rw [a.map_apply, a.injective.preimage_image]

variable [MeasurableSpace (RelativeGramIsometryPoints K L)]

/-- Left multiplication on the Gram fibre preserves the measure obtained
from matrix Haar by the normalized projection of the tube. -/
theorem gramTubeRelativeMeasure_measurePreserving [BorelSpace M] [BorelSpace G]
    (μM : Measure M) [μM.IsAddHaarMeasure]
    (hM : μM (gramTubeTargetLattice n A : Set M) = 1)
    (r : ℕ) (hr : dyadicGramRelativeTubeValuation K L + 2 * (base K).ramificationIndex + 1 ≤ r)
    (p : P) :
    MeasurePreserving (gramGramLeftEquiv K L p)
      (gramTubeRelativeMeasure K L μM r hr) (gramTubeRelativeMeasure K L μM r hr) := by
  let f : G ≃ G := gramGramLeftEquiv K L p
  let j : RelativeGramTubePoints K L r → M := gramTubeInclusion K L r
  let q : RelativeGramTubePoints K L r → G :=
    fun x => (dyadicGramRelativeTubeProduct K L r hr x).1
  have hf : Measurable f := (continuous_gramGramLeftEquiv K L p).measurable
  refine ⟨hf, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply hf hs, gramTubeRelativeMeasure_apply K L μM r hr (hf hs),
    gramTubeRelativeMeasure_apply K L μM r hr hs]
  have himage :
      (fun Y : M => J p.matrix * Y) '' (j '' (q ⁻¹' (f ⁻¹' s))) = j '' (q ⁻¹' s) :=
    image_preimage_of_equivariant _ (gramTubeLeftEquiv K L r p) f j q
      (fun x => (map_mul J p.matrix x.val).symm) (dyadicGramRelativeTubeProjection_left K L r hr p) s
  have hmass : μM (j '' (q ⁻¹' (f ⁻¹' s))) = μM (j '' (q ⁻¹' s)) :=
    (gramAmbient_left_image_mass K L μM hM p (j '' (q ⁻¹' (f ⁻¹' s)))).symm.trans
      (congrArg (fun t : Set M => μM t) himage)
  exact congrArg
    (fun c : ℝ≥0∞ => (Nat.card (Residue K) : ℝ≥0∞) ^ (r * (n * (n + 1) / 2)) * c) hmass

end LocalDensityMass.Manuscript.Section08
