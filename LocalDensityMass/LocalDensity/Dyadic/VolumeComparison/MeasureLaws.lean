import LocalDensityMass.LocalDensity.Dyadic.Cover
import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.RelativeMeasureFinite
import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.RelativeMeasureInvariant

/-! The common measure on the smooth integral model is finite and left invariant. -/

noncomputable section

namespace LocalDensityMass.Manuscript.Section08

open FiniteExtension MeasureTheory Set
open scoped ENNReal Matrix.Norms.Elementwise
open LocalDensity (dvrCoordinateLattice)
open LocalDensity.Odd.GramTransverseCoordinates (gramTubeTargetLattice)

universe u

local instance actualMeasurePrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
variable (K : Type u) [Field K] [Algebra ℚ_[2] K] [FiniteDimensional ℚ_[2] K]
local instance actualMeasureCharZero : CharZero K := charZero K
local instance actualMeasureNormed : NontriviallyNormedField K := normedFieldStructure K
local instance actualMeasureUltra : IsUltrametricDist K := ultrametric K
local instance actualMeasureProper : ProperSpace K := proper K
local instance actualMeasureDVR : IsDiscreteValuationRing (Integers K) := (integer_facts K).2.1
local instance actualMeasureResidueFintype : Fintype (Residue K) := residueFintype K
local instance actualMeasureResidueCharTwo : CharP (Residue K) 2 := residue_charTwo K
local instance actualMeasureAdicComplete :
    IsAdicComplete (IsLocalRing.maximalIdeal (Integers K)) (Integers K) := integer_isAdicComplete K

variable {n : ℕ} (L : BasedLattice (Integers K) K n)

local notation "A" => Integers K
local notation "D" => base K
local notation "X" => (L.wholeRhoFibreRing D →ₐ[A] A)
local notation "G" => RelativeGramIsometryPoints K L
local notation "M" => Matrix (Fin n) (Fin n) K
local notation "W" => (Fin (orthogonalDimension n) → K)
local notation "Upper" => BasedLattice.GramUpperIndex n
local notation "U" => (Upper → K)

local instance actualMeasureMeasurable : MeasurableSpace X := choIntegralBorel L D

variable [MeasurableSpace (Matrix (Fin n) (Fin n) K)]
  [BorelSpace (Matrix (Fin n) (Fin n) K)]
  [MeasurableSpace (Fin (orthogonalDimension n) → K)]
  [BorelSpace (Fin (orthogonalDimension n) → K)]
  [MeasurableSpace (BasedLattice.GramUpperIndex n → K)]
  [BorelSpace (BasedLattice.GramUpperIndex n → K)]
  [MeasurableSpace (RelativeGramIsometryPoints K L)]
  [BorelSpace (RelativeGramIsometryPoints K L)]

/-- The finite partition gives finiteness of the transported relative-form measure. -/
theorem gramRelativeMeasure_isFinite
    (m : ℕ) (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
    (μM : Measure M) (μW : Measure W) [μW.IsAddHaarMeasure] (μU : Measure U)
    (C : RelativeCover K L μM μW μU) :
    IsFiniteMeasure (gramRelativeMeasure K L m hm C.relative.1) :=
  choRelativeMeasure_isFiniteMeasure_of_cover K L m hm μM μW μU C.relative.1 C.relative.2

/-- Left invariance follows by recovery of the isometry on every chart piece. -/
theorem gramRelativeMeasure_leftInvariant
    (m : ℕ) (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
    (μM : Measure M) [μM.IsAddHaarMeasure]
    (hM : μM (gramTubeTargetLattice n A : Set M) = 1)
    (μW : Measure W) (μU : Measure U) [μU.IsAddHaarMeasure] [SFinite μU]
    (hU : μU (dvrCoordinateLattice (ι := Upper) A : Set U) = 1)
    (C : RelativeCover K L μM μW μU) :
    ∀ g : X, MeasurePreserving (L.densityStageLeftEquiv D m hm A g)
      (gramRelativeMeasure K L m hm C.relative.1)
      (gramRelativeMeasure K L m hm C.relative.1) := by
  let r₀ := dyadicGramRelativeTubeValuation K L + 2 * (base K).ramificationIndex + 1
  let r := max r₀ C.relative.2.depth
  have hr : r₀ ≤ r := le_max_left _ _
  refine relativeMeasure_leftInvariant K L m hm μM hM μW μU hU
    C.relative.1 C.relative.2 r hr (le_max_right _ _) C.recover C.recover_measurable
    C.recover_coordinates ?_
  intro i x hx
  change C.recover i ((C.relative.2.mixed i
    (RingHom.mapMatrix (m := Fin n) (Subring.subtype A) x.val)).1) =
      (dyadicGramRelativeTubeProduct K L r hr x).1
  rw [C.tube_coordinates i r hr x]
  exact C.recover_coordinates i _ hx

end LocalDensityMass.Manuscript.Section08
