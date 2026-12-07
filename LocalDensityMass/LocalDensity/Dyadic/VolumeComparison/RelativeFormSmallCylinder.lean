import LocalDensityMass.LocalDensity.Dyadic.RelativeFormCenteredParameter
import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.RelativeFormSmallBall
import LocalDensityMass.LocalDensity.Dyadic.RelativeFormRestrictedImage
import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.IntegralBall
import LocalDensityMass.LocalDensity.Dyadic.Cover
import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.CylinderAnalyticChart
import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.DyadicGramTubeIntegral

noncomputable section

namespace LocalDensityMass.Manuscript.Section08

open FiniteExtension MeasureTheory MeasureTheory.Measure Set Metric Filter Function TopologicalSpace GramTubeSupport
open scoped BigOperators ENNReal NNReal Matrix.Norms.Elementwise Topology

universe u

local instance finalSmallCylinderPrime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
variable (K : Type u) [Field K] [Algebra ℚ_[2] K] [FiniteDimensional ℚ_[2] K]
local instance finalSmallCylinderCharZero : CharZero K := charZero K
local instance finalSmallCylinderNormed : NontriviallyNormedField K := normedFieldStructure K
local instance finalSmallCylinderUltra : IsUltrametricDist K := ultrametric K
local instance finalSmallCylinderProper : ProperSpace K := proper K
local instance finalSmallCylinderDVR : IsDiscreteValuationRing (Integers K) := (integer_facts K).2.1
local instance finalSmallCylinderFintype : Fintype (Residue K) := residueFintype K
local instance finalSmallCylinderCharTwo : CharP (Residue K) 2 := residue_charTwo K
local instance finalSmallCylinderCompact : CompactSpace (Integers K) := NormedDyadicField.integer_compact K
local instance finalSmallCylinderComplete : IsAdicComplete (IsLocalRing.maximalIdeal (Integers K)) (Integers K) :=
  integer_isAdicComplete K
local instance finalSmallCylinderFieldComplete : CompleteSpace K := complete_field K

variable {n : ℕ} (L : BasedLattice (Integers K) K n)

local notation "A" => Integers K
local notation "D" => base K
local notation "C" => L.wholeRhoFibreRing D
local notation "X" => (C →ₐ[A] A)
local notation "R" => CongruenceRing (DyadicBase.uniformizer D)
local notation "d" => orthogonalDimension n
local notation "V" => (Fin d → A)
local notation "W" => (Fin d → K)
local notation "U" => (BasedLattice.GramUpperIndex n → K)
local notation "M" => Matrix (Fin n) (Fin n) K
local notation "G" => RelativeGramIsometryPoints K L
local notation "π" => DyadicBase.uniformizer D
local notation "J" => RingHom.mapMatrix (m := Fin n) (Subring.subtype A)

local instance finalSmallCylinderMeas : MeasurableSpace X := choIntegralBorel L D

variable [MeasurableSpace (Matrix (Fin n) (Fin n) K)]
  [BorelSpace (Matrix (Fin n) (Fin n) K)]
  [MeasurableSpace (Fin (orthogonalDimension n) → K)]
  [BorelSpace (Fin (orthogonalDimension n) → K)]
  [MeasurableSpace (BasedLattice.GramUpperIndex n → K)]
  [BorelSpace (BasedLattice.GramUpperIndex n → K)]
  [MeasurableSpace (RelativeGramIsometryPoints K L)]
  [BorelSpace (RelativeGramIsometryPoints K L)]

variable (m : ℕ) (hm : L.geometricDilatationStage_identityDefect (base K) 0 ≤ m)


variable (μM : Measure (Matrix (Fin n) (Fin n) K)) (μW : Measure (Fin (orthogonalDimension n) → K)) [μW.IsAddHaarMeasure] (μU : Measure (BasedLattice.GramUpperIndex n → K))

set_option maxHeartbeats 800000 in
/-- A sufficiently deep cylinder lies in one physical ball, and its image
under the restricted tangent coordinates is the linear derivative ball. -/
theorem choFinal_small_cylinder_image
    (C₀ : RelativeCover K L μM μW μU) (i : Fin C₀.relative.2.size)
    (g : G) (hr : 0 < C₀.relative.2.radius i)
    (hPiece : C₀.relative.2.pieces i = {y : G | J y.val ∈ closedBall (J g.val) (C₀.relative.2.radius i)})
    (c : GramCylinderAlgebraicChart K L m hm 0 (gramReduction L D 0 ((gramMeasurableEquiv K L m hm) g)))
    (h0 : c.chart 0 = ⟨(gramMeasurableEquiv K L m hm) g, rfl⟩) (e : W ≃L[K] W)
    (hf0 : gramCylinderAnalyticMap K L m hm c 0 = J g.val)
    (hfCont : ContinuousAt (gramCylinderAnalyticMap K L m hm c) 0)
    (hφ : HasStrictFDerivAt
      (fun w => (C₀.relative.2.mixed i (gramCylinderAnalyticMap K L m hm c w)).1)
      e.toContinuousLinearMap 0)
    (hφ0 : (C₀.relative.2.mixed i (gramCylinderAnalyticMap K L m hm c 0)).1 = 0) :
    ∃ a : ℕ,
      let s : Set G := (gramMeasurableEquiv K L m hm) ⁻¹' {y : X | gramReduction L D a y =
        gramReduction L D a ((gramMeasurableEquiv K L m hm) g)}
      s ⊆ C₀.relative.2.pieces i ∧
        C₀.relative.2.coordinates i '' s = e '' closedBall 0 ‖((π : A) : K) ^ a‖ := by
  classical
  let P := C₀.relative.2
  let x := (gramMeasurableEquiv K L m hm) g
  let f := gramCylinderAnalyticMap K L m hm c
  let φ : W → W := fun w => (P.mixed i (f w)).1
  obtain ⟨a, hNear, hb⟩ := choFinal_small_parameter_ball ((π : A) : K)
    (uniformizer_norm_lt_one K) f φ e (P.radius i) hr hfCont hφ hφ0
  let ball₀ := closedBall (0 : W) ‖((π : A) : K) ^ a‖
  let s : Set G := (gramMeasurableEquiv K L m hm) ⁻¹' {y : X | gramReduction L D a y = gramReduction L D a x}
  let param : V → G := fun z => (gramMeasurableEquiv K L m hm).symm (c.chart z).val
  let physical : G → M := fun y => J y.val
  let mixed : M → W := fun Y => (P.mixed i Y).1
  have hParam : param '' {z : V | ∀ j, π ^ a ∣ z j} = s :=
    choFinal_centered_parameter_image K L m hm g c h0 a
  have hBallImage : choCylinderIntegralEmbed K '' {z : V | ∀ j, π ^ a ∣ z j} = ball₀ :=
    choFinal_integral_ball K (n := n) a
  have hf (z : V) : f (choCylinderIntegralEmbed K z) = physical (param z) :=
    gramCylinderAnalyticMap_value K L m hm c z
  have hNearby (w : W) (hw : w ∈ ball₀) (y : G) (hy : physical y = f w) :
      y ∈ P.pieces i := by
    rw [hPiece]
    change dist (physical y) (physical g) ≤ P.radius i
    have hc₀ : f 0 = physical g := hf0
    rw [hy, ← hc₀]
    exact hNear w hw
  have hCoord (y : G) (hy : y ∈ P.pieces i) :
      P.coordinates i y = mixed (physical y) :=
    P.relative_coordinates i y hy
  have hRestr := choFinal_restrict_image param (choCylinderIntegralEmbed K) (P.coordinates i)
    physical f mixed {z : V | ∀ j, π ^ a ∣ z j} s (P.pieces i) ball₀
    hParam hBallImage hf hNearby hCoord
  have himage : P.coordinates i '' s = φ '' ball₀ := hRestr.2
  exact ⟨a, hRestr.1, himage.trans hb⟩

end LocalDensityMass.Manuscript.Section08
