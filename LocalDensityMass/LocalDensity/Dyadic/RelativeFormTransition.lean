import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.RelativeFormChartJet
import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.RelativeFormSmallCylinder
import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.RelativeFormLinearBall
import LocalDensityMass.LocalDensity.Dyadic.RelativeFormPieceMass
import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.GramRelativeMeasureTransport
import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.CylinderWeight

noncomputable section

namespace LocalDensityMass.Manuscript.Section08

open FiniteExtension MeasureTheory MeasureTheory.Measure Set Metric Filter Function TopologicalSpace
open scoped BigOperators ENNReal NNReal Matrix.Norms.Elementwise Topology

universe u

local instance finalTransitionPrime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
variable (K : Type u) [Field K] [Algebra ℚ_[2] K] [FiniteDimensional ℚ_[2] K]
local instance finalTransitionCharZero : CharZero K := charZero K
local instance finalTransitionNormed : NontriviallyNormedField K := normedFieldStructure K
local instance finalTransitionUltra : IsUltrametricDist K := ultrametric K
local instance finalTransitionProper : ProperSpace K := proper K
local instance finalTransitionDVR : IsDiscreteValuationRing (Integers K) := (integer_facts K).2.1
local instance finalTransitionFintype : Fintype (Residue K) := residueFintype K
local instance finalTransitionCharTwo : CharP (Residue K) 2 := residue_charTwo K
local instance finalTransitionCompact : CompactSpace (Integers K) := NormedDyadicField.integer_compact K
local instance finalTransitionComplete : IsAdicComplete (IsLocalRing.maximalIdeal (Integers K)) (Integers K) :=
  integer_isAdicComplete K
local instance finalTransitionFieldComplete : CompleteSpace K := complete_field K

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

local instance finalTransitionMeas : MeasurableSpace X := choIntegralBorel L D

variable [MeasurableSpace (Matrix (Fin n) (Fin n) K)]
  [BorelSpace (Matrix (Fin n) (Fin n) K)]
  [MeasurableSpace (Fin (orthogonalDimension n) → K)]
  [BorelSpace (Fin (orthogonalDimension n) → K)]
  [MeasurableSpace (BasedLattice.GramUpperIndex n → K)]
  [BorelSpace (BasedLattice.GramUpperIndex n → K)]
  [MeasurableSpace (RelativeGramIsometryPoints K L)]
  [BorelSpace (RelativeGramIsometryPoints K L)]

variable (m : ℕ) (hm : L.geometricDilatationStage_identityDefect (base K) 0 ≤ m)


variable (μM : Measure (Matrix (Fin n) (Fin n) K)) [μM.IsAddHaarMeasure]
  (μW : Measure (Fin (orthogonalDimension n) → K)) [μW.IsAddHaarMeasure]
  (μU : Measure (BasedLattice.GramUpperIndex n → K)) [μU.IsAddHaarMeasure]

set_option maxHeartbeats 800000 in
/-- Compare one small cylinder in the ball chart, using the Haar
weight of its first jet and the normalized depth of its parameters. -/
theorem choFinal_mass_on_piece
    (C₀ : RelativeCover K L μM μW μU) (i : Fin C₀.relative.2.size)
    (g : G) (hr : 0 < C₀.relative.2.radius i) (hc : C₀.relative.2.centre i = J g.val)
    (hPiece : C₀.relative.2.pieces i = {x : G | J x.val ∈ closedBall (J g.val) (C₀.relative.2.radius i)})
    (hMaps : MapsTo (C₀.relative.2.coordinates i) (C₀.relative.2.pieces i) (C₀.relative.2.tangent_image i)) :
    ∃ k : ℕ, ∃ p : C →ₐ[A] R (k + 1),
      gramRelativeMeasure K L m hm C₀.relative.1 {x : X | gramReduction L D k x = p} =
        (((Nat.card (Residue K) : ℝ≥0) ^ L.physicalLatticeExponent D : ℝ≥0) : ℝ≥0∞) *
        ENNReal.ofReal (((Nat.card (Residue K) : ℝ) ^ ((k + 1) * d))⁻¹) := by
  classical
  let P := C₀.relative.2
  let x := (gramMeasurableEquiv K L m hm) g
  let p := gramReduction L D 0 x
  obtain ⟨c, h0⟩ := gramCylinderAlgebraicChart_exists K L m hm 0 p ⟨x, rfl⟩
  obtain ⟨hf0, hfDer, e, hφ, hφ0, hWeight⟩ :=
    choFinal_chart_jet K L m hm μM μW μU C₀ i g hr hc c h0
  obtain ⟨a, hSub, himage⟩ := choFinal_small_cylinder_image K L m hm μM μW μU
    C₀ i g hr hPiece c h0 e hf0 hfDer.continuousAt hφ hφ0
  let s : Set G := (gramMeasurableEquiv K L m hm) ⁻¹' {y : X | gramReduction L D a y = gramReduction L D a x}
  let ball₀ := closedBall (0 : W) ‖((π : A) : K) ^ a‖
  have hs : MeasurableSet s := (gramMeasurableEquiv K L m hm).measurable (gramCylinder_measurable K L a _)
  have htt : MeasurableSet (e '' ball₀) := by
    rw [e.image_eq_preimage_symm]; exact e.symm.continuous.measurable measurableSet_closedBall
  have hSubset := choFinal_piece_subset_mass K L μM μW μU C₀ i s hs hSub _ htt himage
    (fun g hg g' hg' h => (C₀.recover_coordinates i g hg).symm.trans
      ((congrArg (C₀.recover i) h).trans (C₀.recover_coordinates i g' hg')))
    (by rw [← himage]; exact image_subset_iff.mpr fun y hy => hMaps (hSub hy))
  refine ⟨a, gramReduction L D a x, ?_⟩
  rw [gramRelativeMeasure, (gramMeasurableEquiv K L m hm).map_apply]
  change C₀.relative.1 s = _
  rw [hSubset, choFinal_linear_ball_mass K μW (gramCylinder_unitBall_measure K L P) e a,
    ← mul_assoc, hWeight, mul_assoc]
  have hqR : 0 < (Nat.card (Residue K) : ℝ) := by exact_mod_cast (Nat.card_pos (α := Residue K))
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg hqR.le _)), ← mul_inv, ← pow_add]
  rw [show 1 * d + a * d = (a + 1) * d by rw [add_mul]; omega]

end LocalDensityMass.Manuscript.Section08
