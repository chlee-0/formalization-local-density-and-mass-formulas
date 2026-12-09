import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.RelativeFormJet
import LocalDensityMass.LocalDensity.Dyadic.Cover
import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.GramBorelComparison
import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.CylinderCoframe
import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.RelativeFormNormalJet

noncomputable section

namespace LocalDensityMass.Manuscript.Section08

open FiniteExtension MeasureTheory MeasureTheory.Measure Set Metric Filter Function TopologicalSpace
open scoped BigOperators ENNReal NNReal Matrix.Norms.Elementwise Topology

universe u

local instance finalChartJetPrime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
variable (K : Type u) [Field K] [Algebra ℚ_[2] K] [FiniteDimensional ℚ_[2] K]
local instance finalChartJetCharZero : CharZero K := charZero K
local instance finalChartJetNormed : NontriviallyNormedField K := normedFieldStructure K
local instance finalChartJetUltra : IsUltrametricDist K := ultrametric K
local instance finalChartJetProper : ProperSpace K := proper K
local instance finalChartJetDVR : IsDiscreteValuationRing (Integers K) := (integer_facts K).2.1
local instance finalChartJetFintype : Fintype (Residue K) := residueFintype K
local instance finalChartJetCharTwo : CharP (Residue K) 2 := residue_charTwo K
local instance finalChartJetCompact : CompactSpace (Integers K) := NormedDyadicField.integer_compact K
local instance finalChartJetComplete : IsAdicComplete (IsLocalRing.maximalIdeal (Integers K)) (Integers K) :=
  integer_isAdicComplete K
local instance finalChartJetFieldComplete : CompleteSpace K := complete_field K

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

local instance finalChartJetMeas : MeasurableSpace X := choIntegralBorel L D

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
/-- The centred algebraic chart and the mixed chart have a tangent
transition with the Haar weight of the scaled integral coframe. -/
theorem choFinal_chart_jet
    (C₀ : RelativeCover K L μM μW μU) (i : Fin C₀.relative.2.size)
    (g : G) (hr : 0 < C₀.relative.2.radius i) (hc : C₀.relative.2.centre i = J g.val)
    (c : GramCylinderAlgebraicChart K L m hm 0 (gramReduction L D 0 ((gramMeasurableEquiv K L m hm) g)))
    (h0 : c.chart 0 = ⟨(gramMeasurableEquiv K L m hm) g, rfl⟩) :
    let f := gramCylinderAnalyticMap K L m hm c
    let φ : W → W := fun w => (C₀.relative.2.mixed i (f w)).1
    f 0 = J g.val ∧ HasStrictFDerivAt f (fderiv K f 0) 0 ∧
      ∃ e : W ≃L[K] W, HasStrictFDerivAt φ e.toContinuousLinearMap 0 ∧ φ 0 = 0 ∧
        (distribHaarChar K (C₀.relative.2.relative_coefficient i) : ℝ≥0∞) *
          determinantHaarWeight (LinearMap.det e.toLinearEquiv.toLinearMap) =
            (((Nat.card (Residue K) : ℝ≥0) ^ L.physicalLatticeExponent D : ℝ≥0) : ℝ≥0∞) *
            ENNReal.ofReal (((Nat.card (Residue K) : ℝ) ^ (1 * d))⁻¹) := by
  classical
  intro f φ
  let P := C₀.relative.2
  have hf (z : V) : f (choCylinderIntegralEmbed K z) =
      J ((gramMeasurableEquiv K L m hm).symm (c.chart z).val).val :=
    gramCylinderAnalyticMap_value K L m hm c z
  have hEmbed0 : choCylinderIntegralEmbed K (0 : V) = 0 := by
    funext j; exact map_zero _
  have hf0 : f 0 = J g.val := by rw [← hEmbed0, hf, h0]; exact congrArg (fun y : G => J y.val) ((gramMeasurableEquiv K L m hm).symm_apply_apply g)
  have hfDer : HasStrictFDerivAt f (fderiv K f 0) 0 := by
    rw [← hEmbed0]
    exact (gramCylinderAnalyticMap_analyticAt K L m hm c 0).hasStrictFDerivAt
  let B := P.derivative i
  let F := fderiv K f 0
  let gp := NaiveOrthogonal.Point.mapHom L.gram (Algebra.ofId A K) (relativeGramNaivePointEquiv L g)
  have hgp : gp.matrix = J g.val := rfl
  have hNor := choFinal_normalJet K L gp B (P.mixed i) (P.radius i) hr
    (by rw [hgp, ← hc]; exact P.strict_derivative i)
    (fun Y hY => P.ambient_normal i Y (by rwa [hc, ← hgp]))
  obtain ⟨b, hb⟩ := gramCylinderAnalyticMap_basis K L m hm c 0
  let v : Fin d → gramStableTangent K L := fun j => gramCoframeScale L D 1 (b j)
  have hT : ∀ j, F (Pi.single j 1) =
      gp.matrix * (L.physicalStableMatrixMap D (v j).val).map (algebraMap A K) := by
    intro j
    have h := hb j
    rw [hEmbed0] at h
    change F (Pi.single j 1) =
      f 0 * (L.physicalStableMatrixMap D (v j).val).map (algebraMap A K) at h
    exact h.trans (congrArg
      (fun Y : M => Y * (L.physicalStableMatrixMap D (v j).val).map (algebraMap A K))
      (hf0.trans hgp.symm))
  have hw := gramCoframe_relativeWeight_scaledBasis K L m hm 1 b
  have hq : 0 < Nat.card (Residue K) := Nat.card_pos
  have hWne : gramDeterminantWeight K (gramRelativeCoefficient K L m hm v) ≠ 0 := by
    change gramDeterminantWeight K (gramRelativeCoefficient K L m hm
      (fun j => gramCoframeScale L D 1 (b j))) ≠ 0
    rw [hw]
    exact mul_ne_zero (ENNReal.coe_ne_zero.mpr (zpow_ne_zero _ (by exact_mod_cast hq.ne')))
      (ENNReal.ofReal_pos.mpr (inv_pos.mpr (pow_pos (by exact_mod_cast hq) _))).ne'
  obtain ⟨e, he, hWeight⟩ := choFinal_jet_equiv K L m hm P.entry_order gp B F
    (P.relative_coefficient i) (P.coefficient_eq i) hNor v hT hWne
  have hφ : HasStrictFDerivAt φ e.toContinuousLinearMap 0 := by
    rw [he]
    have hB : HasStrictFDerivAt (P.mixed i) B.toContinuousLinearMap (f 0) := by
      rw [hf0, ← hc]; exact P.strict_derivative i
    exact (hB.comp 0 hfDer).fst
  have hφ0 : φ 0 = 0 := by
    change (P.mixed i (f 0)).1 = _
    rw [hf0, ← hc, P.centred i] <;> rfl
  exact ⟨hf0, hfDer, e, hφ, hφ0, hWeight.trans hw⟩

end LocalDensityMass.Manuscript.Section08
