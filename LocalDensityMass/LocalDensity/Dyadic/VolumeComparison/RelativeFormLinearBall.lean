import LocalDensityMass.LocalDensity.Dyadic.RelativeFormBasis
import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.CylinderLinearWeight
import LocalDensityMass.LocalDensity.Dyadic.Density

noncomputable section

namespace LocalDensityMass.Manuscript.Section08

open FiniteExtension MeasureTheory MeasureTheory.Measure Set Metric Filter Function TopologicalSpace
open scoped BigOperators ENNReal NNReal Matrix.Norms.Elementwise Topology

universe u

local instance finalLinearBallPrime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
variable (K : Type u) [Field K] [Algebra ℚ_[2] K] [FiniteDimensional ℚ_[2] K]
local instance finalLinearBallCharZero : CharZero K := charZero K
local instance finalLinearBallNormed : NontriviallyNormedField K := normedFieldStructure K
local instance finalLinearBallUltra : IsUltrametricDist K := ultrametric K
local instance finalLinearBallProper : ProperSpace K := proper K
local instance finalLinearBallDVR : IsDiscreteValuationRing (Integers K) := (integer_facts K).2.1
local instance finalLinearBallFintype : Fintype (Residue K) := residueFintype K
local instance finalLinearBallCharTwo : CharP (Residue K) 2 := residue_charTwo K
local instance finalLinearBallCompact : CompactSpace (Integers K) := NormedDyadicField.integer_compact K
local instance finalLinearBallComplete : IsAdicComplete (IsLocalRing.maximalIdeal (Integers K)) (Integers K) :=
  integer_isAdicComplete K
local instance finalLinearBallFieldComplete : CompleteSpace K := complete_field K

variable {n : ℕ}
local notation "A" => Integers K
local notation "D" => base K
local notation "π" => DyadicBase.uniformizer D
local notation "d" => orthogonalDimension n
local notation "W" => (Fin d → K)

variable [MeasurableSpace (Fin (orthogonalDimension n) → K)]
  [BorelSpace (Fin (orthogonalDimension n) → K)]

set_option maxHeartbeats 800000 in
/-- Multiplying the integral parameters by a uniformizer power contributes
exactly its depth factor to tangent Haar. -/
theorem choFinal_linear_ball_mass (μW : Measure (Fin (orthogonalDimension n) → K)) [μW.IsAddHaarMeasure]
    (hW : μW (closedBall 0 1) = 1) (e : W ≃L[K] W) (a : ℕ) :
    μW (e '' closedBall 0 ‖((π : A) : K) ^ a‖) =
      determinantHaarWeight (LinearMap.det e.toLinearEquiv.toLinearMap) *
        ENNReal.ofReal (((Nat.card (Residue K) : ℝ) ^ (a * d))⁻¹) := by
  classical
  have hp : ((π : A) : K) ≠ 0 := fun h => (base K).uniformizer_irreducible.ne_zero (Subtype.ext h)
  let b : K := ((π : A) : K) ^ a
  have hb : b ≠ 0 := pow_ne_zero _ hp
  let s : W ≃L[K] W := ContinuousLinearEquiv.equivOfInverse
    (b • ContinuousLinearMap.id K W) (b⁻¹ • ContinuousLinearMap.id K W)
    (fun x => by simp [smul_smul, hb]) (fun x => by simp [smul_smul, hb])
  let e' := s.trans e
  have hS : s '' closedBall (0 : W) 1 = closedBall 0 ‖b‖ := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [mem_closedBall, dist_zero_right]
      change ‖b • y‖ ≤ ‖b‖
      rw [norm_smul]
      exact mul_le_of_le_one_right (norm_nonneg _) (by simpa only [mem_closedBall, dist_zero_right] using hy)
    · intro hx
      refine ⟨b⁻¹ • x, ?_, ?_⟩
      · rw [mem_closedBall, dist_zero_right, norm_smul, norm_inv]
        rw [mem_closedBall, dist_zero_right] at hx
        exact (mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr (norm_nonneg _))).trans_eq
          (inv_mul_cancel₀ (norm_ne_zero_iff.mpr hb))
      · change b • (b⁻¹ • x) = x
        simp [smul_smul, hb]
  have hImage : e' '' closedBall (0 : W) 1 = e '' closedBall 0 ‖b‖ := by
    rw [← hS, image_image] <;> rfl
  have hlin := choCylinder_linearImage_weight μW hW e'
  have hdet : e'.toLinearEquiv.toLinearMap = b • e.toLinearEquiv.toLinearMap := by
    apply LinearMap.ext
    intro x
    change e (b • x) = b • e x
    rw [map_smul]
  have hw : determinantHaarWeight (b ^ d) =
      ENNReal.ofReal (((Nat.card (Residue K) : ℝ) ^ (a * d))⁻¹) := by
    simpa [b, ← pow_mul, Algebra.algebraMap_ofSubsemiring_apply] using integralCoframeWeight D (a * d) (1 : Aˣ)
  rw [← hImage, hlin]
  have hd : determinantHaarWeight (LinearMap.det e'.toLinearEquiv.toLinearMap) =
      (distribHaarChar K (Units.mk0 (LinearMap.det e'.toLinearEquiv.toLinearMap)
        e'.toLinearEquiv.isUnit_det'.ne_zero) : ℝ≥0∞) := by
    rw [determinantHaarWeight, dif_neg e'.toLinearEquiv.isUnit_det'.ne_zero]
  rw [← hd]
  rw [hdet, LinearMap.det_smul, Module.finrank_fintype_fun_eq_card, Fintype.card_fin,
    choFinal_weight_mul, hw, mul_comm]


end LocalDensityMass.Manuscript.Section08
