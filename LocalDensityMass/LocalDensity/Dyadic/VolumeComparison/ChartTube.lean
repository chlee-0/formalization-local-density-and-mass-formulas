import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.ChartJet
import LocalDensityMass.LocalDensity.Dyadic.RelativeCoverDisplacement

/-! The tangent coordinate of a tube matrix is that of its isometry factor. -/

noncomputable section

open Metric Set
open scoped Matrix.Norms.Elementwise

namespace LocalDensityMass.Manuscript.Section08

open FiniteExtension

local instance actualTubePrime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
variable (K : Type*) [Field K] [Algebra ℚ_[2] K] [FiniteDimensional ℚ_[2] K]
local instance actualTubeNormed : NontriviallyNormedField K := normedFieldStructure K
local instance actualTubeComplete : CompleteSpace K := complete_field K
local instance actualTubeCharZero : CharZero K := charZero K
local instance actualTubeUltra : IsUltrametricDist K := ultrametric K
local instance actualTubeDVR : IsDiscreteValuationRing (Integers K) := (integer_facts K).2.1
local instance actualTubeResidue : Fintype (Residue K) := residueFintype K
local instance actualTubeResidueChar : CharP (Residue K) 2 := residue_charTwo K

variable {n : ℕ} (L : BasedLattice (Integers K) K n)
local notation "M" => Matrix (Fin n) (Fin n) K
local notation "J" => RingHom.mapMatrix (m := Fin n) (Subring.subtype (Integers K))
local notation "G" => RelativeGramIsometryPoints K L
local notation "T" r => RelativeGramTubePoints K L r
local notation "E" => dyadicGramRelativeTubeProduct K L
local notation "R₀" => (dyadicGramRelativeTubeValuation K L + 2 * DyadicBase.ramificationIndex (base K) + 1)
local notation "raw[" g "]" => choRelativeCoverMixed K L g

local instance actualTubeMatrixUltra : IsUltrametricDist M :=
  inferInstanceAs (IsUltrametricDist (Fin n → Fin n → K))

/-- The analytic correction reads the same isometry factor as the integral tube product. -/
theorem chartMixed_tube_tangent (g : G) (r : ℕ) (hr : R₀ ≤ r) (x : T r) :
    (chartMixed K L g (J x.val)).1 = (raw[g] (J (E r hr x).1.val)).1 := by
  have hProjection : choGramProjection K (J L.gram) (J x.val) = J (E r hr x).1.val := by
    unfold dyadicGramRelativeTubeProduct
    exact choGramProjection_eq_tubeProduct K L hr (gramTube_inverseBound K L).choose_spec.2 x
  change chartTangent K L g (choGramProjection K (J L.gram) (J x.val)) -
    chartTangent K L g (J g.val) =
      chartTangent K L g (J (E r hr x).1.val - J g.val)
  rw [hProjection, map_sub]

/-- At sufficiently deep levels the matrix and the isometry factor lie in the same chart ball. -/
theorem tube_ball_eventually (c : M) {t : ℝ} (ht : 0 < t) :
    ∃ depth : ℕ, ∀ r ≥ depth, ∀ (hr : R₀ ≤ r) (x : T r),
      J (E r hr x).1.val ∈ closedBall c t ↔ J x.val ∈ closedBall c t := by
  obtain ⟨depth, h⟩ := relativeGramTubeProduct_distance_eventually K L ht
  refine ⟨depth, fun r hd hr x => ?_⟩
  have hdist := h r hd hr x
  constructor
  · intro hx
    exact (IsUltrametricDist.dist_triangle_max _ (J (E r hr x).1.val) _).trans (max_le hdist hx)
  · intro hx
    have hdist' : dist (J (E r hr x).1.val) (J x.val) ≤ t := by
      rw [dist_comm]
      exact hdist
    exact (IsUltrametricDist.dist_triangle_max _ (J x.val) _).trans (max_le hdist' hx)

end LocalDensityMass.Manuscript.Section08
