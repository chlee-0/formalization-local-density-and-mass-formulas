import LocalDensityMass.Foundations.LocalFields.FiniteExtension
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Topology.MetricSpace.Ultra.Pi

/-! Field-valued evaluation of the localized étale coordinate family.
The integral coordinates constitute an open set in the local field. -/

noncomputable section

namespace LocalDensityMass.Manuscript.Section08

open FiniteExtension Filter Metric Set Function
open scoped Topology

universe u

local instance choIntegralCoordinatesPrime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
variable (K : Type u) [Field K] [Algebra ℚ_[2] K] [FiniteDimensional ℚ_[2] K]
local instance choIntegralCoordinatesCharZero : CharZero K := charZero K
local instance choIntegralCoordinatesNormed : NontriviallyNormedField K := normedFieldStructure K
local instance choIntegralCoordinatesUltra : IsUltrametricDist K := ultrametric K

local notation "A₀" => Integers K

/-- The integral coordinates included in the local field. -/
def choCylinderIntegralEmbed {d : ℕ} (z : Fin d → A₀) : Fin d → K :=
  fun j => algebraMap A₀ K (z j)

/-- The integral coordinate retraction, with an irrelevant default outside
the corresponding integral coordinate. -/
def choCylinderIntegralRetract {d : ℕ} (w : Fin d → K) : Fin d → A₀ := by
  classical
  exact fun j => if h : w j ∈ A₀ then ⟨w j, h⟩ else 0

@[simp]
theorem choCylinderIntegralRetract_embed {d : ℕ} (z : Fin d → A₀) :
    choCylinderIntegralRetract K (choCylinderIntegralEmbed K z) = z := by
  classical
  funext j
  change (if h : (z j : K) ∈ A₀ then (⟨(z j : K), h⟩ : A₀) else 0) = z j
  rw [dif_pos (z j).property]

/-- The embedded integral unit ball is open in the nonarchimedean
field. The retraction agrees locally with its inverse coordinates. -/
theorem choCylinderIntegralRetract_eventually {d : ℕ} (z : Fin d → A₀) :
    ∀ᶠ w in 𝓝 (choCylinderIntegralEmbed K z),
      choCylinderIntegralEmbed K (choCylinderIntegralRetract K w) = w := by
  classical
  have hOpen : IsOpen (closedBall (0 : Fin d → K) 1) :=
    IsUltrametricDist.isOpen_closedBall _ one_ne_zero
  have hMem : choCylinderIntegralEmbed K z ∈ closedBall (0 : Fin d → K) 1 := by
    rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro j
    exact (NormedDyadicField.integer_mem_iff K _).mp (z j).property
  filter_upwards [hOpen.mem_nhds hMem] with w hw
  rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one] at hw
  funext j
  have hi : w j ∈ A₀ := (NormedDyadicField.integer_mem_iff K _).mpr (hw j)
  have hret : choCylinderIntegralRetract K w j = (⟨w j, hi⟩ : A₀) := by
    change (if h : w j ∈ A₀ then (⟨w j, h⟩ : A₀) else 0) = _
    rw [dif_pos hi]
  change algebraMap A₀ K (choCylinderIntegralRetract K w j) = w j
  rw [hret] <;> rfl

theorem choCylinderIntegralRetract_continuousAt {d : ℕ} (z : Fin d → A₀) :
    ContinuousAt (choCylinderIntegralRetract K) (choCylinderIntegralEmbed K z) := by
  apply continuousAt_pi.mpr
  intro j
  change ContinuousAt (fun w : Fin d → K => choCylinderIntegralRetract K w j) _
  rw [ContinuousAt, nhds_subtype, tendsto_comap_iff]
  change Tendsto (fun w : Fin d → K => (choCylinderIntegralRetract K w j : K))
    (𝓝 (choCylinderIntegralEmbed K z))
    (𝓝 ((choCylinderIntegralRetract K (choCylinderIntegralEmbed K z) j : A₀) : K))
  rw [choCylinderIntegralRetract_embed]
  apply Filter.Tendsto.congr' _ ((continuous_apply j).continuousAt : ContinuousAt
    (fun w : Fin d → K => w j) (choCylinderIntegralEmbed K z))
  filter_upwards [choCylinderIntegralRetract_eventually K z] with w hw
  exact (congrFun hw j).symm

end LocalDensityMass.Manuscript.Section08
