import LocalDensityMass.LocalDensity.Dyadic.VolumeComparison.CylinderIntegralCoordinates
import LocalDensityMass.LocalDensity.Dyadic.Density

noncomputable section

namespace LocalDensityMass.Manuscript.Section08

open FiniteExtension Set Metric
universe u
local instance finalIntegralBallPrime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
variable (K : Type u) [Field K] [Algebra ℚ_[2] K] [FiniteDimensional ℚ_[2] K]
local instance finalIntegralBallCharZero : CharZero K := charZero K
local instance finalIntegralBallNormed : NontriviallyNormedField K := normedFieldStructure K
local instance finalIntegralBallUltra : IsUltrametricDist K := ultrametric K
local instance finalIntegralBallDVR : IsDiscreteValuationRing (Integers K) := (integer_facts K).2.1
local instance finalIntegralBallFintype : Fintype (Residue K) := residueFintype K
local instance finalIntegralBallCharTwo : CharP (Residue K) 2 := residue_charTwo K
variable {n : ℕ}
local notation "A" => Integers K
local notation "D" => base K
local notation "d" => orthogonalDimension n
local notation "V" => (Fin d → A)
local notation "W" => (Fin d → K)
local notation "π" => DyadicBase.uniformizer D

/-- The field closed ball is precisely the image of the integral parameters
divisible by the indicated power of the uniformizer. -/
theorem choFinal_integral_ball (a : ℕ) :
    choCylinderIntegralEmbed K '' {z : V | ∀ j, π ^ a ∣ z j} =
      closedBall (0 : W) ‖((π : A) : K) ^ a‖ := by
  have hπ : ((π : A) : K) ≠ 0 := fun h => (base K).uniformizer_irreducible.ne_zero (Subtype.ext h)
  ext w
  rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  constructor
  · rintro ⟨z, hz, rfl⟩ j
    obtain ⟨b, hb⟩ := hz j
    change ‖(z j : K)‖ ≤ _
    rw [hb, Subring.coe_mul, Subring.coe_pow, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _)
      ((NormedDyadicField.integer_mem_iff K _).mp b.property)
  · intro hw
    let b (j : Fin d) : A := ⟨w j / ((π : A) : K) ^ a,
      (NormedDyadicField.integer_mem_iff K _).mpr (by
        rw [norm_div]
        exact (div_le_iff₀ (norm_pos_iff.mpr (pow_ne_zero _ hπ))).2 (by simpa using hw j))⟩
    refine ⟨fun j => π ^ a * b j, fun j => ⟨b j, rfl⟩, ?_⟩
    funext j
    change ((π : A) : K) ^ a * (w j / ((π : A) : K) ^ a) = w j
    exact mul_div_cancel₀ _ (pow_ne_zero _ hπ)


end LocalDensityMass.Manuscript.Section08
