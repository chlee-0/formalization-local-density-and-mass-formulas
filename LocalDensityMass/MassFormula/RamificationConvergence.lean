import LocalDensityMass.MassFormula.RamificationWeight

noncomputable section

open NumberField IsDedekindDomain

namespace LocalDensityMass.MassFormula

variable {F : Type} [Field F] [NumberField F]

local notation "Places" => HeightOneSpectrum (𝓞 F)
local notation "𝔬" v => HeightOneSpectrum.adicCompletionIntegers F v

/-- Removing the nonzero finite-support ramification correction preserves
multipliability of a finite-place product. -/
theorem multipliable_of_ramification_correction (d : ℕ)
    (f g : Places → ℝ) (hf : Multipliable f)
    (hfg : ∀ v : Places, f v = (Ideal.absNorm v.asIdeal : ℝ) ^
      ((IsDiscreteValuationRing.addVal (𝔬 v) (2 : 𝔬 v)).toNat * d) * g v) :
    Multipliable g := by
  let c (v : Places) : ℝ := (Ideal.absNorm v.asIdeal : ℝ) ^
    (IsDiscreteValuationRing.addVal (𝔬 v) (2 : 𝔬 v)).toNat
  have hfg' (v : Places) : f v = c v ^ d * g v := by
    simpa only [c, pow_mul] using hfg v
  have hc0 (v : Places) : c v ≠ 0 := by
    intro h0
    have h := completion_norm_two (F := F) v
    change ‖(2 : v.adicCompletion F)‖ = (c v)⁻¹ at h
    rw [h0, _root_.inv_zero] at h
    exact (norm_ne_zero_iff.mpr (by norm_num)) h
  have hCs : Function.HasFiniteMulSupport c := ramification_factor_hasFiniteMulSupport
  have hInv : Multipliable (fun v : Places => (c v ^ d)⁻¹) :=
    multipliable_of_hasFiniteMulSupport ((hCs.pow d).inv)
  exact (hf.mul hInv).congr fun v => by
    rw [hfg' v]
    field_simp [hc0 v]

end LocalDensityMass.MassFormula
