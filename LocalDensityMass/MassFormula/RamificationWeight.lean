import LocalDensityMass.MassFormula.RamificationProduct

/-! The powered finite-place correction in the same normalization as the real factors. -/

noncomputable section

open NumberField IsDedekindDomain

namespace LocalDensityMass.MassFormula

variable {F : Type} [Field F] [NumberField F]

local notation "Places" => HeightOneSpectrum (𝓞 F)
local notation "Oᵥ" v => HeightOneSpectrum.adicCompletionIntegers F v

/-- The coefficient correction is supported on the finite places dividing two. -/
theorem ramification_factor_hasFiniteMulSupport :
    Function.HasFiniteMulSupport (fun v : Places => (Ideal.absNorm v.asIdeal : ℝ) ^
      (IsDiscreteValuationRing.addVal (Oᵥ v) (2 : Oᵥ v)).toNat) := by
  have htwo : (2 : 𝓞 F) ≠ 0 := by norm_num
  have hfinite : {v : Places | (2 : 𝓞 F) ∈ v.asIdeal}.Finite := by
    have hspan : Ideal.span {(2 : 𝓞 F)} ≠ 0 := by simp [htwo]
    simp only [← Ideal.dvd_span_singleton]
    exact Ideal.finite_factors hspan
  refine hfinite.subset fun v hv => ?_
  by_contra hn
  have hnorm : ‖(2 : v.adicCompletion F)‖ = 1 := by
    have h := (FinitePlace.norm_eq_one_iff_notMem F v (2 : 𝓞 F)).mpr hn
    simpa only [map_ofNat] using h
  apply hv
  have h := congrArg Inv.inv (completion_norm_two (F := F) v)
  rw [hnorm, inv_one, inv_inv] at h
  exact h.symm

/-- The correction for every strict-upper coefficient, in the completion norm. -/
theorem tprod_ramification_weight (d : ℕ) :
    (∏' v : Places, (Ideal.absNorm v.asIdeal : ℝ) ^
      ((IsDiscreteValuationRing.addVal (Oᵥ v) (2 : Oᵥ v)).toNat * d)) =
      (2 : ℝ) ^ (Module.finrank ℚ F * d) := by
  have h : Multipliable (fun v : Places => (Ideal.absNorm v.asIdeal : ℝ) ^
      (IsDiscreteValuationRing.addVal (Oᵥ v) (2 : Oᵥ v)).toNat) :=
    multipliable_of_hasFiniteMulSupport (ramification_factor_hasFiniteMulSupport (F := F))
  simp_rw [pow_mul]
  rw [h.tprod_pow, tprod_ramification_factor]

end LocalDensityMass.MassFormula
