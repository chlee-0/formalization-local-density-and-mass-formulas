import QuadFormsKB.Tamagawa.NumberFieldNormProduct
import QuadFormsKB.Tamagawa.LocalZeta

/-! The finite product of the change from bilinear Gram entries to
polynomial coefficients on the number-field completions. -/

noncomputable section

open NumberField IsDedekindDomain WithZero
open scoped BigOperators

namespace LocalDensityMass.MassFormula

variable {F : Type} [Field F] [NumberField F]

local notation "Oᵥ" v => HeightOneSpectrum.adicCompletionIntegers F v

/-- The completion's normalized absolute value reads the same additive
valuation used in the finite density comparison. The valuation calculation
follows QuadFormsKB's `Tamagawa.norm_coe_of_pow_dvd` (Apache-2.0). -/
theorem completion_norm_two (v : HeightOneSpectrum (𝓞 F)) :
    ‖(2 : v.adicCompletion F)‖ =
      ((Ideal.absNorm v.asIdeal : ℝ) ^
        (IsDiscreteValuationRing.addVal (Oᵥ v) (2 : Oᵥ v)).toNat)⁻¹ := by
  let e := (IsDiscreteValuationRing.addVal (Oᵥ v) (2 : Oᵥ v)).toNat
  let πv := QuadFormsKB.LocalDensity.NF.π v
  have hπ : Irreducible πv := QuadFormsKB.LocalDensity.NF.irreducible_π v
  have hfinite : IsDiscreteValuationRing.addVal (Oᵥ v) (2 : Oᵥ v) ≠ ⊤ :=
    mt IsDiscreteValuationRing.addVal_eq_top_iff.mp two_ne_zero
  have he : IsDiscreteValuationRing.addVal (Oᵥ v) (2 : Oᵥ v) = (e : ℕ∞) :=
    (ENat.coe_toNat hfinite).symm
  have hdvd : πv ^ e ∣ (2 : Oᵥ v) := by
    rw [← IsDiscreteValuationRing.addVal_le_iff_dvd, hπ.addVal_pow, he]
  have hnext : ¬ πv ^ (e + 1) ∣ (2 : Oᵥ v) := by
    rw [← IsDiscreteValuationRing.addVal_le_iff_dvd, hπ.addVal_pow, he]
    exact_mod_cast Nat.not_succ_le_self e
  obtain ⟨u, hu⟩ := hdvd
  have hunit : IsUnit u := by
    refine QuadFormsKB.LocalDensity.DVR.dvr_isUnit_of_not_dvd hπ fun h => hnext ?_
    rw [hu, pow_succ]
    exact mul_dvd_mul_left _ h
  have hcast : (2 : v.adicCompletion F) =
      algebraMap (Oᵥ v) (v.adicCompletion F) (πv ^ e * u) := by
    rw [← hu, map_ofNat]
  have hval : Valued.v (2 : v.adicCompletion F) = exp (-(e : ℤ)) := by
    rw [hcast, map_mul, map_pow, map_mul, map_pow]
    rw [show Valued.v (algebraMap (Oᵥ v) (v.adicCompletion F) πv) = exp (-1) from
      QuadFormsKB.LocalDensity.NF.valued_π v]
    have huval : Valued.v (algebraMap (Oᵥ v) (v.adicCompletion F) u) = 1 :=
      (HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one).mp hunit
    rw [huval, mul_one, ← WithZero.exp_nsmul]
    congr 1
    simp
  rw [QuadFormsKB.LocalZeta.norm_eq_absNorm_pow v (by norm_num), hval, WithZero.log_exp,
    _root_.zpow_neg, zpow_natCast]

/-- The local coordinate factors at two multiply to the inverse of the
scaling for one strict-upper coefficient over all real embeddings. Raising this
identity to the strict-upper dimension gives the mass normalization. -/
theorem tprod_ramification_factor (F : Type) [Field F] [NumberField F] :
    (∏' v : HeightOneSpectrum (𝓞 F), (Ideal.absNorm v.asIdeal : ℝ) ^
      (IsDiscreteValuationRing.addVal (v.adicCompletionIntegers F) 2).toNat) =
      (2 : ℝ) ^ Module.finrank ℚ F := by
  calc
    _ = ∏' v : HeightOneSpectrum (𝓞 F),
        ‖FinitePlace.embedding v (algebraMap (𝓞 F) F 2)‖⁻¹ := by
      apply tprod_congr
      intro v
      have hmap : FinitePlace.embedding v (algebraMap (𝓞 F) F 2) =
          (2 : v.adicCompletion F) := by
        simp only [map_ofNat]
      rw [hmap, completion_norm_two, inv_inv]
    _ = _ := by
      rw [QuadFormsKB.Tamagawa.LatChange.tprod_norm_inv (F := F) (x := 2) (by norm_num)]
      simp only [map_ofNat, Complex.norm_two, Finset.prod_const, Finset.card_univ,
        AlgHom.card]

end LocalDensityMass.MassFormula
