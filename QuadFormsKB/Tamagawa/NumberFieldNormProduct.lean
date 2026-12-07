import Mathlib.NumberTheory.NumberField.ProductFormula

/-! Products of normalized finite-place norms and complex embedding norms. -/

open NumberField IsDedekindDomain

noncomputable section

namespace QuadFormsKB.Tamagawa

variable {F : Type} [Field F] [NumberField F]

/-- $\prod_\sigma|\sigma(x)| = |N_{F/\mathbb Q}(x)|$. -/
theorem prod_norm_embeddings (x : F) : ∏ σ : F →ₐ[ℚ] ℂ, ‖σ x‖ = |((Algebra.norm ℚ x : ℚ) : ℝ)| := by
  rw [← norm_prod, ← Algebra.norm_eq_prod_embeddings ℚ ℂ x, eq_ratCast, Complex.norm_ratCast]

namespace LatChange

/-- $\prod_\mathfrak p|x|_\mathfrak p^{-1} = \prod_\sigma|\sigma(x)| = |N_{F/\mathbb Q}(x)|$ for $x \in \mathcal O_F\setminus 0$. -/
theorem tprod_norm_inv {x : 𝓞 F} (hx : x ≠ 0) :
    ∏' v : HeightOneSpectrum (𝓞 F), ‖NumberField.FinitePlace.embedding v (algebraMap (𝓞 F) F x)‖⁻¹ =
      ∏ σ : F →ₐ[ℚ] ℂ, ‖σ (algebraMap (𝓞 F) F x)‖ := by
  have hx' : (x : F) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hx
  calc
    _ = ∏' w : FinitePlace F, (w (x : F))⁻¹ := by
      simpa only [FinitePlace.equivHeightOneSpectrum_symm_apply, RingOfIntegers.coe_eq_algebraMap]
        using FinitePlace.equivHeightOneSpectrum.symm.tprod_eq (fun w : FinitePlace F => (w (x : F))⁻¹)
    _ = ∏ᶠ w : FinitePlace F, (w (x : F))⁻¹ :=
      tprod_eq_finprod (f := fun w : FinitePlace F => (w (x : F))⁻¹)
        (FinitePlace.hasFiniteMulSupport_int hx).inv
    _ = _ := by
      rw [finprod_inv_distrib, FinitePlace.prod_eq_inv_abs_norm hx', prod_norm_embeddings]
      simp only [Rat.cast_inv, Rat.cast_abs, inv_inv]

end LatChange

end QuadFormsKB.Tamagawa
