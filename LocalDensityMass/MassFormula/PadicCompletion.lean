import QuadFormsKB.Analysis.TraceLocalGlobal

noncomputable section

open IsDedekindDomain NumberField
open QuadFormsKB.Analysis

namespace LocalDensityMass.MassFormula

variable {F : Type} [Field F] [NumberField F]
variable {p : ℕ} [Fact p.Prime]

/-- The algebra on the completion at a place above `p`, induced by the continuous extension
of the embedding of the rationals. -/
abbrev completionPadicAlgebra (v : HeightOneSpectrum (𝓞 F)) (hv : resChar v = p) :
    Algebra ℚ_[p] (v.adicCompletion F) :=
  ((padicToV v).comp (padicCast hv.symm).toRingHom).toAlgebra

/-- The completion at a place above `p` has finite degree over the p-adic field. -/
theorem completion_finiteDimensional (v : HeightOneSpectrum (𝓞 F)) (hv : resChar v = p) :
    letI := completionPadicAlgebra v hv
    FiniteDimensional ℚ_[p] (v.adicCompletion F) := by
  subst p
  exact finiteDimensional_padic v

theorem continuous_completion_algebraMap (v : HeightOneSpectrum (𝓞 F)) (hv : resChar v = p) :
    letI := completionPadicAlgebra v hv
    Continuous (algebraMap ℚ_[p] (v.adicCompletion F)) :=
  (continuous_padicToV v).comp (continuous_padicCast hv.symm)

theorem completion_algebraMap_ratCast (v : HeightOneSpectrum (𝓞 F)) (hv : resChar v = p) (x : ℚ) :
    letI := completionPadicAlgebra v hv
    algebraMap ℚ_[p] (v.adicCompletion F) (x : ℚ_[p]) =
      algebraMap F (v.adicCompletion F) (x : F) := by
  letI := completionPadicAlgebra v hv
  simp only [map_ratCast]

/-- The completion algebra map is the unique continuous extension of the rational embedding. -/
theorem eq_completion_algebraMap_of_continuous
    (v : HeightOneSpectrum (𝓞 F)) (hv : resChar v = p) (f : ℚ_[p] →+* v.adicCompletion F)
    (hf : Continuous f) (h : ∀ x : ℚ, f (x : ℚ_[p]) = algebraMap F (v.adicCompletion F) (x : F)) :
    letI := completionPadicAlgebra v hv
    f = algebraMap ℚ_[p] (v.adicCompletion F) := by
  letI := completionPadicAlgebra v hv
  apply DFunLike.coe_injective
  refine (Padic.denseRange_ratCast p).equalizer hf (continuous_completion_algebraMap v hv) ?_
  funext x
  exact (h x).trans (completion_algebraMap_ratCast v hv x).symm

end LocalDensityMass.MassFormula
