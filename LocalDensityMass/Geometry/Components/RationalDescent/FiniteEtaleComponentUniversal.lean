import LocalDensityMass.Foundations.Smoothness.FiniteEtaleGeometricSplit
import LocalDensityMass.Geometry.Components.ComponentSchemes.SplitComponentUniversal

/-! Unique geometric component factors for every finite-etale algebra. -/
noncomputable section

namespace LocalDensityMass.SplitComponentUniversal
universe u
variable {K R X T : Type u} [Field K] [IsAlgClosed K] [CommRing R] [Algebra K R]
  [TopologicalSpace X] [Finite (ConnectedComponents X)]
  [CommRing T] [Algebra K T] [Module.Finite K T] [Algebra.Etale K T]
variable (e : X ≃ₜ PrimeSpectrum R)

/-- Every finite-etale target has a unique entire factor through the
component comparison; its splitting is constructed, not supplied. -/
theorem finiteEtale_existsUnique_factor (φ : T →ₐ[K] R) :
    ∃! ψ : T →ₐ[K] (ConnectedComponents X → K), (comparison e).comp ψ = φ := by
  classical
  letI : IsArtinianRing T := IsArtinianRing.of_finite K T
  letI : IsReduced T := SmoothFieldReduced.reduced_of_isAlgClosed (K := K) (R := T)
  letI := Fintype.ofFinite (MaximalSpectrum T)
  let a := FiniteEtaleGeometric.reducedSplit (K := K) (R := T)
  let ψ := (factor e (φ.comp a.symm.toAlgHom)).comp a.toAlgHom
  have hψ : (comparison e).comp ψ = φ := by
    apply AlgHom.ext
    intro t
    change ((comparison e).comp (factor e (φ.comp a.symm.toAlgHom))) (a t) = φ t
    rw [AlgHom.congr_fun (comparison_factor e (φ.comp a.symm.toAlgHom))]
    change φ (a.symm (a t)) = φ t
    rw [a.symm_apply_apply]
  refine ⟨ψ, hψ, ?_⟩
  intro χ hχ
  apply AlgHom.ext
  intro t
  apply comparison_injective e
  exact (AlgHom.congr_fun hχ t).trans (AlgHom.congr_fun hψ t).symm

end LocalDensityMass.SplitComponentUniversal
