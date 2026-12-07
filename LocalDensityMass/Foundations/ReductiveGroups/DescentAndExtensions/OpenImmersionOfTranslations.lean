import LocalDensityMass.Foundations.ReductiveGroups.DescentAndExtensions.SmoothLocusTransport
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation

/-! # Open immersion from translations (background for Milne 17.61(a))

For `K` algebraically closed, `A`, `B` of finite type over `K` and `f : A →ₐ[K] B`, with `f`
formally smooth at the local ring of `B` at the kernel of a `K`-point `e₀` and compatible
automorphism pairs moving `e₀` to every `K`-point:
* `flat_finitePresentation_of_translations`: `f` is flat and of finite presentation (finite
  presentation is derived from finite type over the Noetherian ring `A`);
* `isOpenImmersion_of_translations`: if moreover `Spec f` is a monomorphism, it is an open
  immersion (Mathlib `IsOpenImmersion.of_flat_of_mono`).
-/

open AlgebraicGeometry CategoryTheory

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761

section OpenImmersion

attribute [local instance] RingHom.ker_isPrime

universe u

variable {K A B : Type u} [Field K] [IsAlgClosed K] [CommRing A] [CommRing B] [Algebra K A]
  [Algebra K B] [Algebra.FiniteType K A] [Algebra.FiniteType K B]

/-- **Flatness and finite presentation of `f` from one smooth point and translations.** For
`K` algebraically closed, `A`, `B` of finite type over `K`, and `f : A → B`: if `f` is formally
smooth at the local ring of `B` at `ker e₀`, and compatible automorphism pairs `(τ, σ)` move `e₀`
to every `K`-point, then `B` is flat and finitely presented over `A` (through `f`). -/
theorem flat_finitePresentation_of_translations (f : A →ₐ[K] B) (e₀ : B →ₐ[K] K)
    (h₀ : ((algebraMap B (Localization.AtPrime (RingHom.ker e₀))).comp
      (f : A →+* B)).FormallySmooth)
    (htrans : ∀ e : B →ₐ[K] K, ∃ (τ : A ≃+* A) (σ : B ≃+* B),
      (∀ a, σ (f a) = f (τ a)) ∧ ∀ b, e (σ b) = e₀ b) :
    (f : A →+* B).Flat ∧ (f : A →+* B).FinitePresentation := by
  let : Algebra A B := (f : A →+* B).toAlgebra
  have : IsScalarTower K A B := .of_algebraMap_eq fun k ↦ (f.commutes k).symm
  have : Algebra.FiniteType A B := Algebra.FiniteType.of_restrictScalars_finiteType K A B
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  have hfp : Algebra.FinitePresentation A B := Algebra.FinitePresentation.of_finiteType.mp ‹_›
  have hsm : Algebra.IsSmoothAt A (RingHom.ker e₀) := by
    rw [Algebra.IsSmoothAt, ← RingHom.formallySmooth_algebraMap,
      IsScalarTower.algebraMap_eq A B (Localization.AtPrime (RingHom.ker e₀))]
    exact h₀
  have hflat : Module.Flat A B := flat_of_isSmoothAt_of_translations e₀ hsm htrans
  exact ⟨hflat, hfp⟩

/-- **Open immersion from one smooth point, translations and a monomorphism.** Under the
hypotheses of `flat_finitePresentation_of_translations`, if moreover `Spec f` is a monomorphism of
schemes, then `Spec f` is an open immersion (Mathlib `IsOpenImmersion.of_flat_of_mono`). -/
theorem isOpenImmersion_of_translations (f : A →ₐ[K] B) (e₀ : B →ₐ[K] K)
    (h₀ : ((algebraMap B (Localization.AtPrime (RingHom.ker e₀))).comp
      (f : A →+* B)).FormallySmooth)
    (htrans : ∀ e : B →ₐ[K] K, ∃ (τ : A ≃+* A) (σ : B ≃+* B),
      (∀ a, σ (f a) = f (τ a)) ∧ ∀ b, e (σ b) = e₀ b)
    (hmono : Mono (Spec.map (CommRingCat.ofHom (f : A →+* B)))) :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (f : A →+* B))) := by
  obtain ⟨hflat, hfp⟩ := flat_finitePresentation_of_translations f e₀ h₀ htrans
  have : Flat (Spec.map (CommRingCat.ofHom (f : A →+* B))) :=
    (HasRingHomProperty.Spec_iff (P := @Flat)).mpr hflat
  have : LocallyOfFinitePresentation (Spec.map (CommRingCat.ofHom (f : A →+* B))) :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).mpr hfp
  exact IsOpenImmersion.of_flat_of_mono _

end OpenImmersion

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761
