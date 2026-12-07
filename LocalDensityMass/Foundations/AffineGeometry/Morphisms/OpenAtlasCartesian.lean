import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Basic

/-! Whole cartesian squares from open atlases and whole overlap squares. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
universe u v
namespace LocalDensityMass.OpenAtlasCartesian

/-- Open pullback squares retain the exact whole open preimage. -/
theorem preimage_range {U V E X : Scheme.{u}} {a : U ⟶ E} {b : U ⟶ V}
    {f : E ⟶ X} {j : V ⟶ X} [IsOpenImmersion a] [IsOpenImmersion j]
    (h : IsPullback a b f j) : f ⁻¹ᵁ j.opensRange = a.opensRange := by
  have hh := IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback h.flip ⊤
  simpa using hh.symm

variable {I : Type v} {E X : Scheme.{u}} (W Z : I → Scheme.{u})
  (w : ∀ i, W i ⟶ E) (j : ∀ i, Z i ⟶ X) (q : ∀ i, W i ⟶ Z i)
  [∀ i, IsOpenImmersion (w i)] [∀ i, IsOpenImmersion (j i)]
  (F : E ⟶ X) (hF : ∀ i, w i ≫ F = q i ≫ j i)
  (cover : ∀ x : E, ∃ i, ∃ y : W i, w i y = x)
  (U V : I → I → Scheme.{u})
  (a : ∀ i k, U i k ⟶ W i) (b : ∀ i k, U i k ⟶ W k)
  (c : ∀ i k, U i k ⟶ V i k)
  (l : ∀ i k, V i k ⟶ Z i) (t : ∀ i k, V i k ⟶ Z k)
  [∀ i k, IsOpenImmersion (l i k)]
  (hs : ∀ i k, IsPullback (a i k) (c i k) (q i) (l i k))
  (ht : ∀ i k, IsPullback (l i k) (t i k) (j i) (j k))
  (hw : ∀ i k, a i k ≫ w i = b i k ≫ w k)

include hF cover hs ht hw

/-- Exact chart preimages, using all scheme points and open squares. -/
theorem chart_preimage (i : I) : F ⁻¹ᵁ (j i).opensRange = (w i).opensRange := by
  ext x
  constructor
  · intro hx
    obtain ⟨k,y,rfl⟩ := cover x
    have hy : q k y ∈ (l k i).opensRange := by
      rw [← preimage_range (ht k i)]
      change j k (q k y) ∈ (j i).opensRange
      rw [← Scheme.Hom.comp_apply,← hF k,Scheme.Hom.comp_apply]
      exact hx
    letI : IsOpenImmersion (a k i) := MorphismProperty.of_isPullback (hs k i).flip inferInstance
    have hy' : y ∈ (a k i).opensRange := by
      rw [← preimage_range (hs k i)]
      exact hy
    obtain ⟨z,hz⟩ := hy'
    refine ⟨b k i z, ?_⟩
    rw [← Scheme.Hom.comp_apply,← hw k i,Scheme.Hom.comp_apply,hz]
  · rintro ⟨y,rfl⟩
    change F (w i y) ∈ (j i).opensRange
    rw [← Scheme.Hom.comp_apply,hF i,Scheme.Hom.comp_apply]
    exact ⟨q i y,rfl⟩

/-- The whole Scheme square follows from the universal property of open immersions. -/
theorem chart_square (i : I) : IsPullback (w i) (q i) F (j i) :=
  (IsOpenImmersion.isPullback (q i) (w i) (j i) F (hF i)
    (chart_preimage W Z w j q F hF cover U V a b c l t hs ht hw i)).flip

omit hF cover hs ht hw

/-- The existing open chart family, packaged as a cover. -/
def chartCover (joint : ∀ x : X, ∃ i, ∃ z : Z i, j i z = x) : X.OpenCover where
  I₀ := I
  X := Z
  f := j
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    exact ⟨joint,inferInstance⟩

/-- Target-local geometry transfers through whole chart pullback squares. -/
theorem property_of_squares (P : MorphismProperty Scheme.{u}) [IsZariskiLocalAtTarget P]
    (joint : ∀ x : X, ∃ i, ∃ z : Z i, j i z = x)
    (sq : ∀ i, IsPullback (w i) (q i) F (j i)) (hq : ∀ i, P (q i)) : P F := by
  apply P.of_zeroHypercover_target (chartCover Z j joint)
  change ∀ i : I, P (pullback.snd F (j i))
  intro i
  rw [← (sq i).isoPullback_inv_snd]
  exact (P.cancel_left_of_respectsIso (sq i).isoPullback.inv (q i)).mpr (hq i)

end LocalDensityMass.OpenAtlasCartesian
