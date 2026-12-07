import Mathlib.Data.Set.Function

namespace LocalDensityMass.Manuscript.Section08

open Set

/-- A restriction of a physical chart has the corresponding parameter image
whenever the parameter ball lies in that chart's domain. -/
theorem choFinal_restrict_image {Z E G H W : Type*}
    (param : Z → G) (embed : Z → E) (coords : G → W)
    (physical : G → H) (f : E → H) (mixed : H → W)
    (u : Set Z) (s piece : Set G) (ball : Set E)
    (hParam : param '' u = s) (hBall : embed '' u = ball)
    (hPhys : ∀ z, f (embed z) = physical (param z))
    (hNear : ∀ w ∈ ball, ∀ y, physical y = f w → y ∈ piece)
    (hCoord : ∀ y ∈ piece, coords y = mixed (physical y)) :
    s ⊆ piece ∧ coords '' s = (mixed ∘ f) '' ball := by
  have hSub : s ⊆ piece := by
    intro y hy
    rw [← hParam] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    have hw : embed z ∈ ball := hBall ▸ (show embed z ∈ embed '' u from ⟨z, hz, rfl⟩)
    exact hNear _ hw _ (hPhys z).symm
  refine ⟨hSub, ?_⟩
  rw [← hParam, ← hBall, image_image, image_image]
  apply Set.image_congr
  intro z hz
  have hy : param z ∈ piece := hSub (by rw [← hParam]; exact ⟨z, hz, rfl⟩)
  change coords (param z) = mixed (f (embed z))
  rw [hCoord _ hy, hPhys]

end LocalDensityMass.Manuscript.Section08
