import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentMultiplication

/-! Tensor coordinate equations for operations on component algebras. -/
noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.ComponentCoordinate
universe u
variable {k K B C : Type u} [CommRing k] [CommRing K] [Algebra k K]
  [CommRing B] [Algebra k B]

/-- Whole product-map coordinates follow from factor and tensor values. -/
theorem productMap_coordinate (j : B →ₐ[k] (C → K))
    (χ : B ⊗[k] B →ₐ[k] (C × C → K))
    (hχ : ∀ b d c c', χ (b ⊗ₜ[k] d) (c,c') = j b c * j d c')
    (f g : B →ₐ[k] B) (t s : C → C)
    (hf : ∀ b c, j (f b) c = j b (t c)) (hg : ∀ b c, j (g b) c = j b (s c))
    (w : B ⊗[k] B) (c : C) :
    j (Algebra.TensorProduct.productMap f g w) c = χ w (t c,s c) := by
  induction w using TensorProduct.induction_on with
  | zero => simp only [map_zero, Pi.zero_apply]
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]
  | tmul b d => rw [Algebra.TensorProduct.productMap_apply_tmul, map_mul, Pi.mul_apply, hf, hg, hχ]

end LocalDensityMass.ComponentCoordinate
