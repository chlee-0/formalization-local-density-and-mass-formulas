import LocalDensityMass.Foundations.Smoothness.AffineEtaleReduction

/-! COMPLETE generic tensor inclusion identity, with context. -/
noncomputable section
open CategoryTheory AlgebraicGeometry CategoryTheory.MonoidalCategory
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
namespace LocalDensityMass.ComponentAffine
universe u
variable {k : Type u} [CommRing k]
variable (B T : Type u) [CommRing B] [Algebra k B] [CommRing T] [Algebra k T]

/-- Whole tensor universal evaluation of the two inclusions is identity. -/
theorem productMap_inclusions :
    Algebra.TensorProduct.productMap
      (Algebra.TensorProduct.includeLeft : B →ₐ[k] B ⊗[k] B)
      (Algebra.TensorProduct.includeRight : B →ₐ[k] B ⊗[k] B) = AlgHom.id k (B ⊗[k] B) := by
  apply AlgHom.ext
  intro w
  induction w using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b d => simp only [Algebra.TensorProduct.productMap_apply_tmul,
      Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, AlgHom.id_apply]

end LocalDensityMass.ComponentAffine
