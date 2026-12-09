import Mathlib.Algebra.Divisibility.Prod
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.QuadraticForm.Basis
import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv
import Mathlib.LinearAlgebra.QuadraticForm.TensorProduct
import Mathlib.LinearAlgebra.Quotient.Bilinear
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.RamificationInertia.Unramified
import Mathlib.RingTheory.AdicCompletion.Topology
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.Topology.Algebra.Valued.LocallyCompact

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
