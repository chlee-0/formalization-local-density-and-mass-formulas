import Mathlib.Algebra.Divisibility.Prod
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Mathlib.AlgebraicGeometry.Group.Smooth
import Mathlib.AlgebraicGeometry.Modules.Tilde
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.Rank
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

noncomputable section
namespace LocalDensityMass.ComponentSplitField
universe u
variable {K C C' : Type u} [Field K]
  [TopologicalSpace C] [DiscreteTopology C]
  [TopologicalSpace C'] [DiscreteTopology C'] (e : C' ≃ C)

/-- Reindexing preserves every function value and all scalar-algebra laws. -/
def reindex : (C → K) ≃ₐ[K] (C' → K) where
  toFun f c := f (e c)
  invFun f c := f (e.symm c)
  left_inv f := by ext c; exact congrArg f (e.apply_symm_apply c)
  right_inv f := by ext c; exact congrArg f (e.symm_apply_apply c)
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

end LocalDensityMass.ComponentSplitField
