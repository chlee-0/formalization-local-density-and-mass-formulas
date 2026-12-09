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
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
namespace LocalDensityMass.FiniteFieldScheme
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable (k : Type u) [Field k] [Fintype k]
variable (R : Type u) [CommRing R] [Algebra k R]

/-- Q-power endomorphism of the k-algebra. -/
def coordinateFrobenius : R →ₐ[k] R := FiniteField.frobeniusAlgHom k R

theorem coordinateFrobenius_apply (r : R) : coordinateFrobenius k R r = r ^ Fintype.card k := rfl

/-- Every algebra map commutes with q-power on its whole domain. -/
theorem coordinateFrobenius_natural {S : Type u} [CommRing S] [Algebra k S] (f : R →ₐ[k] S) :
    f.comp (coordinateFrobenius k R) = (coordinateFrobenius k S).comp f := by
  ext r
  exact map_pow f r _

/-- Full tensor Frobenius is the map of both tensor factors. -/
theorem coordinateFrobenius_tensor :
    coordinateFrobenius k (R ⊗[k] R) =
      Algebra.TensorProduct.map (coordinateFrobenius k R) (coordinateFrobenius k R) := by
  apply AlgHom.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r s =>
    change (r ⊗ₜ[k] s) ^ Fintype.card k = _
    rw [Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.map_tmul]
    rfl

end LocalDensityMass.FiniteFieldScheme
