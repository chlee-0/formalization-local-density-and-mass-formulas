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

/-! Characteristic-two unipotence in arbitrary noncommutative receiving
algebras, including the zero endomorphism ring. No inverse two is used. -/
noncomputable section
namespace LocalDensityMass.CharacteristicTwoUnipotence
variable {k R : Type*} [CommRing k] [CharP k 2] [Ring R] [Algebra k R]
include k

/-- Additive characteristic two follows from the scalar map, even in a zero ring. -/
theorem add_self (x : R) : x+x = 0 := by
  have htwo : (2 : R) = 0 := by
    have hk : (2 : k) = 0 := by exact_mod_cast (CharP.cast_eq_zero k 2)
    have hh := congrArg (algebraMap k R) hk
    norm_num only [map_ofNat,map_zero] at hh
    exact hh
  rw [← two_mul,htwo,zero_mul]

/-- True noncommutative Frobenius identity for x-1, retaining zero modules. -/
theorem sub_one_pow (x : R) (r : ℕ) : (x-1)^(2^r) = x^(2^r)-1 := by
  have hneg : (1 : R) = -1 := eq_neg_of_add_eq_zero_left (add_self (k := k) (1 : R))
  induction r with
  | zero => simp
  | succ r hr =>
    rw [pow_succ, pow_mul, hr]
    calc
      (x^(2^r)-1)^2 = (x^(2^r))^2-(x^(2^r)+x^(2^r))+1 := by noncomm_ring
      _ = x^(2^r*2)-1 := by rw [add_self (k := k),sub_zero,← pow_mul,sub_eq_add_neg,← hneg]

/-- Every 2-power torsion element has nilpotent difference from one. -/
theorem sub_one_nilpotent (x : R) (r : ℕ) (hx : x^(2^r) = 1) : IsNilpotent (x-1) := by
  exact ⟨2^r, by rw [sub_one_pow (k := k),hx,sub_self]⟩

/-- The exact same exponent works in every group representation. -/
theorem representation_pow {G : Type*} [Group G] (ρ : G →* R) (x : G)
    (r : ℕ) (hx : x^(2^r) = 1) : (ρ x-1)^(2^r) = 0 := by
  rw [sub_one_pow (k := k),← map_pow,hx,map_one,sub_self]
end LocalDensityMass.CharacteristicTwoUnipotence
