import LocalDensityMass.Geometry.Smoothening.GroupSmoothFromNeighborhood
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
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.Topology.Algebra.Valued.LocallyCompact

/-! Algebraic-closure and scalar-tower comparisons for geometric Lang.
No new-base connectedness or tensor-coordinate certificate is received. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
universe u
namespace LocalDensityMass.GeometricLangBaseChange
variable {k : Type u} [Field k]
variable (R : Type u) [CommRing R] [Algebra k R]
variable (E K : Type u) [Field E] [Field K] [Algebra k E] [Algebra E K]
  [Algebra k K] [IsScalarTower k E K]
local instance rightE : Algebra E (R ⊗[k] E) := Algebra.TensorProduct.rightAlgebra
local instance rightK : Algebra K ((R ⊗[k] E) ⊗[E] K) := Algebra.TensorProduct.rightAlgebra

/-- The double right tensor ring is the same left scalar ring. -/
def towerRingEquiv : (R ⊗[k] E) ⊗[E] K ≃+* K ⊗[k] R :=
  (Algebra.TensorProduct.commRight E K (R ⊗[k] E)).symm.toRingEquiv.trans
    ((Algebra.TensorProduct.congr (AlgEquiv.refl : K ≃ₐ[K] K)
      (Algebra.TensorProduct.commRight k E R).symm).toRingEquiv.trans
        (Algebra.TensorProduct.cancelBaseChange k E K K R).toRingEquiv)

omit [Field E] [Algebra k E] [Algebra E K] [IsScalarTower k E K] in
/-- Algebraic closed receiving fields have the closure topology. -/
theorem closed_field_connected [Algebra.IsAlgebraic k K] [IsAlgClosed K]
    [ConnectedSpace (PrimeSpectrum (AlgebraicClosure k ⊗[k] R))] :
    ConnectedSpace (PrimeSpectrum (K ⊗[k] R)) := by
  letI : IsAlgClosure k K := ⟨inferInstance,inferInstance⟩
  let e := IsAlgClosure.equiv k (AlgebraicClosure k) K
  let c := Algebra.TensorProduct.congr e (AlgEquiv.refl : R ≃ₐ[k] R)
  let h := PrimeSpectrum.homeomorphOfRingEquiv c.toRingEquiv
  exact h.surjective.connectedSpace h.continuous

/-- Finite-base scalar extension has connected closure fibre, from
 the closure and whole-ring tensor-tower comparison. -/
theorem finite_base_connected [Algebra.IsAlgebraic k K] [IsAlgClosed K]
    [ConnectedSpace (PrimeSpectrum (AlgebraicClosure k ⊗[k] R))] :
    ConnectedSpace (PrimeSpectrum ((R ⊗[k] E) ⊗[E] K)) := by
  letI := closed_field_connected (k := k) R K
  let h : PrimeSpectrum (K ⊗[k] R) ≃ₜ PrimeSpectrum ((R ⊗[k] E) ⊗[E] K) :=
    PrimeSpectrum.homeomorphOfRingEquiv (towerRingEquiv (k := k) R E K).symm
  exact h.surjective.connectedSpace h.continuous

end LocalDensityMass.GeometricLangBaseChange
