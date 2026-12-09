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
open CategoryTheory AlgebraicGeometry IsLocalRing
open scoped TensorProduct
universe u
namespace LocalDensityMass.ReducedCoordinates
variable {k R T : Type u} [CommRing k] [CommRing R] [Algebra k R]
  [CommRing T] [Algebra k T] [IsReduced T]

/-- Every nilpotent coefficient vanishes in the reduced receiving ring. -/
theorem nilradical_le_ker (f : R →ₐ[k] T) : nilradical R ≤ RingHom.ker f.toRingHom := by
  intro r hr
  exact ((mem_nilradical.mp hr).map f).eq_zero

/-- Unique whole-coordinate descent through the literal nilradical quotient. -/
def factor (f : R →ₐ[k] T) : R ⧸ nilradical R →ₐ[k] T :=
  Ideal.Quotient.liftₐ _ f (nilradical_le_ker f)

theorem factor_comp (f : R →ₐ[k] T) :
    (factor f).comp (Ideal.Quotient.mkₐ k (nilradical R)) = f :=
  Ideal.Quotient.liftₐ_comp _ _ _

theorem factor_unique (f : R →ₐ[k] T) (g : R ⧸ nilradical R →ₐ[k] T)
    (h : g.comp (Ideal.Quotient.mkₐ k (nilradical R)) = f) : g = factor f := by
  apply AlgHom.ext
  intro z
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
  exact AlgHom.congr_fun h r

/-- Every reduced algebra test, including fields and the zero ring, has the
same full coordinates. No group object is assumed on the quotient. -/
def testsEquiv : (R ⧸ nilradical R →ₐ[k] T) ≃ (R →ₐ[k] T) where
  toFun g := g.comp (Ideal.Quotient.mkₐ k (nilradical R))
  invFun := factor
  left_inv g := (factor_unique _ g rfl).symm
  right_inv := factor_comp

/-- Descent commutes with every map between reduced receiving algebras. -/
theorem factor_natural {S : Type u} [CommRing S] [Algebra k S] [IsReduced S]
    (f : R →ₐ[k] T) (ρ : T →ₐ[k] S) :
    ρ.comp (factor f) = factor (ρ.comp f) := by
  apply factor_unique
  rw [AlgHom.comp_assoc, factor_comp]
end LocalDensityMass.ReducedCoordinates
