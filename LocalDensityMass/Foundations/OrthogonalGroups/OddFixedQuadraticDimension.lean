import LocalDensityMass.Geometry.Smoothening.OddFixedTangentRank
import LocalDensityMass.Geometry.Smoothening.OddFixedQuadraticSmooth
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.AffineGroupUnitDimension

/-! Same fixed quotient: its smoothness and counted cotangent give local
and global dimension, with the represented counit and group translations. -/
noncomputable section
open Module CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj
namespace LocalDensityMass.QuadraticOrthogonal
open AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
universe u
variable {k V : Type u} [Field k] [CharP k 2] [AddCommGroup V] [Module k V]
  [Module.Free k V] {r : ℕ} (b : Basis (Fin r) k V) (Q : QuadraticForm k V) (r₀ : V)

/-- Fixed identity differential, without a received local model. -/
theorem fixedIdentityDifferential_finrank (hQr : Q r₀≠0)
    (hker : LinearMap.ker Q.polarBilin=Submodule.span k {r₀}) :
    Module.finrank k (IdentityDifferential.Module (FixedRadicalRing b Q r₀)
      (fixedIdentityCoordinateMap (T := k) b Q r₀)) = r*(r-1)/2 :=
  fixedIdentityCotangent_finrank (K := k) b Q r₀ hQr hker

/-- Rational point-local dimension of the same smooth fixed quotient. -/
theorem fixedIdentityPoint_krullDim (hQr : Q r₀≠0)
    (hker : LinearMap.ker Q.polarBilin=Submodule.span k {r₀}) :
    ringKrullDim (RationalIdentity.PointRing (fixedIdentityCoordinateMap (T := k) b Q r₀)) =
      ((r*(r-1)/2 : ℕ) : WithBot ENat) := by
  letI : Algebra.Smooth k (FixedRadicalRing b Q r₀) := fixedRing_smooth b Q r₀ hQr hker
  rw [SmoothPointPolynomialChart.point_krullDim_eq_identityRank,
    fixedIdentityDifferential_finrank b Q r₀ hQr hker]

/-- All-scheme fixed group and counit give global dimension. -/
theorem fixedRing_krullDim (hQr : Q r₀≠0)
    (hker : LinearMap.ker Q.polarBilin=Submodule.span k {r₀}) :
    ringKrullDim (FixedRadicalRing b Q r₀) = ((r*(r-1)/2 : ℕ) : WithBot ENat) := by
  letI : Algebra.FiniteType k (FixedRadicalRing b Q r₀) := fixedFiniteType b Q r₀
  letI : GrpObj (affine (A := k) (FixedRadicalRing b Q r₀)) := fixedGroupObject b Q r₀
  exact (krullDim_eq_rationalPoint (FixedRadicalRing b Q r₀)
    (fixedIdentityCoordinateMap (T := k) b Q r₀)).trans
      (fixedIdentityPoint_krullDim b Q r₀ hQr hker)
end LocalDensityMass.QuadraticOrthogonal
