import LocalDensityMass.Geometry.Smoothening.QuadraticOrthogonalSmooth
import LocalDensityMass.Geometry.Smoothening.QuadraticTangentRank
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.AffineGroupUnitDimension
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.AffineReductionTopology

/-! Same full/reduced even-type quadratic target dimensions.
Smooth point-local geometry and all-scheme group translations
supply dimension. No received dimension, purity or regularity certificate. -/
noncomputable section
open Module CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj
namespace LocalDensityMass.QuadraticOrthogonal
open AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
universe u
variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V] [Module.Free k V]
  {r : ℕ} (b : Basis (Fin r) k V) (Q : QuadraticForm k V)

/-- The represented rational identity has the same counted cotangent module. -/
theorem identityDifferential_finrank_of_polar_det_isUnit
    (hQ : IsUnit (LinearMap.BilinForm.toMatrix b Q.polarBilin).det) :
    Module.finrank k (IdentityDifferential.Module (Ring b Q) (identityCoordinateMap b Q)) =
      r * (r-1) / 2 := by
  have hd := scalar_polar_det_isUnit (T := k) b Q hQ
  have hn : (ScalarExtension.quadratic (T := k) Q).polarBilin.Nondegenerate :=
    (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero (b.baseChange k)).mpr
      (isUnit_iff_ne_zero.mp hd)
  exact identityCotangent_finrank (K := k) b Q hn

/-- Same rational identity localization, not a nonclosed-prime height. -/
theorem identityPoint_krullDim_of_polar_det_isUnit
    (hQ : IsUnit (LinearMap.BilinForm.toMatrix b Q.polarBilin).det) :
    ringKrullDim (RationalIdentity.PointRing (identityCoordinateMap (B := k) b Q)) =
      ((r * (r-1) / 2 : ℕ) : WithBot ENat) := by
  letI : Algebra.Smooth k (Ring b Q) := smooth_of_polar_det_isUnit b Q hQ
  rw [SmoothPointPolynomialChart.point_krullDim_eq_identityRank,
    identityDifferential_finrank_of_polar_det_isUnit b Q hQ]

/-- Whole group dimension at its represented rational identity.
The existing ANY-rational-point group theorem avoids a new unit certificate. -/
theorem krullDim_of_polar_det_isUnit
    (hQ : IsUnit (LinearMap.BilinForm.toMatrix b Q.polarBilin).det) :
    ringKrullDim (Ring b Q) = ((r * (r-1) / 2 : ℕ) : WithBot ENat) := by
  letI : Algebra.FiniteType k (Ring b Q) := finiteType b Q
  letI : GrpObj (affine (A := k) (Ring b Q)) := groupObject b Q
  exact (krullDim_eq_rationalPoint (Ring b Q) (identityCoordinateMap b Q)).trans
    (identityPoint_krullDim_of_polar_det_isUnit b Q hQ)

/-- Full quadratic Spec dimension. -/
theorem schemeDimension_of_polar_det_isUnit
    (hQ : IsUnit (LinearMap.BilinForm.toMatrix b Q.polarBilin).det) :
    topologicalKrullDim (scheme b Q) = ((r * (r-1) / 2 : ℕ) : WithBot ENat) :=
  (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _).trans
    (krullDim_of_polar_det_isUnit b Q hQ)

/-- The nilradical quotient has the same numerical dimension. -/
theorem reduced_krullDim_of_polar_det_isUnit
    (hQ : IsUnit (LinearMap.BilinForm.toMatrix b Q.polarBilin).det) :
    ringKrullDim (Ring b Q ⧸ nilradical (Ring b Q)) =
      ((r * (r-1) / 2 : ℕ) : WithBot ENat) :=
  (AffineReductionTopology.nilradicalQuotient_krullDim (Ring b Q)).trans
    (krullDim_of_polar_det_isUnit b Q hQ)

/-- Same reduced target Spec, with no reduced model identification supplied. -/
theorem reduced_schemeDimension_of_polar_det_isUnit
    (hQ : IsUnit (LinearMap.BilinForm.toMatrix b Q.polarBilin).det) :
    topologicalKrullDim (Spec (CommRingCat.of (Ring b Q ⧸ nilradical (Ring b Q)))) =
      ((r * (r-1) / 2 : ℕ) : WithBot ENat) :=
  (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _).trans
    (reduced_krullDim_of_polar_det_isUnit b Q hQ)
end LocalDensityMass.QuadraticOrthogonal
