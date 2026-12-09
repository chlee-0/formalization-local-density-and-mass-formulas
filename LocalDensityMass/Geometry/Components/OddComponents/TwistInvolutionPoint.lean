import LocalDensityMass.Geometry.Components.OddComponents.AuxiliaryPlaneTwist
import LocalDensityMass.Geometry.Components.ReflectionAndDickson.IntegralReflectionPointBasic
import LocalDensityMass.Foundations.OrthogonalGroups.PointIsometryBasic
import LocalDensityMass.Geometry.Smoothening.NaiveOrthogonalGroup

/-! The involution R = I - D in `lem:auxiliary-plane-twist` as an A-point
of the naive orthogonal scheme of M = multiHyperbolicSum. It is the point
of the integral isometry `twistInvolution`, recovered by
`originalPointIsometry`. Its matrix is the R in σ(P) = RP from
`twistMatrixP_sigma`. Both R and every base-changed point R_T square to
one. Every A-algebra endomorphism σ of T fixes R_T, so σ(R_T) * R_T = 1. -/
noncomputable section
namespace LocalDensityMass.BasedLattice
open Matrix
universe u v
variable {A F : Type u} {κ : Type v} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2] {n k : ℕ}
variable (D : DyadicBase A κ) (L : BasedLattice A F n) (t : Fin k → ℕ)

/-- The same integral involution R as an A-point of the naive
orthogonal scheme of M = multiHyperbolicSum. -/
def twistInvolutionNaivePoint :
    NaiveOrthogonal.Point (multiHyperbolicSum D L t).gram A :=
  NaiveOrthogonal.ofIsometry (multiHyperbolicSum D L t).gram
    (Pi.basisFun A (Fin (n+2*k))) (multiHyperbolicSum D L t).h
    (by simp [h,LinearMap.BilinForm.toMatrix_basisFun])
    (twistInvolution D L t).toLinearEquiv
    (fun x y => IntegralIsometry.pairing (twistInvolution D L t) x y)

/-- The point matrix is the standard matrix of the same involution, i.e. the R of
`twistMatrixP_sigma`. -/
theorem twistInvolutionNaivePoint_matrix :
    (twistInvolutionNaivePoint D L t).matrix =
      (twistInvolution D L t).toLinearEquiv.toLinearMap.toMatrix' := by
  change LinearMap.toMatrix (Pi.basisFun A (Fin (n+2*k))) (Pi.basisFun A (Fin (n+2*k)))
    (twistInvolution D L t).toLinearEquiv.toLinearMap = _
  rw [LinearMap.toMatrix_eq_toMatrix']

/-- The point returns the same integral isometry. -/
theorem originalPointIsometry_twistInvolutionNaivePoint :
    (multiHyperbolicSum D L t).originalPointIsometry (twistInvolutionNaivePoint D L t) =
      twistInvolution D L t := by
  apply DFunLike.coe_injective
  funext x
  rw [originalPointIsometry_apply, twistInvolutionNaivePoint_matrix,
    LinearMap.toMatrix'_mulVec]
  rfl

/-- R * R = 1 in the group of A-points, transported from `twistInvolution_sq`. -/
theorem twistInvolutionNaivePoint_mul_self :
    twistInvolutionNaivePoint D L t * twistInvolutionNaivePoint D L t = 1 := by
  apply NaiveOrthogonal.Point.matrix_injective
  change (twistInvolutionNaivePoint D L t).matrix * (twistInvolutionNaivePoint D L t).matrix = 1
  have hsq : ∀ x, twistInvolution D L t (twistInvolution D L t x) = x := fun x =>
    DFunLike.congr_fun (twistInvolution_sq D L t) x
  have hc : (twistInvolution D L t).toLinearEquiv.toLinearMap.comp
      (twistInvolution D L t).toLinearEquiv.toLinearMap = LinearMap.id :=
    LinearMap.ext fun x => hsq x
  rw [twistInvolutionNaivePoint_matrix, ← LinearMap.toMatrix'_comp, hc, LinearMap.toMatrix'_id]

/-- R is its inverse in the point group. -/
theorem twistInvolutionNaivePoint_inv :
    (twistInvolutionNaivePoint D L t)⁻¹ = twistInvolutionNaivePoint D L t :=
  inv_eq_of_mul_eq_one_right (twistInvolutionNaivePoint_mul_self D L t)

/-- Over every A-algebra T, the base-changed point satisfies R_T * R_T = 1. -/
theorem twistInvolutionNaivePoint_map_mul_self {T : Type*} [CommRing T] [Algebra A T] :
    NaiveOrthogonal.Point.mapHom _ (Algebra.ofId A T) (twistInvolutionNaivePoint D L t) *
      NaiveOrthogonal.Point.mapHom _ (Algebra.ofId A T) (twistInvolutionNaivePoint D L t) =
        1 := by
  rw [← map_mul, twistInvolutionNaivePoint_mul_self, map_one]

/-- Every A-algebra endomorphism sigma of T fixes the base-changed point R_T, because
its coefficients come from A. -/
theorem twistInvolutionNaivePoint_map_sigma {T : Type*} [CommRing T] [Algebra A T]
    (σ : T →ₐ[A] T) :
    NaiveOrthogonal.Point.mapHom _ σ
        (NaiveOrthogonal.Point.mapHom _ (Algebra.ofId A T) (twistInvolutionNaivePoint D L t)) =
      NaiveOrthogonal.Point.mapHom _ (Algebra.ofId A T) (twistInvolutionNaivePoint D L t) := by
  apply NaiveOrthogonal.Point.matrix_injective
  ext a b
  change σ (Algebra.ofId A T ((twistInvolutionNaivePoint D L t).matrix a b)) =
    Algebra.ofId A T ((twistInvolutionNaivePoint D L t).matrix a b)
  rw [Algebra.ofId_apply]
  exact σ.commutes _

/-- The general premise sigma(R_T) * R_T = 1 for every A-algebra endomorphism sigma. -/
theorem twistInvolutionNaivePoint_sigma_mul_self {T : Type*} [CommRing T] [Algebra A T]
    (σ : T →ₐ[A] T) :
    NaiveOrthogonal.Point.mapHom _ σ
        (NaiveOrthogonal.Point.mapHom _ (Algebra.ofId A T) (twistInvolutionNaivePoint D L t)) *
      NaiveOrthogonal.Point.mapHom _ (Algebra.ofId A T) (twistInvolutionNaivePoint D L t) =
        1 := by
  rw [twistInvolutionNaivePoint_map_sigma]
  exact twistInvolutionNaivePoint_map_mul_self D L t

end LocalDensityMass.BasedLattice
