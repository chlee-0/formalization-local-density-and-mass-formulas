import LocalDensityMass.Geometry.Smoothening.AdditiveGroupScheme
import LocalDensityMass.Foundations.AffineGeometry.Coordinates.PolynomialPointDimension
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.AffineGroupUnitDimension

/-! Every rational point of the polynomial additive group has height one.
In particular, the augmentation ideal has height one and the coordinate ring
has Krull dimension one. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace LocalDensityMass.AdditiveGroupScheme
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable (k : Type u) [Field k]
local instance dimensionGaGroup : GrpObj (object k) := groupObject k

/-- Every rational polynomial point has height one after renaming. -/
theorem pointIdeal_height_one (ε : Ring k →ₐ[k] k) :
    (RationalIdentity.pointIdeal ε).height = 1 := by
  let e : Ring k ≃ₐ[k] MvPolynomial Unit k :=
    MvPolynomial.renameEquiv k (Equiv.ulift : Index.{u} ≃ Unit)
  let ν : MvPolynomial Unit k →ₐ[k] k := ε.comp e.symm.toAlgHom
  have he : (RationalIdentity.pointIdeal ν).height =
      (RationalIdentity.pointIdeal ε).height :=
    e.symm.toRingEquiv.height_comap (RationalIdentity.pointIdeal ε)
  exact he.symm.trans (by simpa using RationalIdentity.polynomial_pointIdeal_height ν)

/-- The unit ideal has height one, for the ULift coordinate. -/
theorem counit_height_one :
    (RationalIdentity.pointIdeal (AffineEtaleReduction.counit (A := k) (Ring k))).height = 1 :=
  pointIdeal_height_one k _

/-- Global coordinate dimension uses the same rational group unit. -/
theorem coordinate_ringKrullDim_one : ringKrullDim (Ring k) = 1 := by
  rw [AffineEtaleReduction.krullDim_eq_unit (k := k) (Ring k),
    IsLocalization.AtPrime.ringKrullDim_eq_height
      (RationalIdentity.pointIdeal (AffineEtaleReduction.counit (A := k) (Ring k)))
      (RationalIdentity.PointRing (AffineEtaleReduction.counit (A := k) (Ring k))),
    counit_height_one]
  rfl

/-- The literal additive GROUP SCHEME has dimension one over every field. -/
theorem dimension_one : topologicalKrullDim (object k).left = 1 :=
  (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim (Ring k)).trans
    (coordinate_ringKrullDim_one k)

end LocalDensityMass.AdditiveGroupScheme
