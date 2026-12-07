import LocalDensityMass.Geometry.Components.RationalDescent.PrimitiveFrobeniusSkewModule
import LocalDensityMass.Geometry.Components.RationalDescent.AffineCenterElementaryFrobenius
import LocalDensityMass.Foundations.GroupCentres.AffineCenterPowerReduction
import LocalDensityMass.Geometry.Smoothening.AffineCenterElementaryHopf
import LocalDensityMass.Foundations.GroupCentres.AffineCenterElementaryCharacters
import LocalDensityMass.Geometry.Components.RationalDescent.PrimitiveFrobeniusCoordinates

noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
open scoped LocalDensityMass.PrimitiveFrobeniusSkewModule
namespace LocalDensityMass.AffineCenter
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {κ : Type u} [Field κ] [Fintype κ] [CharP κ 2]
  (G : Over (NaiveOrthogonal.Base (A := κ))) [GrpObj G] [IsAffine G.left] [LocallyOfFiniteType G.hom]

local instance skewSourceGroup : GrpObj (centralElementaryObject G) :=
  centralElementaryGroup G
local instance skewSourceAffine : IsAffine (centralElementaryObject G).left :=
  (centralElementary_geometry G).1

local instance skewCoordinateGroup : GrpObj (AffineEtaleReduction.affine (A := κ)
    (centralElementaryGamma G)) := AffineFieldFlat.coordinateGroup _
local instance skewSourceHopf : HopfAlgebra κ (centralElementaryGamma G) :=
  centralElementaryHopf G
local instance skewSourceGa : GrpObj (AdditiveGroupScheme.object κ) := AdditiveGroupScheme.groupObject κ

local instance skewOwnReducedScheme : IsReduced (centralElementaryObject G).left :=
  (centralElementary_geometry G).2.2
local instance skewOwnReducedGamma : _root_.IsReduced
    (centralElementaryGamma G) := inferInstance
local instance skewOwnConnectedSpectrum : ConnectedSpace
    (PrimeSpectrum (centralElementaryGamma G)) := by
  letI := centralElementary_connected G
  let e := ComponentAffine.globalIso (centralElementaryObject G)
  exact e.hom.left.homeomorph.surjective.connectedSpace e.hom.left.continuous

/-- Skew ring, with its coefficient Frobenius action. -/
abbrev centralFrobeniusSkewRing := SkewPolynomial κ

def centralPrimitiveSkewModule :
    Module (SkewPolynomial κ)
      (centralPrimitives G) :=
  PrimitiveFrobeniusSkewModule.primitiveModule κ _

theorem centralPrimitiveSkew_constant (c : κ)
    (r : centralPrimitives G) :
    letI := centralPrimitiveSkewModule G
    (SkewPolynomial.C c) • r = c • r := by
  letI := centralPrimitiveSkewModule G
  exact PrimitiveFrobeniusSkewModule.constant_smul κ _ c r

theorem centralPrimitiveSkew_variable
    (r : centralPrimitives G) :
    letI := centralPrimitiveSkewModule G
    (SkewPolynomial.X : SkewPolynomial κ) • r =
      centralPrimitiveFrobenius G r := by
  letI := centralPrimitiveSkewModule G
  exact PrimitiveFrobeniusSkewModule.variable_smul κ _ r

theorem centralPrimitiveSkew_whole
    (p : SkewPolynomial κ) (r : centralPrimitives G) :
    letI := centralPrimitiveSkewModule G
    p • r = centralPrimitiveFiniteAction G
      (PrimitiveFrobeniusSkewModule.coefficients κ p) r := by
  letI := centralPrimitiveSkewModule G
  exact PrimitiveFrobeniusSkewModule.smul_eq_finiteAction κ _ p r

theorem centralPrimitiveSkew_eq_zero_iff
    (p : SkewPolynomial κ) (r : centralPrimitives G) :
    letI := centralPrimitiveSkewModule G
    p • r = 0 ↔ p = 0 ∨ r = 0 := by
  letI := centralPrimitiveSkewModule G
  exact PrimitiveFrobeniusSkewModule.smul_eq_zero_iff κ _ p r

/-- The same constructed primitive module has torsion-freeness, not a supplied premise. -/
theorem centralPrimitiveSkewTorsionFree :
    letI := centralPrimitiveSkewModule G
    Module.IsTorsionFree (SkewPolynomial κ) (centralPrimitives G) := by
  letI := centralPrimitiveSkewModule G
  exact PrimitiveFrobeniusSkewModule.primitiveTorsionFree κ _

end LocalDensityMass.AffineCenter
