import LocalDensityMass.Geometry.Components.RationalDescent.AffineCenterElementaryFrobenius
import LocalDensityMass.Foundations.GroupSchemes.IdentityCentralPowerPositive
import LocalDensityMass.Geometry.Smoothening.IdentityCentralGammaHopf
import LocalDensityMass.Foundations.Representations.IdentityCentralPrimitiveCharacters
import LocalDensityMass.Geometry.Components.RationalDescent.PrimitiveFrobeniusCoordinates

noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
namespace LocalDensityMass.BasedLattice
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
local instance elementaryPrimitiveFrobeniusAmbientGroup : GrpObj (L.reducedKernelIdentityObject D m hm) :=
  L.reducedKernelIdentityGroup D m hm

local instance elementaryPrimitiveFrobeniusAmbientAffine : IsAffine (L.reducedKernelIdentityObject D m hm).left :=
  inferInstanceAs (IsAffine (Spec _))
local instance elementaryPrimitiveFrobeniusAmbientFinite : LocallyOfFiniteType (L.reducedKernelIdentityObject D m hm).hom := by
  letI := (L.residualReducedKernel_geometry D m hm).2.1
  letI := L.reducedKernelIdentityInclusion_closed D m hm
  rw [← (L.reducedKernelIdentityInclusion D m hm).w]
  infer_instance

local instance frobeniusSourceGroup : GrpObj (L.identityCentralElementaryObject D m hm) :=
  L.identityCentralElementaryGroup D m hm
local instance frobeniusSourceAffine : IsAffine (L.identityCentralElementaryObject D m hm).left :=
  (L.identityCentralElementary_geometry D m hm).1

local instance frobeniusCoordinateGroup : GrpObj (AffineEtaleReduction.affine (A := κ)
    (L.identityCentralElementaryGamma D m hm)) := AffineFieldFlat.coordinateGroup _
local instance frobeniusSourceHopf : HopfAlgebra κ (L.identityCentralElementaryGamma D m hm) :=
  L.identityCentralElementaryHopf D m hm
local instance frobeniusSourceGa : GrpObj (AdditiveGroupScheme.object κ) := AdditiveGroupScheme.groupObject κ

local instance frobeniusOwnReducedScheme : IsReduced (L.identityCentralElementaryObject D m hm).left :=
  (L.identityCentralElementary_geometry D m hm).2.2
local instance frobeniusOwnReducedGamma : _root_.IsReduced
    (L.identityCentralElementaryGamma D m hm) := inferInstance
local instance frobeniusOwnConnectedSpectrum : ConnectedSpace
    (PrimeSpectrum (L.identityCentralElementaryGamma D m hm)) := by
  letI := L.identityCentralElementary_connected D m hm
  let e := ComponentAffine.globalIso (L.identityCentralElementaryObject D m hm)
  exact e.hom.left.homeomorph.surjective.connectedSpace e.hom.left.continuous

/-- Primitive submodule of the same Gamma(E). -/
abbrev identityCentralPrimitives := PrimitiveFrobeniusCoordinates.Carrier κ
  (L.identityCentralElementaryGamma D m hm)

def identityCentralPrimitiveFrobenius : L.identityCentralPrimitives D m hm →+
    L.identityCentralPrimitives D m hm :=
  AffineCenter.centralPrimitiveFrobenius (L.reducedKernelIdentityObject D m hm)

theorem identityCentralPrimitiveFrobenius_value
    (r : L.identityCentralPrimitives D m hm) :
    (L.identityCentralPrimitiveFrobenius D m hm r : L.identityCentralElementaryGamma D m hm) =
      (r : L.identityCentralElementaryGamma D m hm)^2 :=
  AffineCenter.centralPrimitiveFrobenius_value (L.reducedKernelIdentityObject D m hm) r

theorem identityCentralPrimitiveFrobenius_smul
    (c : κ) (r : L.identityCentralPrimitives D m hm) :
    L.identityCentralPrimitiveFrobenius D m hm (c • r) =
      c^2 • L.identityCentralPrimitiveFrobenius D m hm r :=
  AffineCenter.centralPrimitiveFrobenius_smul (L.reducedKernelIdentityObject D m hm) c r

theorem identityCentralPrimitiveFrobenius_iterate
    (j : ℕ) (r : L.identityCentralPrimitives D m hm) :
    ((L.identityCentralPrimitiveFrobenius D m hm)^[j] r :
      L.identityCentralElementaryGamma D m hm) =
      (r : L.identityCentralElementaryGamma D m hm)^(2^j) :=
  AffineCenter.centralPrimitiveFrobenius_iterate (L.reducedKernelIdentityObject D m hm) j r

theorem identityCentralPrimitiveFrobenius_iterate_smul
    (j : ℕ) (c : κ) (r : L.identityCentralPrimitives D m hm) :
    (L.identityCentralPrimitiveFrobenius D m hm)^[j] (c • r) =
      c^(2^j) • (L.identityCentralPrimitiveFrobenius D m hm)^[j] r :=
  AffineCenter.centralPrimitiveFrobenius_iterate_smul (L.reducedKernelIdentityObject D m hm) j c r

/-- Every nonzero augmented coefficient has injective polynomial evaluation. -/
theorem identityCentralGamma_aeval_injective
    (r : L.identityCentralElementaryGamma D m hm)
    (hε : AffineEtaleReduction.counit (A := κ) (L.identityCentralElementaryGamma D m hm) r = 0)
    (hr : r ≠ 0) : Function.Injective (Polynomial.aeval r :
      Polynomial κ →ₐ[κ] L.identityCentralElementaryGamma D m hm) :=
  AffineCenter.centralGamma_aeval_injective (L.reducedKernelIdentityObject D m hm) r hε hr

theorem identityCentralPrimitive_aeval_injective
    (r : L.identityCentralPrimitives D m hm) (hr : r ≠ 0) :
    Function.Injective (Polynomial.aeval (r : L.identityCentralElementaryGamma D m hm) :
      Polynomial κ →ₐ[κ] L.identityCentralElementaryGamma D m hm) :=
  AffineCenter.centralPrimitive_aeval_injective (L.reducedKernelIdentityObject D m hm) r hr

def identityCentralPrimitiveFiniteAction (a : ℕ →₀ κ)
    (r : L.identityCentralPrimitives D m hm) : L.identityCentralPrimitives D m hm :=
  AffineCenter.centralPrimitiveFiniteAction (L.reducedKernelIdentityObject D m hm) a r

/-- Whole finite Frobenius-polynomial no-annihilator law, no supplied torsion certificate. -/
theorem identityCentralPrimitiveFiniteAction_eq_zero_iff
    (a : ℕ →₀ κ) (r : L.identityCentralPrimitives D m hm) :
    L.identityCentralPrimitiveFiniteAction D m hm a r = 0 ↔ a = 0 ∨ r = 0 :=
  AffineCenter.centralPrimitiveFiniteAction_eq_zero_iff (L.reducedKernelIdentityObject D m hm) a r

/-- The E character on every scheme test evaluates its Frobenius iterate. -/
theorem identityCentralPrimitiveFrobenius_character_value
    (j : ℕ) (r : L.identityCentralPrimitives D m hm)
    (X : Over (NaiveOrthogonal.Base (A := κ)))
    (p : X ⟶ L.identityCentralElementaryObject D m hm) :
    (AdditiveGroupScheme.schemePointsMulEquiv κ X (p ≫ L.identityCentralPrimitiveMap D m hm
      ((L.identityCentralPrimitiveFrobenius D m hm)^[j] r :
        L.identityCentralElementaryGamma D m hm))).toAdd =
      ((AdditiveGroupScheme.schemePointsMulEquiv κ X
        (p ≫ L.identityCentralPrimitiveMap D m hm r.1)).toAdd)^(2^j) :=
  AffineCenter.centralPrimitiveFrobenius_character_value (L.reducedKernelIdentityObject D m hm) j r X p

end LocalDensityMass.BasedLattice
