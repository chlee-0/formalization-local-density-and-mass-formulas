import LocalDensityMass.Geometry.Smoothening.AffineCenterElementaryHopf
import LocalDensityMass.Foundations.GroupSchemes.IdentityCentralPowerPositive
import LocalDensityMass.Geometry.Smoothening.AffineHopf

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
local instance elementaryGammaHopfAmbientGroup : GrpObj (L.reducedKernelIdentityObject D m hm) :=
  L.reducedKernelIdentityGroup D m hm

local instance elementaryGammaHopfAmbientAffine : IsAffine (L.reducedKernelIdentityObject D m hm).left :=
  inferInstanceAs (IsAffine (Spec _))
local instance elementaryGammaHopfAmbientFinite : LocallyOfFiniteType (L.reducedKernelIdentityObject D m hm).hom := by
  letI := (L.residualReducedKernel_geometry D m hm).2.1
  letI := L.reducedKernelIdentityInclusion_closed D m hm
  rw [← (L.reducedKernelIdentityInclusion D m hm).w]
  infer_instance

local instance gammaHopfSourceGroup : GrpObj (L.identityCentralElementaryObject D m hm) :=
  L.identityCentralElementaryGroup D m hm
local instance gammaHopfSourceAffine : IsAffine (L.identityCentralElementaryObject D m hm).left :=
  (L.identityCentralElementary_geometry D m hm).1

/-- Same base-field Gamma algebra, not a polynomial or Hopf model. -/
abbrev identityCentralElementaryGamma := NaiveOrthogonal.globalRing
  (L.identityCentralElementaryObject D m hm)
local instance gammaHopfCoordinateGroup : GrpObj (AffineEtaleReduction.affine (A := κ)
    (L.identityCentralElementaryGamma D m hm)) := AffineFieldFlat.coordinateGroup _

/-- Group/whole Gamma-Spec isomorphism constructs Hopf data. -/
def identityCentralElementaryHopf : HopfAlgebra κ (L.identityCentralElementaryGamma D m hm) :=
  AffineHopf.hopf _
local instance gammaHopfOwnHopf : HopfAlgebra κ (L.identityCentralElementaryGamma D m hm) :=
  L.identityCentralElementaryHopf D m hm

/-- Both group diagrams of both Gamma isomorphism directions. -/
theorem identityCentralElementaryGamma_group_iso :
    IsMonHom (ComponentAffine.globalIso (L.identityCentralElementaryObject D m hm)).hom ∧
      IsMonHom (ComponentAffine.globalIso (L.identityCentralElementaryObject D m hm)).inv :=
  AffineCenter.centralElementaryGamma_group_iso (L.reducedKernelIdentityObject D m hm)

theorem identityCentralElementaryGamma_comul :
    Bialgebra.comulAlgHom κ (L.identityCentralElementaryGamma D m hm) =
      AffineEtaleReduction.comultiplication (A := κ) (L.identityCentralElementaryGamma D m hm) :=
  AffineCenter.centralElementaryGamma_comul (L.reducedKernelIdentityObject D m hm)
theorem identityCentralElementaryGamma_counit :
    Bialgebra.counitAlgHom κ (L.identityCentralElementaryGamma D m hm) =
      AffineEtaleReduction.counit (A := κ) (L.identityCentralElementaryGamma D m hm) :=
  AffineCenter.centralElementaryGamma_counit (L.reducedKernelIdentityObject D m hm)
theorem identityCentralElementaryGamma_antipode :
    HopfAlgebra.antipode κ (A := L.identityCentralElementaryGamma D m hm) =
      (AffineEtaleReduction.coinverse (A := κ) (L.identityCentralElementaryGamma D m hm)).toLinearMap :=
  AffineCenter.centralElementaryGamma_antipode (L.reducedKernelIdentityObject D m hm)

theorem identityCentralElementaryGamma_primitive_iff (r : L.identityCentralElementaryGamma D m hm) :
    Bialgebra.IsPrimitiveElem κ r ↔ AffineEtaleReduction.comultiplication (A := κ)
      (L.identityCentralElementaryGamma D m hm) r = 1 ⊗ₜ[κ] r + r ⊗ₜ[κ] 1 :=
  AffineCenter.centralElementaryGamma_primitive_iff (L.reducedKernelIdentityObject D m hm) r

theorem identityCentralElementaryGamma_primitive_counit
    (r : L.identityCentralElementaryGamma D m hm) (hr : Bialgebra.IsPrimitiveElem κ r) :
    AffineEtaleReduction.counit (A := κ) (L.identityCentralElementaryGamma D m hm) r = 0 :=
  AffineCenter.centralElementaryGamma_primitive_counit (L.reducedKernelIdentityObject D m hm) r hr

theorem identityCentralElementaryGamma_primitive_coinverse
    (r : L.identityCentralElementaryGamma D m hm) (hr : Bialgebra.IsPrimitiveElem κ r) :
    AffineEtaleReduction.coinverse (A := κ) (L.identityCentralElementaryGamma D m hm) r = -r :=
  AffineCenter.centralElementaryGamma_primitive_coinverse (L.reducedKernelIdentityObject D m hm) r hr

end LocalDensityMass.BasedLattice
