import LocalDensityMass.Foundations.GroupCentres.AffineCenterElementaryFirstPrimitive
import LocalDensityMass.Foundations.HopfAlgebras.UnitriangularFirstPrimitive
import LocalDensityMass.Geometry.Components.RationalDescent.IdentityCentralPrimitiveFrobenius
import LocalDensityMass.Geometry.Kernel.Unipotence.IdentityKernelUnitriangular
import LocalDensityMass.Foundations.Representations.IdentityCentralPrimitiveCharacters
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
local instance elementaryFirstPrimitiveAmbientGroup : GrpObj (L.reducedKernelIdentityObject D m hm) :=
  L.reducedKernelIdentityGroup D m hm

local instance elementaryFirstPrimitiveAmbientAffine : IsAffine (L.reducedKernelIdentityObject D m hm).left :=
  inferInstanceAs (IsAffine (Spec _))
local instance elementaryFirstPrimitiveAmbientFinite : LocallyOfFiniteType (L.reducedKernelIdentityObject D m hm).hom := by
  letI := (L.residualReducedKernel_geometry D m hm).2.1
  letI := L.reducedKernelIdentityInclusion_closed D m hm
  rw [← (L.reducedKernelIdentityInclusion D m hm).w]
  infer_instance

local instance elementaryFirstPrimitiveAmbientSmooth : Smooth (L.reducedKernelIdentityObject D m hm).hom :=
  L.reducedKernelIdentity_smooth D m hm
local instance firstPrimitiveSourceGroup : GrpObj (L.identityCentralElementaryObject D m hm) :=
  L.identityCentralElementaryGroup D m hm
local instance firstPrimitiveSourceAffine : IsAffine (L.identityCentralElementaryObject D m hm).left :=
  (L.identityCentralElementary_geometry D m hm).1

local instance firstPrimitiveGroup : GrpObj (L.reducedKernelIdentityObject D m hm) :=
  L.reducedKernelIdentityGroup D m hm
local instance firstPrimitiveCoordinateGroup : GrpObj (AffineEtaleReduction.affine (A := κ)
    (L.identityCentralElementaryGamma D m hm)) := AffineFieldFlat.coordinateGroup _
local instance firstPrimitiveOwnHopf : HopfAlgebra κ (L.identityCentralElementaryGamma D m hm) :=
  L.identityCentralElementaryHopf D m hm

local instance firstPrimitiveGa : GrpObj (AdditiveGroupScheme.object κ) := AdditiveGroupScheme.groupObject κ

/-- Inclusion and unitriangular embedding,through both Gamma iso directions. -/
theorem identityCentralElementaryGamma_unitriangular :
    ∃ N : ℕ, ∃ f : AffineEtaleReduction.affine (A := κ)
      (L.identityCentralElementaryGamma D m hm) ⟶ Unitriangular.object κ N,
      IsClosedImmersion f.left ∧ (letI := Unitriangular.groupObject κ N; IsMonHom f) :=
  AffineCenter.centralElementaryGamma_unitriangular (L.reducedKernelIdentityObject D m hm) (L.reducedKernelIdentity_unipotent D m hm)

 theorem identityCentralElementaryGamma_identity_ne_one
    (hU : 0 < topologicalKrullDim (L.reducedKernelIdentityObject D m hm).left) :
    (𝟙 (AffineEtaleReduction.affine (A := κ) (L.identityCentralElementaryGamma D m hm))) ≠ 1 :=
  AffineCenter.centralElementaryGamma_identity_ne_one (L.reducedKernelIdentityObject D m hm) (L.reducedKernelIdentity_unipotent D m hm) (hconn := L.identityGeometricClosure_connected D m hm) hU

/-- Same E produces a nonzero primitive;none is supplied as a premise. -/
theorem identityCentralElementaryGamma_exists_nonzero_primitive
    (hU : 0 < topologicalKrullDim (L.reducedKernelIdentityObject D m hm).left) :
    ∃ r : L.identityCentralElementaryGamma D m hm, r ≠ 0 ∧ Bialgebra.IsPrimitiveElem κ r :=
  AffineCenter.centralElementaryGamma_exists_nonzero_primitive (L.reducedKernelIdentityObject D m hm) (L.reducedKernelIdentity_unipotent D m hm) (hconn := L.identityGeometricClosure_connected D m hm) hU

 theorem identityCentralPrimitives_exists_nonzero
    (hU : 0 < topologicalKrullDim (L.reducedKernelIdentityObject D m hm).left) :
    ∃ r : L.identityCentralPrimitives D m hm, r ≠ 0 :=
  AffineCenter.centralPrimitives_exists_nonzero (L.reducedKernelIdentityObject D m hm) (L.reducedKernelIdentity_unipotent D m hm) (hconn := L.identityGeometricClosure_connected D m hm) hU

/-- Group character differs from the zero-coordinate map. -/
theorem identityCentral_exists_nonzero_character
    (hU : 0 < topologicalKrullDim (L.reducedKernelIdentityObject D m hm).left) :
    ∃ r : L.identityCentralElementaryGamma D m hm, r ≠ 0 ∧
      IsMonHom (L.identityCentralPrimitiveMap D m hm r) ∧
      L.identityCentralPrimitiveMap D m hm r ≠ L.identityCentralPrimitiveMap D m hm 0 :=
  AffineCenter.central_exists_nonzero_character (L.reducedKernelIdentityObject D m hm) (L.reducedKernelIdentity_unipotent D m hm) (hconn := L.identityGeometricClosure_connected D m hm) hU

end LocalDensityMass.BasedLattice
