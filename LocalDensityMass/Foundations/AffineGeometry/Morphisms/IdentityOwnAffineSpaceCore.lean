import LocalDensityMass.Geometry.Kernel.Unipotence.UnipotentAffineSpace
import LocalDensityMass.Geometry.Kernel.IdentityComponent.KernelIdentitySmooth
import LocalDensityMass.Geometry.Kernel.Unipotence.IdentityKernelUnipotenceBasic

/-! Affine-space comparison for same U0 and its finite scheme dimension. The numerical d-dim H formula remains separate. -/
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory
open scoped TensorProduct
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
local instance ownU0SpaceGroup : GrpObj (L.reducedKernelIdentityObject D m hm) :=
  L.reducedKernelIdentityGroup D m hm
local instance ownU0SpaceAffine : IsAffine (L.reducedKernelIdentityObject D m hm).left :=
  inferInstanceAs (IsAffine (Spec _))
local instance ownU0SpaceSmooth : Smooth (L.reducedKernelIdentityObject D m hm).hom :=
  L.reducedKernelIdentity_smooth D m hm
local instance schemeOwnU0SpaceGroup : GrpObj (AffineEtaleReduction.affine (A := κ)
    (L.reducedKernelIdentityRing D m hm)) := L.reducedKernelIdentityGroup D m hm
local instance ownU0SpaceFinite : LocallyOfFiniteType (L.reducedKernelIdentityObject D m hm).hom :=
  inferInstance
local instance ownU0SpaceReduced : IsReduced (L.reducedKernelIdentityObject D m hm).left :=
  L.reducedKernelIdentity_reduced D m hm
local instance ownU0SpaceConnected : ConnectedSpace (L.reducedKernelIdentityObject D m hm).left :=
  L.reducedKernelIdentity_connected D m hm

/-- Whole closure and both scalar-coordinate Iso legs supply
geometric connectedness. No coordinate or model certificate is received. -/
theorem u0OwnAffineSpace_geometricCoordinate_connected :
    ConnectedSpace (AffineCenter.geometricCoordinateObject
      (L.reducedKernelIdentityObject D m hm) (AlgebraicClosure κ)).left := by
  let T := Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) (AlgebraicClosure κ))
  let i : T.obj (L.reducedKernelIdentityObject D m hm) ≅
      AffineEtaleReduction.affine (A := AlgebraicClosure κ)
        (AlgebraicClosure κ ⊗[κ] L.reducedKernelIdentityRing D m hm) :=
    LeftTensorGroup.iso (k := κ) (L.reducedKernelIdentityRing D m hm) (AlgebraicClosure κ)
  letI : ConnectedSpace (AffineEtaleReduction.affine (A := AlgebraicClosure κ)
      (AlgebraicClosure κ ⊗[κ] L.reducedKernelIdentityRing D m hm)).left :=
    L.reducedKernelIdentity_geometricallyConnected D m hm
  letI : ConnectedSpace (T.obj (L.reducedKernelIdentityObject D m hm)).left :=
    i.inv.left.homeomorph.surjective.connectedSpace i.inv.left.continuous
  let e := AffineCenter.geometricCoordinateIso
    (L.reducedKernelIdentityObject D m hm) (AlgebraicClosure κ)
  exact e.hom.left.homeomorph.surjective.connectedSpace e.hom.left.continuous

local instance ownU0SpaceGeometricConnected : ConnectedSpace
    (AffineCenter.geometricCoordinateObject (L.reducedKernelIdentityObject D m hm)
      (AlgebraicClosure κ)).left := L.u0OwnAffineSpace_geometricCoordinate_connected D m hm

/-- The same U-circ is affine space in every finite
natural dimension equal to its scheme dimension. No model or split premise. -/
theorem reducedKernelIdentity_affineSpace_of_dimension (t : ℕ)
    (hd : topologicalKrullDim (L.reducedKernelIdentityObject D m hm).left =
      (t : WithBot ENat)) :
    Nonempty (L.reducedKernelIdentityObject D m hm ≅
      FiniteAffineSpaceCoordinates.coordinateAlgebra κ t) :=
  UnipotentAffineSpace.exists_nativeIso_of_dimension _
    (L.reducedKernelIdentity_unipotent D m hm) t hd

/-- U0 supplies its finite dimension and affine-space
comparison. No numerical dimension, Jordan, model or splitting certificate. -/
theorem reducedKernelIdentity_exists_ownAffineSpaceIso :
    ∃ t : ℕ, topologicalKrullDim (L.reducedKernelIdentityObject D m hm).left =
      (t : WithBot ENat) ∧ Nonempty (L.reducedKernelIdentityObject D m hm ≅
        FiniteAffineSpaceCoordinates.coordinateAlgebra κ t) :=
  UnipotentAffineSpace.exists_nativeIso _ (L.reducedKernelIdentity_unipotent D m hm)

def reducedKernelIdentityOwnAffineDimension : ℕ :=
  (L.reducedKernelIdentity_exists_ownAffineSpaceIso D m hm).choose

theorem reducedKernelIdentity_ownAffineDimension_spec :
    topologicalKrullDim (L.reducedKernelIdentityObject D m hm).left =
      (L.reducedKernelIdentityOwnAffineDimension D m hm : WithBot ENat) :=
  (L.reducedKernelIdentity_exists_ownAffineSpaceIso D m hm).choose_spec.1

def reducedKernelIdentityOwnAffineSpaceIso :
    L.reducedKernelIdentityObject D m hm ≅ FiniteAffineSpaceCoordinates.coordinateAlgebra κ
      (L.reducedKernelIdentityOwnAffineDimension D m hm) :=
  Classical.choice ((L.reducedKernelIdentity_exists_ownAffineSpaceIso D m hm).choose_spec.2)

theorem reducedKernelIdentity_ownAffineSpaceIso_left_inverse :
    (L.reducedKernelIdentityOwnAffineSpaceIso D m hm).hom ≫
      (L.reducedKernelIdentityOwnAffineSpaceIso D m hm).inv = 𝟙 _ :=
  (L.reducedKernelIdentityOwnAffineSpaceIso D m hm).hom_inv_id

theorem reducedKernelIdentity_ownAffineSpaceIso_right_inverse :
    (L.reducedKernelIdentityOwnAffineSpaceIso D m hm).inv ≫
      (L.reducedKernelIdentityOwnAffineSpaceIso D m hm).hom = 𝟙 _ :=
  (L.reducedKernelIdentityOwnAffineSpaceIso D m hm).inv_hom_id

def reducedKernelIdentityOwnAffineSpaceBaseChangeIso
    {T : Scheme.{u}} (b : T ⟶ NaiveOrthogonal.Base (A := κ)) :
    (Over.pullback b).obj (L.reducedKernelIdentityObject D m hm) ≅
      (Over.pullback b).obj (FiniteAffineSpaceCoordinates.coordinateAlgebra κ
        (L.reducedKernelIdentityOwnAffineDimension D m hm)) :=
  (Over.pullback b).mapIso (L.reducedKernelIdentityOwnAffineSpaceIso D m hm)
end LocalDensityMass.BasedLattice
