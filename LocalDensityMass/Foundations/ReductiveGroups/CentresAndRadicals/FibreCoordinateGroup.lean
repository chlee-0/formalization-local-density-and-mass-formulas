import LocalDensityMass.Foundations.ReductiveGroups.CentresAndRadicals.ResidueGroupComultiplication
import LocalDensityMass.Foundations.FlatDescent.LeftTensorGroupPoints
import LocalDensityMass.Foundations.FlatDescent.AffineFieldFlatness
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.RightInvariantAffineGroupFactor
import LocalDensityMass.Foundations.AffineGeometry.Coordinates.AffineCoordinateIdentity

/-! # The pulled-back coordinate group is the base-changed group

For an affine group `affine S` over a field `k` and a field `K/k`, take the form used by
`ClassicalCriteria.ReductiveCentre.GeometricGroupLikeBasis`:
* the cartesian pullback `fiberObject S K = (Over.pullback (scalarBaseMap K)).obj (affine S)` with
 its pulled-back group `fiberGroup` (`Functor.grpObjObj`);
* its global ring `globalRing (fiberObject S K)` with `AffineFieldFlat.coordinateGroup`.

Results:
* `fibreCoordinateIso`, `fibreCoordinateIso_hom_isMonHom`: the global-coordinate iso followed by
 the tensor iso `LeftTensorGroup.iso` is an isomorphism of group objects onto
 `affine (K ⊗[k] S)` with `LeftTensorGroup.groupObject`;
* `fibreCoordinateAlgEquiv : K ⊗[k] S ≃ₐ[K] globalRing (fiberObject S K)` (its coordinates);
* `fibreCoordinateAlgEquiv_comultiplication`, `fibreCoordinateAlgEquiv_counit`: it intertwines
 the extracted comultiplications and counits;
* `fibreCoordinateAlgEquiv_comultiplication_baseChange`: the comultiplication on the coordinate ring of the pullback is the base change `baseChangeComul (comultiplication S)` transported along it.

For the centre, `S = AffineGroupCenter.Ring (globalRing G)`, whose group
`AffineGroupCenter.groupObject` is `AffineCenter.centerGroup G` by definition.
No reducedness, finite type or characteristic restriction is used.
-/

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped TensorProduct CategoryTheory.MonObj

namespace LocalDensityMass.Foundations.ReductiveGroups

universe u

noncomputable section

attribute [local instance] Over.cartesianMonoidalCategory

variable {k : Type u} [Field k] (S : Type u) [CommRing S] [Algebra k S]
  [GrpObj (LocalDensityMass.AffineEtaleReduction.affine (A := k) S)]
  (K : Type u) [Field K] [Algebra k K]

local instance fibreGroupCentre :
    GrpObj (LocalDensityMass.GroupFiberNeighborhood.fiberObject (A := k) S K) :=
  LocalDensityMass.GroupFiberNeighborhood.fiberGroup (A := k) S K

local instance fibreAffineCentre :
    IsAffine (LocalDensityMass.GroupFiberNeighborhood.fiberObject (A := k) S K).left := by
  letI : IsAffine (LocalDensityMass.AffineEtaleReduction.affine (A := k) S).left :=
    inferInstanceAs (IsAffine (Spec _))
  letI : IsAffineHom (LocalDensityMass.AffineEtaleReduction.affine (A := k) S).hom :=
    isAffineHom_of_isAffine _
  exact inferInstanceAs (IsAffine (pullback (LocalDensityMass.AffineEtaleReduction.affine (A := k) S).hom
    (LocalDensityMass.GroupFiberNeighborhood.scalarBaseMap (A := k) K)))

local instance fibreCoordinateGroupCentre :
    GrpObj (LocalDensityMass.AffineEtaleReduction.affine (A := K)
      (LocalDensityMass.NaiveOrthogonal.globalRing
        (LocalDensityMass.GroupFiberNeighborhood.fiberObject (A := k) S K))) :=
  LocalDensityMass.AffineFieldFlat.coordinateGroup _

local instance leftTensorGroupCentre :
    GrpObj (LocalDensityMass.AffineEtaleReduction.affine (A := K) (K ⊗[k] S)) :=
  LocalDensityMass.LeftTensorGroup.groupObject (k := k) S K

/-- The global-coordinate iso of the pulled-back group followed by the literal tensor iso. -/
noncomputable def fibreCoordinateIso :
    LocalDensityMass.AffineEtaleReduction.affine (A := K)
        (LocalDensityMass.NaiveOrthogonal.globalRing
          (LocalDensityMass.GroupFiberNeighborhood.fiberObject (A := k) S K)) ≅
      LocalDensityMass.AffineEtaleReduction.affine (A := K) (K ⊗[k] S) :=
  (LocalDensityMass.ComponentAffine.globalIso
      (LocalDensityMass.GroupFiberNeighborhood.fiberObject (A := k) S K)).symm ≪≫
    LocalDensityMass.LeftTensorGroup.iso (k := k) S K

/-- The iso is an isomorphism of group objects (both groups are transported from the pulled-back group). -/
theorem fibreCoordinateIso_hom_isMonHom : IsMonHom (fibreCoordinateIso (k := k) S K).hom := by
  let e := LocalDensityMass.ComponentAffine.globalIso
    (LocalDensityMass.GroupFiberNeighborhood.fiberObject (A := k) S K)
  letI : IsMonHom e.hom := CategoryTheory.isMonHom_ofIso e
  letI : IsMonHom e.inv := CategoryTheory.instIsMonHomInvOfHom e
  letI : IsMonHom (LocalDensityMass.LeftTensorGroup.iso (k := k) S K).hom :=
    CategoryTheory.isMonHom_ofIso _
  change IsMonHom (e.inv ≫ (LocalDensityMass.LeftTensorGroup.iso (k := k) S K).hom)
  exact CategoryTheory.instIsMonHomComp _ _

/-- The coordinate algebra isomorphism of `fibreCoordinateIso`. -/
noncomputable def fibreCoordinateAlgEquiv :
    K ⊗[k] S ≃ₐ[K] LocalDensityMass.NaiveOrthogonal.globalRing
      (LocalDensityMass.GroupFiberNeighborhood.fiberObject (A := k) S K) :=
  AlgEquiv.ofAlgHom
    (LocalDensityMass.AffineEtaleReduction.coordinates (K ⊗[k] S) (fibreCoordinateIso (k := k) S K).hom)
    (LocalDensityMass.AffineEtaleReduction.coordinates
      (LocalDensityMass.NaiveOrthogonal.globalRing
        (LocalDensityMass.GroupFiberNeighborhood.fiberObject (A := k) S K))
      (fibreCoordinateIso (k := k) S K).inv)
    (by
      rw [← LocalDensityMass.AffineEtaleReduction.coordinates_comp,
        LocalDensityMass.AffineEtaleReduction.affineMap_coordinates, Iso.hom_inv_id,
        LocalDensityMass.AffineGroupCoalgebra.coordinates_id])
    (by
      rw [← LocalDensityMass.AffineEtaleReduction.coordinates_comp,
        LocalDensityMass.AffineEtaleReduction.affineMap_coordinates, Iso.inv_hom_id,
        LocalDensityMass.AffineGroupCoalgebra.coordinates_id])

theorem affineMap_fibreCoordinateAlgEquiv :
    LocalDensityMass.AffineEtaleReduction.affineMap (fibreCoordinateAlgEquiv (k := k) S K).toAlgHom =
      (fibreCoordinateIso (k := k) S K).hom :=
  LocalDensityMass.AffineEtaleReduction.affineMap_coordinates _ _

theorem fibreCoordinateAlgEquiv_isMonHom :
    IsMonHom (LocalDensityMass.AffineEtaleReduction.affineMap (fibreCoordinateAlgEquiv (k := k) S K).toAlgHom) := by
  rw [affineMap_fibreCoordinateAlgEquiv]
  exact fibreCoordinateIso_hom_isMonHom (k := k) S K

/-- The pulled-back comultiplication on the global ring of the
pulled-back group corresponds to the comultiplication of the `LeftTensorGroup` group. -/
theorem fibreCoordinateAlgEquiv_comultiplication :
    (LocalDensityMass.AffineEtaleReduction.comultiplication (A := K)
        (LocalDensityMass.NaiveOrthogonal.globalRing
          (LocalDensityMass.GroupFiberNeighborhood.fiberObject (A := k) S K))).comp
        (fibreCoordinateAlgEquiv (k := k) S K).toAlgHom =
      (Algebra.TensorProduct.map (fibreCoordinateAlgEquiv (k := k) S K).toAlgHom
          (fibreCoordinateAlgEquiv (k := k) S K).toAlgHom).comp
        (LocalDensityMass.AffineEtaleReduction.comultiplication (A := K) (K ⊗[k] S)) := by
  haveI := fibreCoordinateAlgEquiv_isMonHom (k := k) S K
  exact LocalDensityMass.AffineGroupMorphismCoordinates.comultiplication
    (fibreCoordinateAlgEquiv (k := k) S K).toAlgHom

/-- The pulled-back counit corresponds to the counit of the `LeftTensorGroup`
group. -/
theorem fibreCoordinateAlgEquiv_counit :
    (LocalDensityMass.AffineEtaleReduction.counit (A := K)
        (LocalDensityMass.NaiveOrthogonal.globalRing
          (LocalDensityMass.GroupFiberNeighborhood.fiberObject (A := k) S K))).comp
        (fibreCoordinateAlgEquiv (k := k) S K).toAlgHom =
      LocalDensityMass.AffineEtaleReduction.counit (A := K) (K ⊗[k] S) := by
  haveI := fibreCoordinateAlgEquiv_isMonHom (k := k) S K
  exact LocalDensityMass.AffineGroupMorphismCoordinates.counit
    (fibreCoordinateAlgEquiv (k := k) S K).toAlgHom

/-- The pulled-back comultiplication is the base change of the comultiplication of `S`, transported along `fibreCoordinateAlgEquiv`. -/
theorem fibreCoordinateAlgEquiv_comultiplication_baseChange :
    (LocalDensityMass.AffineEtaleReduction.comultiplication (A := K)
        (LocalDensityMass.NaiveOrthogonal.globalRing
          (LocalDensityMass.GroupFiberNeighborhood.fiberObject (A := k) S K))).comp
        (fibreCoordinateAlgEquiv (k := k) S K).toAlgHom =
      (Algebra.TensorProduct.map (fibreCoordinateAlgEquiv (k := k) S K).toAlgHom
          (fibreCoordinateAlgEquiv (k := k) S K).toAlgHom).comp
        (baseChangeComul (LocalDensityMass.AffineEtaleReduction.comultiplication (A := k) S)) := by
  rw [fibreCoordinateAlgEquiv_comultiplication]
  have h := residueComultiplication_eq (k := k) S K
  exact congrArg (fun δ => (Algebra.TensorProduct.map (fibreCoordinateAlgEquiv (k := k) S K).toAlgHom
    (fibreCoordinateAlgEquiv (k := k) S K).toAlgHom).comp δ) h

end

end LocalDensityMass.Foundations.ReductiveGroups
