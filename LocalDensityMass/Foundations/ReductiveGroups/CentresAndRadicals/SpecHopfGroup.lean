import LocalDensityMass.Geometry.Components.ComponentSchemes.ComponentAffineGroupMorphismBasic
import Mathlib.AlgebraicGeometry.Group.Affine

/-! # Mathlib's group on `Spec H` and the coordinate operations

For a field `K` and a commutative `K`-Hopf algebra `H`:
* `specGroup H`: Mathlib's group object `instGrpObjSpecAsOverSpec` on `Spec H` over `Spec K`,
 on the spelling `AffineEtaleReduction.affine (A := K) H` (no new group law);
* `specGroup_one_left`, `specGroup_tensor_mul`: its unit is `Spec` of the counit and its
 multiplication, after the `ComponentAffine.tensorComparison`, is `Spec` of the
 comultiplication;
* `comultiplication_specGroup`, `counit_specGroup`: the extracted comultiplication and
 counit of this group are exactly `Bialgebra.comulAlgHom K H` and `Bialgebra.counitAlgHom K H`;
* `isMonHom_affineMap_of_bialgHom`: an algebra map of Hopf algebras intertwining comultiplication
 and counit gives a group homomorphism of the Spec groups (existing
 `ComponentAffine.isMonHom_from_coordinates`).

No finiteness, reducedness or characteristic restriction is used.
-/

open CategoryTheory AlgebraicGeometry CategoryTheory.MonoidalCategory
open scoped TensorProduct CategoryTheory.MonObj

namespace LocalDensityMass.Foundations.ReductiveGroups

universe u

noncomputable section

attribute [local instance] Over.cartesianMonoidalCategory

variable {K : Type u} [Field K]

/-- Mathlib's group object on `Spec H` over `Spec K` for a commutative Hopf algebra `H`, on the
affine spelling. -/
def specGroup (H : Type u) [CommRing H] [HopfAlgebra K H] :
    GrpObj (LocalDensityMass.AffineEtaleReduction.affine (A := K) H) :=
  inferInstanceAs (GrpObj ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of K))))

attribute [local instance] specGroup

variable (H : Type u) [CommRing H] [HopfAlgebra K H]

/-- The unit of the Spec group is `Spec` of the counit. -/
theorem specGroup_one_left :
    (η[LocalDensityMass.AffineEtaleReduction.affine (A := K) H]).left =
      Spec.map (CommRingCat.ofHom (Bialgebra.counitAlgHom K H).toRingHom) := rfl

/-- After the tensor comparison, the multiplication of the Spec group is `Spec` of the
comultiplication. -/
theorem specGroup_tensor_mul :
    LocalDensityMass.ComponentAffine.tensorComparison H ≫
        μ[LocalDensityMass.AffineEtaleReduction.affine (A := K) H] =
      LocalDensityMass.AffineEtaleReduction.affineMap (Bialgebra.comulAlgHom K H) := by
  apply Over.OverMorphism.ext
  change (pullbackSpecIso K H H).inv ≫ (pullbackSpecIso K H H).hom ≫
    Spec.map (CommRingCat.ofHom (Bialgebra.comulAlgHom K H).toRingHom) = _
  rw [Iso.inv_hom_id_assoc]
  rfl

/-- The extracted comultiplication of the Spec group is the comultiplication
of `H`. -/
theorem comultiplication_specGroup :
    LocalDensityMass.AffineEtaleReduction.comultiplication (A := K) H =
      Bialgebra.comulAlgHom K H := by
  have h := (LocalDensityMass.ComponentAffine.extracted_comultiplication (k := K) (B := H)).symm.trans
    (specGroup_tensor_mul H)
  have h2 := congrArg (LocalDensityMass.AffineEtaleReduction.coordinates H) h
  rwa [LocalDensityMass.AffineEtaleReduction.coordinates_affineMap,
    LocalDensityMass.AffineEtaleReduction.coordinates_affineMap] at h2

/-- The extracted counit of the Spec group is the counit of `H`. -/
theorem counit_specGroup :
    LocalDensityMass.AffineEtaleReduction.counit (A := K) H = Bialgebra.counitAlgHom K H := by
  have h := (LocalDensityMass.ComponentAffine.extracted_counit (k := K) (B := H)).symm.trans
    (specGroup_one_left H)
  have h2 := congrArg (LocalDensityMass.AffineEtaleReduction.coordinates H)
    (show LocalDensityMass.AffineEtaleReduction.affineMap
        (LocalDensityMass.AffineEtaleReduction.counit (A := K) H) =
      LocalDensityMass.AffineEtaleReduction.affineMap (Bialgebra.counitAlgHom K H) from
      Over.OverMorphism.ext h)
  rwa [LocalDensityMass.AffineEtaleReduction.coordinates_affineMap,
    LocalDensityMass.AffineEtaleReduction.coordinates_affineMap] at h2

/-- An algebra map of Hopf algebras intertwining comultiplication and counit is a
group homomorphism of the Spec groups. -/
theorem isMonHom_affineMap_of_bialgHom (B : Type u) [CommRing B] [HopfAlgebra K B]
    (θ : B →ₐ[K] H)
    (hε : (Bialgebra.counitAlgHom K H).comp θ = Bialgebra.counitAlgHom K B)
    (hδ : (Bialgebra.comulAlgHom K H).comp θ =
      (Algebra.TensorProduct.map θ θ).comp (Bialgebra.comulAlgHom K B)) :
    IsMonHom (LocalDensityMass.AffineEtaleReduction.affineMap θ) :=
  LocalDensityMass.ComponentAffine.isMonHom_from_coordinates θ (Bialgebra.counitAlgHom K B)
    (Bialgebra.comulAlgHom K B) (specGroup_one_left B) (specGroup_tensor_mul B)
    (by rw [counit_specGroup]; exact hε) (by rw [comultiplication_specGroup]; exact hδ)

end

end LocalDensityMass.Foundations.ReductiveGroups
