import LocalDensityMass.Foundations.ReductiveGroups.CentresAndRadicals.SpecHopfGroup
import LocalDensityMass.Foundations.ReductiveGroups.CentresAndRadicals.ResidueGroupCounit

/-! # The closure fibre against Spec groups of Hopf quotients

For an affine group on `affine S` over a field `k` and a field `K/k`, stated with the
base-changed maps `baseChangeComul (comultiplication S)` and `baseChangeCounit (counit S)`
(no Hopf instance on `S` or `K ⊗[k] S` is used here; base change comparison for bialgebra maps relates these maps to a tensor
bialgebra where one is fixed):
* `leftTensor_comultiplication`, `leftTensor_counit`: the existing LeftTensor group on
 `affine (K ⊗[k] S)` has these base-changed maps;
* `leftTensor_one_left`, `leftTensor_tensor_mul`: its unit and (after `tensorComparison`)
 multiplication are `Spec` of these maps;
* `isMonHom_affineMap_leftTensor`: an algebra map `θ : K ⊗[k] S →ₐ[K] Q` to a `K`-Hopf algebra
 intertwining these maps with the counit and comultiplication of `Q` is a group homomorphism from
 `specGroup Q` to the LeftTensor group;
* `closureFibreIso G K : affine (K ⊗[k] Γ(G)) ≅ (Over.pullback (scalarBaseMap K)).obj G` and
 `closureFibreIso_hom_isMonHom`: a group isomorphism onto the pulled-back group;
* `isMonHom_closureInclusion`: the composite `affine Q → G_K` is a group homomorphism.

Whole Hopf algebras. No finiteness, reducedness or characteristic restriction is used.
-/

open CategoryTheory AlgebraicGeometry CategoryTheory.MonoidalCategory
open scoped TensorProduct CategoryTheory.MonObj

namespace LocalDensityMass.Foundations.ReductiveGroups

universe u

noncomputable section

attribute [local instance] Over.cartesianMonoidalCategory

section LeftTensor

variable {k : Type u} [Field k] (S : Type u) [CommRing S] [Algebra k S]
  [GrpObj (LocalDensityMass.AffineEtaleReduction.affine (A := k) S)]
  (K : Type u) [Field K] [Algebra k K]

attribute [local instance] leftTensorGroupCentre

/-- The LeftTensor group has the base change of the comultiplication. -/
theorem leftTensor_comultiplication :
    LocalDensityMass.AffineEtaleReduction.comultiplication (A := K) (K ⊗[k] S) =
      baseChangeComul (LocalDensityMass.AffineEtaleReduction.comultiplication (A := k) S) := by
  exact residueComultiplication_eq (k := k) S K

/-- The LeftTensor group has the base change of the counit. -/
theorem leftTensor_counit :
    LocalDensityMass.AffineEtaleReduction.counit (A := K) (K ⊗[k] S) =
      baseChangeCounit (LocalDensityMass.AffineEtaleReduction.counit (A := k) S) := by
  exact residueCounit_eq (k := k) S K

theorem leftTensor_one_left :
    (η[LocalDensityMass.AffineEtaleReduction.affine (A := K) (K ⊗[k] S)]).left =
      Spec.map (CommRingCat.ofHom
        (baseChangeCounit (K := K) (LocalDensityMass.AffineEtaleReduction.counit (A := k) S)).toRingHom) := by
  rw [LocalDensityMass.ComponentAffine.extracted_counit, leftTensor_counit]

theorem leftTensor_tensor_mul :
    LocalDensityMass.ComponentAffine.tensorComparison (K ⊗[k] S) ≫
        μ[LocalDensityMass.AffineEtaleReduction.affine (A := K) (K ⊗[k] S)] =
      LocalDensityMass.AffineEtaleReduction.affineMap
        (baseChangeComul (K := K) (LocalDensityMass.AffineEtaleReduction.comultiplication (A := k) S)) := by
  rw [LocalDensityMass.ComponentAffine.extracted_comultiplication, leftTensor_comultiplication]

/-- An algebra map out of `K ⊗[k] S` intertwining the base-changed maps with
the Hopf maps of `Q` is a group homomorphism from the Spec group of `Q` to the LeftTensor group. -/
theorem isMonHom_affineMap_leftTensor (Q : Type u) [CommRing Q] [HopfAlgebra K Q]
    (θ : K ⊗[k] S →ₐ[K] Q)
    (hε : (Bialgebra.counitAlgHom K Q).comp θ =
      baseChangeCounit (K := K) (LocalDensityMass.AffineEtaleReduction.counit (A := k) S))
    (hδ : (Bialgebra.comulAlgHom K Q).comp θ = (Algebra.TensorProduct.map θ θ).comp
      (baseChangeComul (K := K) (LocalDensityMass.AffineEtaleReduction.comultiplication (A := k) S))) :
    letI := specGroup (K := K) Q
    IsMonHom (LocalDensityMass.AffineEtaleReduction.affineMap θ) := by
  letI := specGroup (K := K) Q
  exact LocalDensityMass.ComponentAffine.isMonHom_from_coordinates θ
    (baseChangeCounit (K := K) (LocalDensityMass.AffineEtaleReduction.counit (A := k) S))
    (baseChangeComul (K := K) (LocalDensityMass.AffineEtaleReduction.comultiplication (A := k) S))
    (leftTensor_one_left S K) (leftTensor_tensor_mul S K)
    (by rw [counit_specGroup]; exact hε) (by rw [comultiplication_specGroup]; exact hδ)

end LeftTensor

section Closure

variable {k : Type u} [Field k] (G : Over (LocalDensityMass.NaiveOrthogonal.Base (A := k)))
  [GrpObj G] [IsAffine G.left] (K : Type u) [Field K] [Algebra k K]

/-- The pulled-back group on the fibre of `G` over `K`. -/
local instance closureGroupCentre :
    GrpObj ((Over.pullback
      (LocalDensityMass.GroupFiberNeighborhood.scalarBaseMap (A := k) K)).obj G) :=
  Functor.grpObjObj

local instance closureCoordinateGroupCentre :
    GrpObj (LocalDensityMass.AffineEtaleReduction.affine (A := k)
      (LocalDensityMass.NaiveOrthogonal.globalRing G)) :=
  LocalDensityMass.AffineFieldFlat.coordinateGroup G

attribute [local instance] fibreGroupCentre leftTensorGroupCentre

/-- The closure fibre of `G` over `K` is `Spec (K ⊗[k] Γ(G))`. -/
def closureFibreIso :
    LocalDensityMass.AffineEtaleReduction.affine (A := K)
        (K ⊗[k] LocalDensityMass.NaiveOrthogonal.globalRing G) ≅
      (Over.pullback (LocalDensityMass.GroupFiberNeighborhood.scalarBaseMap (A := k) K)).obj G :=
  (LocalDensityMass.LeftTensorGroup.iso (k := k)
      (LocalDensityMass.NaiveOrthogonal.globalRing G) K).symm ≪≫
    ((Over.pullback (LocalDensityMass.GroupFiberNeighborhood.scalarBaseMap (A := k) K)).mapIso
      (LocalDensityMass.ComponentAffine.globalIso G)).symm

/-- The closure-fibre isomorphism is a group isomorphism from the LeftTensor group to
the pulled-back group. -/
theorem closureFibreIso_hom_isMonHom : IsMonHom (closureFibreIso G K).hom := by
  let e1 := LocalDensityMass.LeftTensorGroup.iso (k := k)
    (LocalDensityMass.NaiveOrthogonal.globalRing G) K
  let e2 := LocalDensityMass.ComponentAffine.globalIso G
  letI : IsMonHom e1.hom := CategoryTheory.isMonHom_ofIso e1
  letI : IsMonHom e1.inv := CategoryTheory.instIsMonHomInvOfHom e1
  letI : IsMonHom e2.hom := CategoryTheory.isMonHom_ofIso e2
  letI : IsMonHom e2.inv := CategoryTheory.instIsMonHomInvOfHom e2
  letI : IsMonHom
      ((Over.pullback
        (LocalDensityMass.GroupFiberNeighborhood.scalarBaseMap (A := k) K)).map e2.inv) :=
    Functor.map.instIsMonHom _ _ _
  change IsMonHom (e1.inv ≫
    (Over.pullback (LocalDensityMass.GroupFiberNeighborhood.scalarBaseMap (A := k) K)).map e2.inv)
  exact CategoryTheory.instIsMonHomComp _ _

/-- For an algebra map `θ : K ⊗[k] Γ(G) →ₐ[K] Q` intertwining the base-changed
maps with the Hopf maps of `Q`, the composite `affine Q → affine (K ⊗[k] Γ(G)) ≅ G_K` is a group
homomorphism from `specGroup Q` to the pulled-back group. -/
theorem isMonHom_closureInclusion (Q : Type u) [CommRing Q] [HopfAlgebra K Q]
    (θ : K ⊗[k] LocalDensityMass.NaiveOrthogonal.globalRing G →ₐ[K] Q)
    (hε : (Bialgebra.counitAlgHom K Q).comp θ = baseChangeCounit (K := K)
      (LocalDensityMass.AffineEtaleReduction.counit (A := k) (LocalDensityMass.NaiveOrthogonal.globalRing G)))
    (hδ : (Bialgebra.comulAlgHom K Q).comp θ = (Algebra.TensorProduct.map θ θ).comp
      (baseChangeComul (K := K) (LocalDensityMass.AffineEtaleReduction.comultiplication (A := k)
        (LocalDensityMass.NaiveOrthogonal.globalRing G)))) :
    letI := specGroup (K := K) Q
    IsMonHom (LocalDensityMass.AffineEtaleReduction.affineMap θ ≫ (closureFibreIso G K).hom) := by
  letI := specGroup (K := K) Q
  haveI := isMonHom_affineMap_leftTensor (k := k) (LocalDensityMass.NaiveOrthogonal.globalRing G) K
    Q θ hε hδ
  haveI := closureFibreIso_hom_isMonHom G K
  exact CategoryTheory.instIsMonHomComp _ _

end Closure

end

end LocalDensityMass.Foundations.ReductiveGroups
