import LocalDensityMass.Foundations.ReductiveGroups.CentresAndRadicals.ClosureQuotientNormal
import LocalDensityMass.Foundations.ReductiveGroups.CentresAndRadicals.ClosureQuotientGeometry
import LocalDensityMass.Foundations.ReductiveGroups.CentresAndRadicals.ClosureQuotientUnipotent
import LocalDensityMass.Geometry.Residual.GeometricReductivity
import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Augmentation

/-! # The quotient subgroup and triviality ⇒ augmentation

Let `G` over `k` have finite-type global ring, and let
`K/k`, `H_K = nativeBaseChangeFT G K`, ANY whole Hopf ideal `I`, the same quotient
`Q = FiniteTypeCommHopfAlgCat.quotient H_K I`, `θ = nativeQuotientMap G K I` and the same inclusion
`ι = affineMap θ ≫ (closureFibreIso G K).hom`.
* `closureQuotientNormalUnipotentSubgroup` (`K` algebraically closed): with EXACTLY
 `I.IsNormal`, TauCeti geometric connectedness of `Q` and TauCeti smooth unipotence of `Q`, the
 `SchemeLinear.NormalUnipotentSubgroup` of the pulled-back group with object
 `affine Q`, group `specGroup Q` and inclusion `ι`. Its inclusion is given by
 `closureQuotientNormalUnipotentSubgroup_inclusion`.
* `eq_augmentation_of_closureQuotientInclusion_eq_one` (any field `K`, ANY whole `I`): if the
 inclusion is the unit morphism, then `I` is the whole augmentation ideal of `H_K`.

No reducedness, characteristic or caller certificate; nilpotents kept.
-/

open CategoryTheory AlgebraicGeometry TauCeti
open scoped TensorProduct CategoryTheory.MonObj

namespace LocalDensityMass.Foundations.ReductiveGroups

universe u

noncomputable section

attribute [local instance] Over.cartesianMonoidalCategory

variable {k : Type u} [Field k] (G : Over (LocalDensityMass.NaiveOrthogonal.Base (A := k)))
  [GrpObj G] [IsAffine G.left] [Algebra.FiniteType k (LocalDensityMass.NaiveOrthogonal.globalRing G)]
  (K : Type u) [Field K] [Algebra k K]
  (I : HopfIdeal K (nativeBaseChangeFT G K))

attribute [local instance] closureGroupCentre closureCoordinateGroupCentre leftTensorGroupCentre

/-- Over an algebraically closed field, a normal Hopf ideal whose quotient is
geometrically connected and smooth unipotent gives the normal unipotent subgroup of the
pulled-back group, with object `affine Q`, group `specGroup Q` and inclusion `ι`. -/
def closureQuotientNormalUnipotentSubgroup [IsAlgClosed K] (hI : I.IsNormal)
    (hc : geometricallyConnectedCommHopfAlgProperty K
      (FiniteTypeCommHopfAlgCat.quotient (nativeBaseChangeFT G K) I).obj)
    (hu : smoothUnipotentCommHopfAlgProperty K
      (FiniteTypeCommHopfAlgCat.quotient (nativeBaseChangeFT G K) I)) :
    LocalDensityMass.SchemeLinear.NormalUnipotentSubgroup
      ((Over.pullback (LocalDensityMass.GroupFiberNeighborhood.scalarBaseMap (A := k) K)).obj G) where
  object := LocalDensityMass.AffineEtaleReduction.affine (A := K)
    (FiniteTypeCommHopfAlgCat.quotient (nativeBaseChangeFT G K) I)
  group := specGroup (K := K) (FiniteTypeCommHopfAlgCat.quotient (nativeBaseChangeFT G K) I)
  inclusion := LocalDensityMass.AffineEtaleReduction.affineMap (nativeQuotientMap G K I) ≫
    (closureFibreIso G K).hom
  group_hom := isMonHom_closureQuotientInclusion G K I
  closed := isClosedImmersion_closureQuotientInclusion G K I
  affine := isAffine_closureQuotientObject G K I
  smooth := smooth_closureQuotientObject G K I ((smoothUnipotentCommHopfAlgProperty_iff K _).mp hu).1
  connected := connectedSpace_closureQuotientObject G K I hc
  unipotent := isUnipotent_closureQuotientObject G K I hu
  normal := normal_range_pointHom_closureQuotientInclusion G K I hI

/-- The inclusion of the assembled subgroup is exactly the quotient inclusion. -/
theorem closureQuotientNormalUnipotentSubgroup_inclusion [IsAlgClosed K] (hI : I.IsNormal)
    (hc : geometricallyConnectedCommHopfAlgProperty K
      (FiniteTypeCommHopfAlgCat.quotient (nativeBaseChangeFT G K) I).obj)
    (hu : smoothUnipotentCommHopfAlgProperty K
      (FiniteTypeCommHopfAlgCat.quotient (nativeBaseChangeFT G K) I)) :
    (closureQuotientNormalUnipotentSubgroup G K I hI hc hu).inclusion =
      LocalDensityMass.AffineEtaleReduction.affineMap (nativeQuotientMap G K I) ≫
        (closureFibreIso G K).hom :=
  rfl

/-- For ANY field `K/k` and ANY whole Hopf ideal `I`: if the quotient inclusion
is the unit morphism of the pulled-back group, then `I` is the whole augmentation ideal. -/
theorem eq_augmentation_of_closureQuotientInclusion_eq_one
    (h : LocalDensityMass.AffineEtaleReduction.affineMap (nativeQuotientMap G K I) ≫
      (closureFibreIso G K).hom = 1) :
    I = HopfIdeal.augmentation K (nativeBaseChangeFT G K) := by
  haveI := closureFibreIso_hom_isMonHom G K
  haveI : IsMonHom (closureFibreIso G K).inv := CategoryTheory.instIsMonHomInvOfHom _
  -- Cancel the fibre isomorphism: θ's affine map is the unit of the LeftTensor group
  have h1 : LocalDensityMass.AffineEtaleReduction.affineMap (nativeQuotientMap G K I) =
      (1 : LocalDensityMass.AffineEtaleReduction.affine (A := K)
          (FiniteTypeCommHopfAlgCat.quotient (nativeBaseChangeFT G K) I) ⟶
        LocalDensityMass.AffineEtaleReduction.affine (A := K)
          (K ⊗[k] LocalDensityMass.NaiveOrthogonal.globalRing G)) := by
    have h' := congrArg (· ≫ (closureFibreIso G K).inv) h
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, MonObj.one_comp] at h'
    exact h'
  -- the unit morphism out of `affine Q` is the affine map of `ofId ∘ counit`
  have h2 : (1 : LocalDensityMass.AffineEtaleReduction.affine (A := K)
          (FiniteTypeCommHopfAlgCat.quotient (nativeBaseChangeFT G K) I) ⟶
        LocalDensityMass.AffineEtaleReduction.affine (A := K)
          (K ⊗[k] LocalDensityMass.NaiveOrthogonal.globalRing G)) =
      LocalDensityMass.AffineEtaleReduction.affineMap
        ((Algebra.ofId K (FiniteTypeCommHopfAlgCat.quotient (nativeBaseChangeFT G K) I)).comp
          (LocalDensityMass.AffineEtaleReduction.counit (A := K)
            (K ⊗[k] LocalDensityMass.NaiveOrthogonal.globalRing G))) := by
    rw [LocalDensityMass.AffineEtaleReduction.affineMap_comp,
      LocalDensityMass.AffineEtaleReduction.counit,
      LocalDensityMass.AffineEtaleReduction.affineMap_coordinates, MonObj.comp_one]
  -- affine-coordinate faithfulness: θ factors through the counit
  have hθ : nativeQuotientMap G K I =
      (Algebra.ofId K (FiniteTypeCommHopfAlgCat.quotient (nativeBaseChangeFT G K) I)).comp
        (LocalDensityMass.AffineEtaleReduction.counit (A := K)
          (K ⊗[k] LocalDensityMass.NaiveOrthogonal.globalRing G)) :=
    (LocalDensityMass.AffineEtaleReduction.coordinates_affineMap
        (K ⊗[k] LocalDensityMass.NaiveOrthogonal.globalRing G) (nativeQuotientMap G K I)).symm.trans
      ((congrArg (LocalDensityMass.AffineEtaleReduction.coordinates
          (K ⊗[k] LocalDensityMass.NaiveOrthogonal.globalRing G)) (h1.trans h2)).trans
        (LocalDensityMass.AffineEtaleReduction.coordinates_affineMap
          (K ⊗[k] LocalDensityMass.NaiveOrthogonal.globalRing G) _))
  apply HopfIdeal.ext
  intro x
  constructor
  · intro hx
    exact HopfIdeal.le_augmentation K (nativeBaseChangeFT G K) I hx
  · intro hx
    have hε := (HopfIdeal.mem_augmentation K (nativeBaseChangeFT G K)).mp hx
    -- The LeftTensor counit is the counit of `H_K`
    have e1 := congrArg
      (fun f : K ⊗[k] LocalDensityMass.NaiveOrthogonal.globalRing G →ₐ[K] K => f x)
      (leftTensor_counit (k := k) (LocalDensityMass.NaiveOrthogonal.globalRing G) K)
    have e2 := congrArg (fun f : nativeBaseChangeFT G K →ₐ[K] K => f x)
      (counitAlgHom_baseChange (k := k) (K := K)
        (Q := nativeHopfAlgCat (k := k) (LocalDensityMass.NaiveOrthogonal.globalRing G)))
    have hc : LocalDensityMass.AffineEtaleReduction.counit (A := K)
        (K ⊗[k] LocalDensityMass.NaiveOrthogonal.globalRing G) x = 0 :=
      e1.trans (e2.symm.trans hε)
    have h3 : nativeQuotientMap G K I x = 0 := by
      rw [hθ]
      exact (congrArg (Algebra.ofId K _) hc).trans (map_zero _)
    have hq : (_root_.CommHopfAlgCat.mkQuotient (nativeBaseChangeFT G K).obj I).hom x = 0 := h3
    exact (_root_.CommHopfAlgCat.mkQuotient_eq_zero_iff (nativeBaseChangeFT G K).obj I x).mp hq

end

end LocalDensityMass.Foundations.ReductiveGroups
