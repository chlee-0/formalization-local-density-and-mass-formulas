import LocalDensityMass.Foundations.FlatDescent.RationalPointScalarDimension
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.GenericDimension

/-! Dimension at the rational identity of the whole finite-type group.
Scalar extension, the group translations and maximal-ideal residue fields
are retained. No reducedness, smoothness, perfection or purity premise is used. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj
namespace LocalDensityMass.AffineEtaleReduction
attribute [local instance] Over.cartesianMonoidalCategory
universe u
variable {k : Type u} [Field k]
variable (R : Type u) [CommRing R] [Algebra k R]
variable [GrpObj (affine (A := k) R)]
variable {E : Type u} [Field E] [Algebra k E]

/-- Translations and their inverse point preserve point-local dimension. -/
theorem point_localKrullDim_eq_unit [Algebra.FiniteType k R]
    (x : affine (A := k) E ⟶ affine (A := k) R) :
    ringKrullDim (RationalIdentity.PointRing (pointEvaluation R x)) =
      ringKrullDim (RationalIdentity.PointRing (counit (A := k) R)) := by
  let e := translationEquiv R x
  let ε := IdentityDifferential.tensorCounit R (counit (A := k) R) E
  let pointCounit := pointEvaluation R x
  have he : ε.comp e.toAlgHom = pointCounit := pointEvaluation_translation R x
  have hi : pointCounit.comp e.symm.toAlgHom = ε := by
    apply AlgHom.ext
    intro z
    have h := DFunLike.congr_fun he (e.symm z)
    change ε (e (e.symm z)) = pointCounit (e.symm z) at h
    exact (congrArg ε (e.apply_symm_apply z)).symm.trans h |>.symm
  have h₁ := RationalIdentity.comparison_krullDim_le pointCounit ε e.toAlgHom he
    (RingHom.Flat.of_bijective e.bijective)
  have h₂ := RationalIdentity.comparison_krullDim_le ε pointCounit e.symm.toAlgHom hi
    (RingHom.Flat.of_bijective e.symm.bijective)
  exact (le_antisymm h₁ h₂).trans
    (RationalPointScalarDimension.localKrullDim (E := E) (counit (A := k) R))

omit [GrpObj (affine (A := k) R)] in
/-- A maximal residue point is built from its quotient map; its kernel
height is bounded by the same scalar-extended point-local dimension. -/
theorem residue_kernel_height_le (Q : R →ₐ[k] E) :
    ((RingHom.ker Q.toRingHom).height : WithBot ENat) ≤
      ringKrullDim (RationalIdentity.PointRing (pointEvaluation R (affineMap Q))) := by
  let ε := pointEvaluation R (affineMap Q)
  let i : R →ₐ[k] E ⊗[k] R := Algebra.TensorProduct.includeRight
  have hi : i.toRingHom.Flat :=
    RationalPointScalarDimension.includeRight_flat (k := k) (R := R) (E := E)
  have hk : (RationalIdentity.pointIdeal ε).comap i.toRingHom = RingHom.ker Q.toRingHom := by
    ext r
    change pointEvaluation R (affineMap Q) (1 ⊗ₜ[k] r) = 0 ↔ Q r = 0
    rw [pointEvaluation_tmul, coordinates_affineMap, one_mul]
  have h := FlatPointDimension.local_comap_krullDim_le ε i.toRingHom hi
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height
    ((RationalIdentity.pointIdeal ε).comap i.toRingHom)
    (Localization.AtPrime ((RationalIdentity.pointIdeal ε).comap i.toRingHom)), hk] at h
  exact h

/-- Global Krull dimension equals rational-unit local dimension for the whole
finite-type group, including nonreduced groups over arbitrary fields. -/
theorem krullDim_eq_unit [Algebra.FiniteType k R] :
    ringKrullDim R = ringKrullDim (RationalIdentity.PointRing (counit (A := k) R)) := by
  apply le_antisymm
  · apply (ringKrullDim_le_iff_isMaximal_height_le _).mpr
    intro M hM
    letI : M.IsMaximal := hM
    let T := R ⧸ M
    letI : Field T := Ideal.Quotient.field M
    let Q : R →ₐ[k] T := IsScalarTower.toAlgHom k R T
    have h := residue_kernel_height_le R Q
    have hk : RingHom.ker Q.toRingHom = M := Ideal.mk_ker
    rw [hk, point_localKrullDim_eq_unit R (affineMap Q)] at h
    exact h
  · have h := Ideal.height_le_ringKrullDim_of_isPrime
      (I := RationalIdentity.pointIdeal (counit (A := k) R))
    rw [← IsLocalization.AtPrime.ringKrullDim_eq_height
      (RationalIdentity.pointIdeal (counit (A := k) R))
      (RationalIdentity.PointRing (counit (A := k) R))] at h
    exact h

/-- Every rational counit has the global group dimension. The point
need not be chosen as the extracted coordinate unit. -/
theorem krullDim_eq_rationalPoint [Algebra.FiniteType k R] (Q : R →ₐ[k] k) :
    ringKrullDim R = ringKrullDim (RationalIdentity.PointRing Q) := by
  have hp : pointEvaluation R (affineMap Q) = IdentityDifferential.tensorCounit R Q k := by
    apply AlgHom.ext
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul a r =>
      rw [pointEvaluation_tmul, coordinates_affineMap, IdentityDifferential.tensorCounit_tmul]
      rfl
  have h := point_localKrullDim_eq_unit R (affineMap Q)
  rw [hp, RationalPointScalarDimension.localKrullDim Q] at h
  exact (krullDim_eq_unit R).trans h.symm
end LocalDensityMass.AffineEtaleReduction

namespace LocalDensityMass.GroupGammaUnitFibre
universe u
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type u} [Field k]
variable (G : Over (NaiveOrthogonal.Base (A := k))) [GrpObj G] [IsAffine G.left]
  [LocallyOfFiniteType G.hom]

/-- Γ global dimension equals its unit-local dimension.
The coordinate group is only the canonical transport along the affine iso;
no group or unit is supplied to the receiving theorem. -/
theorem global_krullDim_eq_unit :
    ringKrullDim (NaiveOrthogonal.globalRing G) =
      ringKrullDim (RationalIdentity.PointRing (counit G)) := by
  letI := ComponentAffine.globalFiniteType G
  letI : GrpObj (AffineEtaleReduction.affine (A := k) (NaiveOrthogonal.globalRing G)) :=
    GrpObj.ofIso (ComponentAffine.globalIso G)
  exact AffineEtaleReduction.krullDim_eq_rationalPoint _ (counit G)

/-- The whole finite-type group scheme has its rational-unit stalk
 dimension. Nonreduced groups and arbitrary fields are retained. -/
theorem scheme_dimension_eq_unit :
    topologicalKrullDim G.left = ringKrullDim (G.left.presheaf.stalk
      ((unitPoint G).left (UnitFibreScheme.fieldPoint (k := k)))) := by
  exact (G.left.isoSpec.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq
    G.left.isoSpec.hom).trans
    ((PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _).trans
      ((global_krullDim_eq_unit G).trans
        (ringKrullDim_eq_of_ringEquiv (unitStalkEquiv G))))
end LocalDensityMass.GroupGammaUnitFibre
