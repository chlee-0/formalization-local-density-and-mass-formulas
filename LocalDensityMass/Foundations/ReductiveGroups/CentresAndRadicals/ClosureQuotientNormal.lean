import LocalDensityMass.Foundations.ReductiveGroups.CentresAndRadicals.ClosureQuotientPoints
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Normal.Basic

/-! # Range and normality of the quotient inclusion

Let `G` be an affine group of finite type over `k` with group structure `coordinateGroup G`.
For a field extension `K/k` and a Hopf ideal `I` of `H_K = nativeBaseChangeFT G K`, let `Q` be
the TauCeti quotient. Put `θ = nativeQuotientMap G K I` and
`ι = affineMap θ ≫ (closureFibreIso G K).hom : affine Q ⟶ G_K` (a group homomorphism).
For every `X : Over (Base K)` and `A = CommAlgCat.of K (globalRing X)`:
* `range_pointHom_closureQuotientInclusion`: the image of the `X`-points of `affine Q` in the
 `X`-points of the pulled-back group is EXACTLY the preimage, under the group
 isomorphism `closurePointsMulEquiv G K X`, of TauCeti's `quotientPointsSubgroup H_K.obj I A`;
* `normal_range_pointHom_closureQuotientInclusion`: for a normal Hopf ideal `I`, this image is a
 normal subgroup for every `X`.

The statements use whole ideals and hold without reducedness, flatness or characteristic restrictions.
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
  quotientSpecGroupCentre closureQuotientInclusionMonHomCentre

/-- For ANY Hopf ideal `I` and every `X`, the image of the quotient
inclusion on `X`-points is exactly the preimage of TauCeti's quotient point subgroup at
`A = CommAlgCat.of K (globalRing X)`. -/
theorem range_pointHom_closureQuotientInclusion
    (X : Over (LocalDensityMass.NaiveOrthogonal.Base (A := K))) :
    (LocalDensityMass.GroupSchemeKernel.pointHom
        (LocalDensityMass.AffineEtaleReduction.affineMap (nativeQuotientMap G K I) ≫
          (closureFibreIso G K).hom) X).range =
      (TauCeti.CommHopfAlgCat.quotientPointsSubgroup (nativeBaseChangeFT G K).obj I
        (CommAlgCat.of K (LocalDensityMass.NaiveOrthogonal.globalRing X))).comap
          (closurePointsMulEquiv G K X).toMonoidHom := by
  ext g
  rw [Subgroup.mem_comap, MonoidHom.mem_range,
    TauCeti.CommHopfAlgCat.quotientPointsSubgroup, MonoidHom.mem_range]
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨quotientPointsMulEquiv G K I X p, (closurePointsMulEquiv_pointHom G K I X p).symm⟩
  · rintro ⟨f, hf⟩
    refine ⟨(quotientPointsMulEquiv G K I X).symm f,
      (closurePointsMulEquiv G K X).injective ?_⟩
    exact (closurePointsMulEquiv_pointHom G K I X _).trans
      ((congrArg
        (fun y => TauCeti.CommHopfAlgCat.quotientPointsHom (nativeBaseChangeFT G K).obj I
          (CommAlgCat.of K (LocalDensityMass.NaiveOrthogonal.globalRing X)) y)
        ((quotientPointsMulEquiv G K I X).apply_symm_apply f)).trans hf)

/-- For a normal Hopf ideal `I`, the image of the quotient inclusion on
`X`-points is a normal subgroup, for every `X`. -/
theorem normal_range_pointHom_closureQuotientInclusion (hI : I.IsNormal) :
    ∀ X : Over (LocalDensityMass.NaiveOrthogonal.Base (A := K)),
      (LocalDensityMass.GroupSchemeKernel.pointHom
          (LocalDensityMass.AffineEtaleReduction.affineMap (nativeQuotientMap G K I) ≫
            (closureFibreIso G K).hom) X).range.Normal := by
  intro X
  rw [range_pointHom_closureQuotientInclusion G K I X]
  exact (TauCeti.CommHopfAlgCat.quotientPointsSubgroup_normal (nativeBaseChangeFT G K).obj I hI
    (CommAlgCat.of K (LocalDensityMass.NaiveOrthogonal.globalRing X))).comap _

end

end LocalDensityMass.Foundations.ReductiveGroups
