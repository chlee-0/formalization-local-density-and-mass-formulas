import LocalDensityMass.Foundations.ReductiveGroups.CentresAndRadicals.ClosureQuotientRadical
import LocalDensityMass.Foundations.ReductiveGroups.CentresAndRadicals.HopfReductiveSelfCentralizing

/-! # The geometric radical clause

* `nativeGeometricRadicalClause`: for every field `k`, `SchemeGeometricRadicalClause k`
 holds. For a natively reductive `G` and any normal Hopf ideal `I` of the base change of
 its Hopf algebra to `AlgebraicClosure k` with geometrically connected, smooth unipotent
 quotient, the same subgroup `closureQuotientNormalUnipotentSubgroup` is fed to the
 `IsReductive.geometric_unit_radical`; its factorization triangle through the unit and
 terminality give `inclusion = 1`, and `eq_augmentation_of_closureQuotientInclusion_eq_one`
 gives `I = augmentation` (whole ideals).
* `centreCriterion_of_hopfReductiveSelfCentralizing_alone`: the `ClassicalCriteria.ReductiveCentre.Criterion k` from `HopfReductiveSelfCentralizing k` alone.

The group on the closure fibre is the `SchemeLinear.closureGroup` (used by
`IsReductive`). This is definitionally the same group as `closureGroupCentre`.
-/

open CategoryTheory AlgebraicGeometry TauCeti CategoryTheory.MonoidalCategory
open scoped TensorProduct CategoryTheory.MonObj

namespace LocalDensityMass.Foundations.ReductiveGroups

universe u

noncomputable section

attribute [local instance] Over.cartesianMonoidalCategory

-- The closure-fibre group used by `SchemeLinear.IsReductive`.
attribute [local instance] LocalDensityMass.SchemeLinear.closureGroup

/-- The geometric radical clause holds for every field `k`. -/
theorem nativeGeometricRadicalClause (k : Type u) [Field k] : SchemeGeometricRadicalClause k := by
  intro G _ hG
  haveI : IsAffine G.left := hG.affine
  haveI : LocallyOfFiniteType G.hom := hG.finite_type
  haveI : Algebra.FiniteType k (LocalDensityMass.NaiveOrthogonal.globalRing G) :=
    LocalDensityMass.ComponentAffine.globalFiniteType G
  intro I hI hc hu
  -- every map into the terminal object, followed by the unit, is the unit morphism
  have hη : ∀ p : (closureQuotientNormalUnipotentSubgroup G (AlgebraicClosure k) I hI hc hu).object ⟶
      𝟙_ (Over (LocalDensityMass.NaiveOrthogonal.Base (A := AlgebraicClosure k))),
      p ≫ η[(Over.pullback (LocalDensityMass.GroupFiberNeighborhood.scalarBaseMap (A := k)
        (AlgebraicClosure k))).obj G] = 1 := by
    intro p
    rw [Subsingleton.elim p 1, MonObj.one_comp]
  -- The unipotent-radical property at the same assembled subgroup
  obtain ⟨f, ⟨_, hf⟩, -⟩ := hG.geometric_unit_radical
    (closureQuotientNormalUnipotentSubgroup G (AlgebraicClosure k) I hI hc hu)
  refine eq_augmentation_of_closureQuotientInclusion_eq_one G (AlgebraicClosure k) I ?_
  exact (closureQuotientNormalUnipotentSubgroup_inclusion G (AlgebraicClosure k) I hI hc hu).symm.trans
    (hf.symm.trans (hη f))

/-- The criterion from `HopfReductiveSelfCentralizing k` alone. -/
theorem centreCriterion_of_hopfReductiveSelfCentralizing_alone {k : Type u} [Field k]
    (hH : HopfReductiveSelfCentralizing k) : LocalDensityMass.ClassicalCriteria.ReductiveCentre.Criterion k :=
  centreCriterion_of_hopfReductiveSelfCentralizing hH (nativeGeometricRadicalClause k)

end

end LocalDensityMass.Foundations.ReductiveGroups
