import LocalDensityMass.Foundations.ReductiveGroups.CentresAndRadicals.CriterionOfSelfCentralizing
import LocalDensityMass.Foundations.ReductiveGroups.CentresAndRadicals.ReductiveSmoothConnected

/-! # `Criterion` from TauCeti-level 17.61(a) and the geometric radical clause

* `HopfReductiveSelfCentralizing k` (a definition, not an axiom): for every finite-type
 commutative Hopf algebra `H` over `k` with TauCeti `reductiveCommHopfAlgProperty k H` and every
 algebraically closed `K/k`, every maximal torus of `H.baseChange K` is self-centralizing. This is
 the TauCeti-level conclusion of Milne 17.61(a); not proved here. Base change stays inside the
 statement.
* `SchemeGeometricRadicalClause k` (a definition): for every reductive group, the third
 TauCeti reductive conjunct of its Hopf algebra ; not proved here.
* `reductiveSelfCentralizing_of_hopf`: both premises give 's
 `ReductiveSelfCentralizing k` (reductivity comparison equivalence).
* `centreCriterion_of_hopfReductiveSelfCentralizing`: both premises give the `ClassicalCriteria.ReductiveCentre.Criterion k`.

The whole centre is kept. No reducedness or characteristic restriction is used.
-/

open CategoryTheory AlgebraicGeometry TauCeti
open scoped TensorProduct CategoryTheory.MonObj

namespace LocalDensityMass.Foundations.ReductiveGroups

universe u

noncomputable section

attribute [local instance] Over.cartesianMonoidalCategory

/-- The TauCeti-level conclusion of Milne 17.61(a): after any algebraically closed base change,
every maximal torus of a reductive group is self-centralizing. An explicit premise, not an
axiom. -/
def HopfReductiveSelfCentralizing (k : Type u) [Field k] : Prop :=
  ∀ H : FiniteTypeCommHopfAlgCat.{u, u} k, reductiveCommHopfAlgProperty k H →
    ∀ (K : Type u) [Field K] [Algebra k K] [IsAlgClosed K],
      MaximalTorusSelfCentralizing K (FiniteTypeCommHopfAlgCat.baseChange (K := K) H)

/-- The third TauCeti reductive conjunct for the Hopf algebra of every reductive
group, with the instances installed as in `ReductiveSelfCentralizing` . An
explicit premise, not an axiom. -/
def SchemeGeometricRadicalClause (k : Type u) [Field k] : Prop :=
  ∀ (G : Over (LocalDensityMass.NaiveOrthogonal.Base (A := k))) [GrpObj G],
    ∀ hG : LocalDensityMass.SchemeLinear.IsReductive G,
      letI : IsAffine G.left := hG.affine
      letI : LocallyOfFiniteType G.hom := hG.finite_type
      letI : Algebra.FiniteType k (LocalDensityMass.NaiveOrthogonal.globalRing G) :=
        LocalDensityMass.ComponentAffine.globalFiniteType G
      letI : GrpObj (LocalDensityMass.AffineEtaleReduction.affine (A := k)
          (LocalDensityMass.NaiveOrthogonal.globalRing G)) :=
        LocalDensityMass.AffineFieldFlat.coordinateGroup G
      GeometricRadicalClause k (nativeFT (k := k) (LocalDensityMass.NaiveOrthogonal.globalRing G))

/-- TauCeti-level 17.61(a) and the geometric radical clause give scheme-theoretic self-centralizing criterion's premise. -/
theorem reductiveSelfCentralizing_of_hopf {k : Type u} [Field k]
    (hH : HopfReductiveSelfCentralizing k) (hU : SchemeGeometricRadicalClause k) :
    ReductiveSelfCentralizing k := by
  intro G _ hG
  letI : IsAffine G.left := hG.affine
  letI : LocallyOfFiniteType G.hom := hG.finite_type
  letI : Algebra.FiniteType k (LocalDensityMass.NaiveOrthogonal.globalRing G) :=
    LocalDensityMass.ComponentAffine.globalFiniteType G
  letI : GrpObj (LocalDensityMass.AffineEtaleReduction.affine (A := k)
      (LocalDensityMass.NaiveOrthogonal.globalRing G)) :=
    LocalDensityMass.AffineFieldFlat.coordinateGroup G
  exact fun K _ _ _ =>
    hH _ ((nativeFT_reductive_iff_geometricRadicalClause G hG).2 (hU G hG)) K

/-- TauCeti-level 17.61(a) and the geometric radical clause give the `ClassicalCriteria.ReductiveCentre.Criterion k`. -/
theorem centreCriterion_of_hopfReductiveSelfCentralizing {k : Type u} [Field k]
    (hH : HopfReductiveSelfCentralizing k) (hU : SchemeGeometricRadicalClause k) :
    LocalDensityMass.ClassicalCriteria.ReductiveCentre.Criterion k :=
  centreCriterion_of_reductiveSelfCentralizing (reductiveSelfCentralizing_of_hopf hH hU)

end

end LocalDensityMass.Foundations.ReductiveGroups
