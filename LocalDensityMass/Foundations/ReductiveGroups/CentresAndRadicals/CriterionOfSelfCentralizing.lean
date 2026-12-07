import LocalDensityMass.Foundations.ReductiveGroups.CentresAndRadicals.CentreGeometricGroupLikeBasis
import LocalDensityMass.Foundations.FiniteGroups.AffineGlobalFiniteType

/-! # `Criterion` from the self-centralizing premise for reductive groups

* `ReductiveSelfCentralizing k` (a definition, not an axiom): for every affine group `G`
 over `k` with `SchemeLinear.IsReductive G` and every algebraically closed `K/k`, every maximal
 torus of the base change to `K` of the Hopf algebra of `G` is self-centralizing (the
 conclusion of Milne 17.61(a); not proved here). Finite type of the global ring comes from the
 existing `ComponentAffine.globalFiniteType` and `hG.affine`, `hG.finite_type`.
* `centreCriterion_of_reductiveSelfCentralizing`: this single explicit premise gives the `ClassicalCriteria.ReductiveCentre.Criterion k` (geometric basis theorem for each reductive `G`).

This does not prove `Criterion`: the premise remains open (reductivity to TauCeti
reductivity, base change, Milne 17.61(a)). The whole centre is kept. No reducedness or
characteristic restriction is used; nilpotents (e.g. `μ₂` in characteristic two) are kept.
-/

open CategoryTheory AlgebraicGeometry TauCeti
open scoped TensorProduct CategoryTheory.MonObj

namespace LocalDensityMass.Foundations.ReductiveGroups

universe u

noncomputable section

attribute [local instance] Over.cartesianMonoidalCategory

/-- The conclusion of Milne 17.61(a) for the base change to every algebraically closed `K/k` of
every reductive group over `k`, in scheme-theoretic form. -/
def ReductiveSelfCentralizing (k : Type u) [Field k] : Prop :=
  ∀ (G : Over (LocalDensityMass.NaiveOrthogonal.Base (A := k))) [GrpObj G],
    ∀ hG : LocalDensityMass.SchemeLinear.IsReductive G,
      letI : IsAffine G.left := hG.affine
      letI : LocallyOfFiniteType G.hom := hG.finite_type
      letI : Algebra.FiniteType k (LocalDensityMass.NaiveOrthogonal.globalRing G) :=
        LocalDensityMass.ComponentAffine.globalFiniteType G
      letI : GrpObj (LocalDensityMass.AffineEtaleReduction.affine (A := k)
          (LocalDensityMass.NaiveOrthogonal.globalRing G)) :=
        LocalDensityMass.AffineFieldFlat.coordinateGroup G
      ∀ (K : Type u) [Field K] [Algebra k K] [IsAlgClosed K],
        MaximalTorusSelfCentralizing K
          (FiniteTypeCommHopfAlgCat.baseChange (K := K)
            (nativeFT (k := k) (LocalDensityMass.NaiveOrthogonal.globalRing G)))

/-- The explicit self-centralizing premise for reductive groups gives the `ClassicalCriteria.ReductiveCentre.Criterion k`. -/
theorem centreCriterion_of_reductiveSelfCentralizing {k : Type u} [Field k]
    (h : ReductiveSelfCentralizing k) : LocalDensityMass.ClassicalCriteria.ReductiveCentre.Criterion k := by
  intro G _ hG
  letI : IsAffine G.left := hG.affine
  letI : LocallyOfFiniteType G.hom := hG.finite_type
  letI : Algebra.FiniteType k (LocalDensityMass.NaiveOrthogonal.globalRing G) :=
    LocalDensityMass.ComponentAffine.globalFiniteType G
  exact centre_geometricGroupLikeBasis G (fun K _ _ _ => h G hG K)

end

end LocalDensityMass.Foundations.ReductiveGroups
