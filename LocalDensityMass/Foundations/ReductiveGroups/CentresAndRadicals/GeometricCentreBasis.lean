import LocalDensityMass.Foundations.ReductiveGroups.CentresAndRadicals.SplitMaximalTorus
import LocalDensityMass.Foundations.ReductiveGroups.CentresAndRadicals.CentreCentralizer
import LocalDensityMass.Foundations.ReductiveGroups.CentresAndRadicals.CentreGroupLikeBasis
import TauCeti.Algebra.AlgebraicGroup.Center.BaseChange

/-! # A group-like basis of the base-changed whole centre

* `MaximalTorusSelfCentralizing K L`: for ONE finite-type commutative Hopf algebra `L` over `K`,
 every surjection `π : L → K[X]` whose kernel is a maximal torus `T` satisfies
 `ker π ≤ centralizerHopfIdeal π`, i.e. `C_L(T) ⊆ T` as whole closed subgroup schemes. This is
 the conclusion of Milne, *Algebraic Groups* (2022), Proposition 17.61(a), for reductive `L`.
 It is only a `Prop`; it is used as an explicit hypothesis and is not proved here.
* `groupLikeSetSpan_centerCoordinate_eq_top_of_selfCentralizing`: over an algebraically closed
 `K`, this hypothesis makes the group-like elements span the whole centre coordinate Hopf
 algebra of `L` (split maximal torus theorem gives a maximal torus with a split surjection, centre containment gives
 `Z ⊆ C(T)`, group-like basis theorem gives spanning from `Z ⊆ T`).
* `groupLikeSetSpan_baseChange_centerCoordinate_eq_top` and `baseChangeCentreGroupLikeBasis`:
 for `H` over any field `k` and an algebraically closed `K/k`, the hypothesis for the base
 change `H_K` gives a `K`-basis of group-like elements of `K ⊗[k] (H ⧸ Z(H))`, the base change of
 the whole centre (TauCeti `centerCoordinateBaseChangeIso`).

No reductivity, smoothness or reducedness is assumed beyond the explicit hypothesis; nilpotents
(e.g. `μ₂` in characteristic two) are kept. Matching with the coordinate ring of the
pulled-back centre is a separate step.
-/

open CategoryTheory TauCeti

namespace LocalDensityMass.Foundations.ReductiveGroups

universe u

/-- `C_L(T) ⊆ T` for every maximal torus `T` of `L`, as whole Hopf ideals: the conclusion of
Milne 17.61(a) for one group. An explicit hypothesis, not an axiom. -/
def MaximalTorusSelfCentralizing (K : Type u) [Field K] (L : FiniteTypeCommHopfAlgCat.{u, u} K) :
    Prop :=
  ∀ (X : Type u) [CommGroup X] (π : L →ₐc[K] MonoidAlgebra K X) (hπ : Function.Surjective π),
    HopfIdeal.IsMaximalTorus K L.obj (HopfIdeal.kerOfSurjective π hπ) →
      HopfIdeal.kerOfSurjective π hπ ≤ BialgHom.centralizerHopfIdeal π

/-- If every maximal torus of `L` is self-centralizing, the
group-like elements span the whole centre coordinate Hopf algebra of `L`. -/
theorem groupLikeSetSpan_centerCoordinate_eq_top_of_selfCentralizing
    (K : Type u) [Field K] [IsAlgClosed K] (L : FiniteTypeCommHopfAlgCat.{u, u} K)
    (hL : MaximalTorusSelfCentralizing K L) :
    Subcoalgebra.groupLikeSetSpan (R := K)
      (C := TauCeti.CommHopfAlgCat.centerCoordinateHopfAlgebra L.obj) Set.univ = ⊤ := by
  obtain ⟨J, X, _, π, hπ, hJ, hker⟩ := exists_isMaximalTorus_surjection L
  have hT : HopfIdeal.IsMaximalTorus K L.obj (HopfIdeal.kerOfSurjective π hπ) := by
    rw [hker]
    exact hJ
  have hZT : HopfIdeal.kerOfSurjective π hπ ≤
      TauCeti.CommHopfAlgCat.centerDefiningIdeal L.obj :=
    (hL X π hπ hT).trans (centralizerHopfIdeal_le_centerDefiningIdeal L.obj π)
  exact groupLikeSetSpan_centerCoordinate_eq_top L.obj π hπ hZT

/-- For `H` over `k` and an algebraically closed `K/k`,
self-centralizing maximal tori of `H_K` make the group-like elements span the base change
`K ⊗[k] (H ⧸ Z(H))` of the whole centre. -/
theorem groupLikeSetSpan_baseChange_centerCoordinate_eq_top
    {k : Type u} [Field k] (H : FiniteTypeCommHopfAlgCat.{u, u} k)
    (K : Type u) [Field K] [Algebra k K] [IsAlgClosed K]
    (hK : MaximalTorusSelfCentralizing K (FiniteTypeCommHopfAlgCat.baseChange (K := K) H)) :
    Subcoalgebra.groupLikeSetSpan (R := K)
      (C := TauCeti.CommHopfAlgCat.baseChange (K := K)
        (TauCeti.CommHopfAlgCat.centerCoordinateHopfAlgebra H.obj)) Set.univ = ⊤ := by
  have h := groupLikeSetSpan_centerCoordinate_eq_top_of_selfCentralizing K
    (FiniteTypeCommHopfAlgCat.baseChange (K := K) H) hK
  let e := TauCeti.CommHopfAlgCat.centerCoordinateBaseChangeIso (K := K) H.obj
  exact CoalgHom.groupLikeSetSpan_eq_top_of_surjective e.hom.hom.toCoalgHom
    (ConcreteCategory.bijective_of_isIso e.hom).surjective h

/-- The group-like elements of `K ⊗[k] (H ⧸ Z(H))` form a `K`-basis, indexed
by themselves. -/
noncomputable def baseChangeCentreGroupLikeBasis
    {k : Type u} [Field k] (H : FiniteTypeCommHopfAlgCat.{u, u} k)
    (K : Type u) [Field K] [Algebra k K] [IsAlgClosed K]
    (hK : MaximalTorusSelfCentralizing K (FiniteTypeCommHopfAlgCat.baseChange (K := K) H)) :
    Module.Basis
      (_root_.GroupLike K (TauCeti.CommHopfAlgCat.baseChange (K := K)
        (TauCeti.CommHopfAlgCat.centerCoordinateHopfAlgebra H.obj))) K
      (TauCeti.CommHopfAlgCat.baseChange (K := K)
        (TauCeti.CommHopfAlgCat.centerCoordinateHopfAlgebra H.obj)) :=
  Subcoalgebra.groupLikeBasis (groupLikeSetSpan_baseChange_centerCoordinate_eq_top H K hK)

@[simp] theorem baseChangeCentreGroupLikeBasis_apply
    {k : Type u} [Field k] (H : FiniteTypeCommHopfAlgCat.{u, u} k)
    (K : Type u) [Field K] [Algebra k K] [IsAlgClosed K]
    (hK : MaximalTorusSelfCentralizing K (FiniteTypeCommHopfAlgCat.baseChange (K := K) H))
    (g : _root_.GroupLike K (TauCeti.CommHopfAlgCat.baseChange (K := K)
      (TauCeti.CommHopfAlgCat.centerCoordinateHopfAlgebra H.obj))) :
    baseChangeCentreGroupLikeBasis H K hK g = g.val :=
  Subcoalgebra.groupLikeBasis_apply _ g

end LocalDensityMass.Foundations.ReductiveGroups
