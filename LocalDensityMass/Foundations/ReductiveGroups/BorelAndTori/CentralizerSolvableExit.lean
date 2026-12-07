import LocalDensityMass.Foundations.ReductiveGroups.BorelAndTori.BorelPointsNilpotent
import LocalDensityMass.Foundations.ReductiveGroups.BorelAndTori.TorusCentralizerBorel
import LocalDensityMass.Foundations.ReductiveGroups.BorelAndTori.NilpotentBorelInduction
import LocalDensityMass.Foundations.ReductiveGroups.BorelAndTori.CentralizerTorusConnected
import LocalDensityMass.Foundations.ReductiveGroups.BorelAndTori.CentralizerBorelCharTwo

/-! # Solvability of a torus centralizer from a Borel subgroup with nilpotent points (background for Milne 17.61(a))

Notation:
`C = FiniteTypeCommHopfAlgCat.quotient L (BialgHom.centralizerHopfIdeal π)`, the whole centralizer quotient.

* `kPoints_isNilpotent_of_iso` (field only): nilpotence of `K`-points transports along an isomorphism of
 commutative Hopf algebras.
* `quotient_kPoints_isNilpotent` (characteristic two): Borel point nilpotence, in the `kPoints` form.
* `exists_nilpotent_borel` (characteristic two): `C` has a Borel `BC` whose `K`-points are nilpotent
 ( `exists_borel`, `comap_borel` and its quotient isomorphism `L ⧸ J ≅ C ⧸ BC`). These are
 literally the `B`, `hB`, `hnil` inputs of dimension induction at `G := C`.
* `hS_of_centralStep` (characteristic two), CONDITIONAL on `hstep`: geometric solvability of `C` by
 dimension induction, using smoothness and connectedness of the centralizer.
* `centralizer_le_of_isBorel_of_centralStep` (characteristic two), CONDITIONAL on `hstep`: centralizer containment in characteristic two with
 `hS := hS_of_centralStep`.

`hstep` (the Milne 17.28 central step) is an explicit premise and is not proved here. Characteristic two
for the last four declarations. -/

noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti
open scoped CategoryTheory.MonObj
open LocalDensityMass.AffineEtaleReduction

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.CentralizerSolvableExit

open NilpotentBorelInduction

universe u

attribute [local instance] Over.cartesianMonoidalCategory
attribute [local instance] LocalDensityMass.Foundations.ReductiveGroups.specGroup

/-- **Nilpotent `K`-points transport along an isomorphism** of commutative Hopf algebras. -/
theorem kPoints_isNilpotent_of_iso {K : Type u} [Field K] {A B : _root_.CommHopfAlgCat.{u} K}
    (e : A ≅ B) (h : Group.IsNilpotent (kPoints A)) : Group.IsNilpotent (kPoints B) := by
  have hs : Function.Surjective
      ((_root_.CommHopfAlgCat.Hom.mapPointsFunctor e.inv).app (CommAlgCat.of K K)) := by
    intro g
    refine ⟨(_root_.CommHopfAlgCat.Hom.mapPointsFunctor e.hom).app (CommAlgCat.of K K) g, ?_⟩
    have h1 := (_root_.CommHopfAlgCat.Hom.mapPointsFunctor_comp_app_apply e.inv e.hom
      (CommAlgCat.of K K) g).symm
    rw [e.inv_hom_id, _root_.CommHopfAlgCat.Hom.mapPointsFunctor_id] at h1
    exact h1
  let _ : Group.IsNilpotent (kPoints A) := h
  exact Group.nilpotent_of_surjective (G := kPoints A) (G' := kPoints B)
    (f := ((_root_.CommHopfAlgCat.Hom.mapPointsFunctor e.inv).app (CommAlgCat.of K K)).hom) hs

variable {K : Type u} [Field K] [IsAlgClosed K] (L : FiniteTypeCommHopfAlgCat.{u, u} K)
  {X : Type u} [CommGroup X] (π : L →ₐc[K] MonoidAlgebra K X) (hπ : Function.Surjective π)

/-- **Nilpotent `K`-points of the Borel candidate quotient**, in the `kPoints` form (characteristic
two; Borel point nilpotence through the Spec-points equivalence of Borel torus comparison). -/
theorem quotient_kPoints_isNilpotent [CharP K 2]
    (hT : HopfIdeal.IsMaximalTorus K L.obj (HopfIdeal.kerOfSurjective π hπ)) {J : HopfIdeal K L}
    (hIJ : BialgHom.centralizerHopfIdeal π ≤ J) (hJT : J ≤ HopfIdeal.kerOfSurjective π hπ)
    (hJ : HopfIdeal.IsBorelCandidate K L J) :
    Group.IsNilpotent (kPoints (_root_.CommHopfAlgCat.quotient L.obj J)) := by
  have h : Group.IsNilpotent
      (affine (A := K) K ⟶ affine (A := K) (FiniteTypeCommHopfAlgCat.quotient L J)) :=
    BorelPointsNilpotent.borel_points_isNilpotent L π hπ hT hIJ hJT hJ
  exact Group.nilpotent_of_mulEquiv
    (G := affine (A := K) K ⟶ affine (A := K) (FiniteTypeCommHopfAlgCat.quotient L J))
    (G' := kPoints (_root_.CommHopfAlgCat.quotient L.obj J))
    (BorelTorusComparison.pointsEquiv (FiniteTypeCommHopfAlgCat.quotient L J) K).symm

/-- **The centralizer quotient has a Borel with nilpotent `K`-points** (characteristic two). -/
theorem exists_nilpotent_borel [CharP K 2]
    (hT : HopfIdeal.IsMaximalTorus K L.obj (HopfIdeal.kerOfSurjective π hπ)) :
    ∃ BC : HopfIdeal K (FiniteTypeCommHopfAlgCat.quotient L (BialgHom.centralizerHopfIdeal π)),
      HopfIdeal.IsBorelOverAlgClosed K
          (FiniteTypeCommHopfAlgCat.quotient L (BialgHom.centralizerHopfIdeal π)) BC ∧
        Group.IsNilpotent (kPoints (_root_.CommHopfAlgCat.quotient
          (FiniteTypeCommHopfAlgCat.quotient L (BialgHom.centralizerHopfIdeal π)).obj BC)) := by
  obtain ⟨BC, hBCT, hBC⟩ := TorusCentralizerBorel.exists_borel L π hπ hT
  obtain ⟨hIJ, hJT, hJ, -⟩ := TorusCentralizerBorel.comap_borel L π hπ BC hBCT hBC
  refine ⟨BC, hBC, ?_⟩
  exact kPoints_isNilpotent_of_iso (CommHopfAlgCat.Hom.quotientIsoOfSurjective
      (FiniteTypeCommHopfAlgCat.mkQuotient L (BialgHom.centralizerHopfIdeal π)).hom
      (TorusCentralizerBorel.mkQuotient_surjective L π) BC)
    (quotient_kPoints_isNilpotent L π hπ hT hIJ hJT hJ)

/-- **The literal `hS` of centralizer containment in characteristic two, CONDITIONAL on dimension induction's central step `hstep`** (characteristic two):
the whole centralizer quotient has geometrically solvable points. -/
theorem hS_of_centralStep [CharP K 2] [Algebra.Smooth K L]
    (hL : geometricallyConnectedCommHopfAlgProperty K L.obj)
    (hT : HopfIdeal.IsMaximalTorus K L.obj (HopfIdeal.kerOfSurjective π hπ))
    (hstep : ∀ (G : FiniteTypeCommHopfAlgCat.{u, u} K), smoothCommHopfAlgProperty K G.obj →
      geometricallyConnectedCommHopfAlgProperty K G.obj → ∀ B : HopfIdeal K G.obj,
      HopfIdeal.IsBorelOverAlgClosed K G B →
      Group.IsNilpotent (kPoints (_root_.CommHopfAlgCat.quotient G.obj B)) →
      ¬ geometricallySolvablePointsCommHopfAlgProperty K G.obj →
      ∃ I : HopfIdeal K G.obj, TauCeti.CommHopfAlgCat.centerDefiningIdeal G.obj ≤ I ∧
        smoothCommHopfAlgProperty K (_root_.CommHopfAlgCat.quotient G.obj I) ∧
        geometricallyConnectedCommHopfAlgProperty K (_root_.CommHopfAlgCat.quotient G.obj I) ∧
        0 < ringKrullDim (G.obj ⧸ I.toIdeal)) :
    geometricallySolvablePointsCommHopfAlgProperty K
      (FiniteTypeCommHopfAlgCat.quotient L (BialgHom.centralizerHopfIdeal π)).obj := by
  obtain ⟨BC, hBC, hnil⟩ := exists_nilpotent_borel L π hπ hT
  exact solvable_of_nilpotentBorel_of_centralStep hstep _
    (smooth_quotient_centralizer L π)
    (geometricallyConnected_quotient_centralizer_of_isMaximalTorus L hL π hπ hT) hBC hnil

/-- **Milne 17.29 in characteristic two, CONDITIONAL on `hstep` only**: centralizer containment in characteristic two with its `hS` supplied by
`hS_of_centralStep`. -/
theorem centralizer_le_of_isBorel_of_centralStep [CharP K 2] [Algebra.Smooth K L]
    (hL : geometricallyConnectedCommHopfAlgProperty K L.obj)
    (hT : HopfIdeal.IsMaximalTorus K L.obj (HopfIdeal.kerOfSurjective π hπ))
    (hstep : ∀ (G : FiniteTypeCommHopfAlgCat.{u, u} K), smoothCommHopfAlgProperty K G.obj →
      geometricallyConnectedCommHopfAlgProperty K G.obj → ∀ B : HopfIdeal K G.obj,
      HopfIdeal.IsBorelOverAlgClosed K G B →
      Group.IsNilpotent (kPoints (_root_.CommHopfAlgCat.quotient G.obj B)) →
      ¬ geometricallySolvablePointsCommHopfAlgProperty K G.obj →
      ∃ I : HopfIdeal K G.obj, TauCeti.CommHopfAlgCat.centerDefiningIdeal G.obj ≤ I ∧
        smoothCommHopfAlgProperty K (_root_.CommHopfAlgCat.quotient G.obj I) ∧
        geometricallyConnectedCommHopfAlgProperty K (_root_.CommHopfAlgCat.quotient G.obj I) ∧
        0 < ringKrullDim (G.obj ⧸ I.toIdeal))
    {B : HopfIdeal K L} (hB : HopfIdeal.IsBorelOverAlgClosed K L B)
    (hBT : B ≤ HopfIdeal.kerOfSurjective π hπ) :
    B ≤ BialgHom.centralizerHopfIdeal π :=
  CentralizerBorelCharTwo.centralizer_le_of_isBorel_charTwo L hL π hπ hT
    (hS_of_centralStep L π hπ hL hT hstep) hB hBT

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.CentralizerSolvableExit
