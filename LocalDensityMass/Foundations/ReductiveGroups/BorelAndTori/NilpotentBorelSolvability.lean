import LocalDensityMass.Foundations.ReductiveGroups.BorelAndTori.NilpotentBorelInductionIH
import LocalDensityMass.Foundations.ReductiveGroups.BorelAndTori.BorelCentreCentrality
import LocalDensityMass.Foundations.ReductiveGroups.BorelAndTori.BorelPositiveDimension

/-! # O10: the Milne 17.28 induction and its centralizer application in characteristic two

Accepted O8 supplies H3 and accepted O9 supplies H5 for the same Borel and the same strict
induction hypothesis. Bind both to `hstepIH_of_centrality_of_dim`, then apply the existing
well-founded induction. The resulting solvability theorem has no caller central-step or
induction hypothesis. The maximal-torus centralizer is therefore geometrically
solvable, and C5 gives its whole-ideal containment in every Borel containing that torus.

This module proves these characteristic-two results only. It does not prove Milne 17.61(a),
remove the multiplicative-type criterion for the center or alter a application. All quotients and centralizer
ideals are the ones used in the placed suppliers.
-/

noncomputable section

open CategoryTheory TauCeti

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.NilpotentBorelSolvability

open NilpotentBorelInduction

universe u

variable {K : Type u} [Field K] [IsAlgClosed K] [CharP K 2]

/-- The central step, from the same strict IH, with H3 and H5 proved internally. -/
theorem centralStep_of_strictIH
    (G : FiniteTypeCommHopfAlgCat.{u, u} K) (hs : smoothCommHopfAlgProperty K G.obj)
    (hc : geometricallyConnectedCommHopfAlgProperty K G.obj) {B : HopfIdeal K G.obj}
    (hB : HopfIdeal.IsBorelOverAlgClosed K G B)
    (hnil : Group.IsNilpotent (kPoints (_root_.CommHopfAlgCat.quotient G.obj B)))
    (hIH : ∀ (G' : FiniteTypeCommHopfAlgCat.{u, u} K), smoothCommHopfAlgProperty K G'.obj →
      geometricallyConnectedCommHopfAlgProperty K G'.obj →
      ringKrullDim G'.obj < ringKrullDim G.obj → ∀ B' : HopfIdeal K G'.obj,
      HopfIdeal.IsBorelOverAlgClosed K G' B' →
      Group.IsNilpotent (kPoints (_root_.CommHopfAlgCat.quotient G'.obj B')) →
      geometricallySolvablePointsCommHopfAlgProperty K G'.obj)
    (hns : ¬ geometricallySolvablePointsCommHopfAlgProperty K G.obj) :
    ∃ I : HopfIdeal K G.obj, TauCeti.CommHopfAlgCat.centerDefiningIdeal G.obj ≤ I ∧
      smoothCommHopfAlgProperty K (_root_.CommHopfAlgCat.quotient G.obj I) ∧
      geometricallyConnectedCommHopfAlgProperty K (_root_.CommHopfAlgCat.quotient G.obj I) ∧
      0 < ringKrullDim (G.obj ⧸ I.toIdeal) := by
  exact NilpotentBorelInductionIH.hstepIH_of_centrality_of_dim
    (fun G hs hc B hB hnil hIH hns ↦
      BorelCentreCentrality.borelCentre_central_of_strictIH G hs hc (B := B) hB hnil hIH hns)
    (fun G hs hc B hB hnil hIH hns ↦
      BorelPositiveDimension.borel_dim_pos_of_strictIH G hs hc (B := B) hB hnil hIH hns)
    G hs hc B hB hnil hIH hns

/-- Milne 17.28 in characteristic two: a nilpotent Borel point group implies geometric
solvability, without a caller central-step or induction premise. -/
theorem solvable_of_nilpotentBorel
    (G : FiniteTypeCommHopfAlgCat.{u, u} K) (hs : smoothCommHopfAlgProperty K G.obj)
    (hc : geometricallyConnectedCommHopfAlgProperty K G.obj) {B : HopfIdeal K G.obj}
    (hB : HopfIdeal.IsBorelOverAlgClosed K G B)
    (hnil : Group.IsNilpotent (kPoints (_root_.CommHopfAlgCat.quotient G.obj B))) :
    geometricallySolvablePointsCommHopfAlgProperty K G.obj := by
  exact NilpotentBorelInductionIH.solvable_of_nilpotentBorel_of_centralStepIH
    (fun G hs hc B hB hnil hIH hns ↦
      centralStep_of_strictIH G hs hc (B := B) hB hnil hIH hns)
    G hs hc (B := B) hB hnil

variable (L : FiniteTypeCommHopfAlgCat.{u, u} K) {X : Type u} [CommGroup X]
  (π : L →ₐc[K] MonoidAlgebra K X) (hπ : Function.Surjective π)

/-- The C5 hS for the maximal-torus centralizer, with no structural premise. -/
theorem centralizer_geometricallySolvable [Algebra.Smooth K L]
    (hL : geometricallyConnectedCommHopfAlgProperty K L.obj)
    (hT : HopfIdeal.IsMaximalTorus K L.obj (HopfIdeal.kerOfSurjective π hπ)) :
    geometricallySolvablePointsCommHopfAlgProperty K
      (FiniteTypeCommHopfAlgCat.quotient L (BialgHom.centralizerHopfIdeal π)).obj := by
  exact NilpotentBorelInductionIH.hS_of_centralStepIH L π hπ hL hT
    (fun G hs hc B hB hnil hIH hns ↦
      centralStep_of_strictIH G hs hc (B := B) hB hnil hIH hns)

/-- Milne 17.29 in characteristic two: the same whole maximal-torus centralizer lies in
every Borel containing that torus, with no caller hS or central-step premise. -/
theorem centralizer_le_of_isBorel [Algebra.Smooth K L]
    (hL : geometricallyConnectedCommHopfAlgProperty K L.obj)
    (hT : HopfIdeal.IsMaximalTorus K L.obj (HopfIdeal.kerOfSurjective π hπ))
    {B : HopfIdeal K L} (hB : HopfIdeal.IsBorelOverAlgClosed K L B)
    (hBT : B ≤ HopfIdeal.kerOfSurjective π hπ) :
    B ≤ BialgHom.centralizerHopfIdeal π := by
  exact CentralizerBorelCharTwo.centralizer_le_of_isBorel_charTwo L hL π hπ hT
    (centralizer_geometricallySolvable L π hπ hL hT) hB hBT

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.NilpotentBorelSolvability
