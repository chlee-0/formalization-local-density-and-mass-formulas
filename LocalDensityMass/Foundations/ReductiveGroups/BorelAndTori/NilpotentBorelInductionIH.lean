import LocalDensityMass.Foundations.ReductiveGroups.DescentAndExtensions.CentralComponentTransfer
import LocalDensityMass.Foundations.ReductiveGroups.BorelAndTori.CentralizerSolvableExit

/-! # The Milne 17.28 induction with the induction hypothesis in the step (background for Milne 17.61(a))

The dimension induction induction calls its central-step premise
without the induction hypothesis. Here the step premise `hstepIH` receives it: solvability of every strictly
smaller (Krull dimension) smooth geometrically connected finite-type group with a Borel whose `K`-points are
nilpotent, together with non-solvability of the current group. The proof is the dimension induction well-founded
induction with the hypothesis passed to the step. The induction hypothesis is used only below the current
dimension.

* `solvable_of_nilpotentBorel_of_centralStepIH`: Milne 17.28, CONDITIONAL on `hstepIH`.
* `hstepIH_of_centrality_of_dim`: `hstepIH` from ambient centrality and positive Borel dimension in the induction-hypothesis form, through `centralStep_of_centrality`.
* `hS_of_centralStepIH`, `centralizer_le_of_isBorel_of_centralStepIH` (characteristic two): the literal `hS`
 of centralizer containment in characteristic two and centralizer containment in characteristic two itself, CONDITIONAL on `hstepIH` (centralizer solvability nilpotent Borel, smoothness and connectedness of the centralizer).

`hstepIH`, ambient centrality and positive Borel dimension are explicit premises and are not proved here. -/

noncomputable section

open CategoryTheory TauCeti

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.NilpotentBorelInductionIH

open NilpotentBorelInduction CentralQuotientBorel

universe u

variable {K : Type u} [Field K] [IsAlgClosed K]

/-- **Milne 17.28 with the induction hypothesis in the step, CONDITIONAL on `hstepIH`.** -/
theorem solvable_of_nilpotentBorel_of_centralStepIH
    (hstepIH : ∀ (G : FiniteTypeCommHopfAlgCat.{u, u} K), smoothCommHopfAlgProperty K G.obj →
      geometricallyConnectedCommHopfAlgProperty K G.obj → ∀ B : HopfIdeal K G.obj,
      HopfIdeal.IsBorelOverAlgClosed K G B →
      Group.IsNilpotent (kPoints (_root_.CommHopfAlgCat.quotient G.obj B)) →
      (∀ (G' : FiniteTypeCommHopfAlgCat.{u, u} K), smoothCommHopfAlgProperty K G'.obj →
        geometricallyConnectedCommHopfAlgProperty K G'.obj →
        ringKrullDim G'.obj < ringKrullDim G.obj → ∀ B' : HopfIdeal K G'.obj,
        HopfIdeal.IsBorelOverAlgClosed K G' B' →
        Group.IsNilpotent (kPoints (_root_.CommHopfAlgCat.quotient G'.obj B')) →
        geometricallySolvablePointsCommHopfAlgProperty K G'.obj) →
      ¬ geometricallySolvablePointsCommHopfAlgProperty K G.obj →
      ∃ I : HopfIdeal K G.obj, TauCeti.CommHopfAlgCat.centerDefiningIdeal G.obj ≤ I ∧
        smoothCommHopfAlgProperty K (_root_.CommHopfAlgCat.quotient G.obj I) ∧
        geometricallyConnectedCommHopfAlgProperty K (_root_.CommHopfAlgCat.quotient G.obj I) ∧
        0 < ringKrullDim (G.obj ⧸ I.toIdeal))
    (G : FiniteTypeCommHopfAlgCat.{u, u} K) (hs : smoothCommHopfAlgProperty K G.obj)
    (hc : geometricallyConnectedCommHopfAlgProperty K G.obj) {B : HopfIdeal K G.obj}
    (hB : HopfIdeal.IsBorelOverAlgClosed K G B)
    (hnil : Group.IsNilpotent (kPoints (_root_.CommHopfAlgCat.quotient G.obj B))) :
    geometricallySolvablePointsCommHopfAlgProperty K G.obj := by
  suffices h : ∀ d : WithBot ℕ∞, ∀ G : FiniteTypeCommHopfAlgCat.{u, u} K,
      ringKrullDim G.obj = d → smoothCommHopfAlgProperty K G.obj →
      geometricallyConnectedCommHopfAlgProperty K G.obj → ∀ B : HopfIdeal K G.obj,
      HopfIdeal.IsBorelOverAlgClosed K G B →
      Group.IsNilpotent (kPoints (_root_.CommHopfAlgCat.quotient G.obj B)) →
      geometricallySolvablePointsCommHopfAlgProperty K G.obj from
    h _ G rfl hs hc B hB hnil
  intro d
  induction d using WellFoundedLT.induction with
  | _ d ih =>
  intro G hd hs hc B hB hnil
  by_contra hns
  have hIH : ∀ (G' : FiniteTypeCommHopfAlgCat.{u, u} K), smoothCommHopfAlgProperty K G'.obj →
      geometricallyConnectedCommHopfAlgProperty K G'.obj →
      ringKrullDim G'.obj < ringKrullDim G.obj → ∀ B' : HopfIdeal K G'.obj,
      HopfIdeal.IsBorelOverAlgClosed K G' B' →
      Group.IsNilpotent (kPoints (_root_.CommHopfAlgCat.quotient G'.obj B')) →
      geometricallySolvablePointsCommHopfAlgProperty K G'.obj :=
    fun G' hs' hc' hlt B' hB' hnil' => ih _ (hlt.trans_eq hd) G' rfl hs' hc' B' hB' hnil'
  obtain ⟨I, hZ, hZs, hZc, hpos⟩ := hstepIH G hs hc B hB hnil hIH hns
  haveI : Algebra.Smooth K G.obj := hs
  haveI : Algebra.IsGeometricallyReduced K G.obj := TauCeti.isGeometricallyReduced_of_smooth K G.obj
  have hC := ih _ ((quotient_dim_lt G (isNormal_of_le G hZ) hpos).trans_eq hd)
    (quotientObj G (isNormal_of_le G hZ)) rfl (quotient_smooth G (isNormal_of_le G hZ))
    (quotient_connected G (isNormal_of_le G hZ) hc) (imageIdeal G hZ B)
    (quotient_borel G hZ hZs hZc hB) (quotient_points_nilpotent G hZ B hnil)
  exact hns (solvable_exit G hZ hC)

/-- **`hstepIH` from ambient centrality and positive Borel dimension in the induction-hypothesis form** ( `centralStep_of_centrality`). -/
theorem hstepIH_of_centrality_of_dim
    (H3 : ∀ (G : FiniteTypeCommHopfAlgCat.{u, u} K), smoothCommHopfAlgProperty K G.obj →
      geometricallyConnectedCommHopfAlgProperty K G.obj → ∀ B : HopfIdeal K G.obj,
      HopfIdeal.IsBorelOverAlgClosed K G B →
      Group.IsNilpotent (kPoints (_root_.CommHopfAlgCat.quotient G.obj B)) →
      (∀ (G' : FiniteTypeCommHopfAlgCat.{u, u} K), smoothCommHopfAlgProperty K G'.obj →
        geometricallyConnectedCommHopfAlgProperty K G'.obj →
        ringKrullDim G'.obj < ringKrullDim G.obj → ∀ B' : HopfIdeal K G'.obj,
        HopfIdeal.IsBorelOverAlgClosed K G' B' →
        Group.IsNilpotent (kPoints (_root_.CommHopfAlgCat.quotient G'.obj B')) →
        geometricallySolvablePointsCommHopfAlgProperty K G'.obj) →
      ¬ geometricallySolvablePointsCommHopfAlgProperty K G.obj →
      ∀ b ∈ Subgroup.center (kPoints (_root_.CommHopfAlgCat.quotient G.obj B)),
        ∀ g : kPoints G.obj,
          Commute (((_root_.CommHopfAlgCat.Hom.mapPointsFunctor
            (_root_.CommHopfAlgCat.mkQuotient G.obj B)).app (CommAlgCat.of K K)).hom b) g)
    (H5 : ∀ (G : FiniteTypeCommHopfAlgCat.{u, u} K), smoothCommHopfAlgProperty K G.obj →
      geometricallyConnectedCommHopfAlgProperty K G.obj → ∀ B : HopfIdeal K G.obj,
      HopfIdeal.IsBorelOverAlgClosed K G B →
      Group.IsNilpotent (kPoints (_root_.CommHopfAlgCat.quotient G.obj B)) →
      (∀ (G' : FiniteTypeCommHopfAlgCat.{u, u} K), smoothCommHopfAlgProperty K G'.obj →
        geometricallyConnectedCommHopfAlgProperty K G'.obj →
        ringKrullDim G'.obj < ringKrullDim G.obj → ∀ B' : HopfIdeal K G'.obj,
        HopfIdeal.IsBorelOverAlgClosed K G' B' →
        Group.IsNilpotent (kPoints (_root_.CommHopfAlgCat.quotient G'.obj B')) →
        geometricallySolvablePointsCommHopfAlgProperty K G'.obj) →
      ¬ geometricallySolvablePointsCommHopfAlgProperty K G.obj →
      0 < ringKrullDim (G.obj ⧸ B.toIdeal)) :
    ∀ (G : FiniteTypeCommHopfAlgCat.{u, u} K), smoothCommHopfAlgProperty K G.obj →
      geometricallyConnectedCommHopfAlgProperty K G.obj → ∀ B : HopfIdeal K G.obj,
      HopfIdeal.IsBorelOverAlgClosed K G B →
      Group.IsNilpotent (kPoints (_root_.CommHopfAlgCat.quotient G.obj B)) →
      (∀ (G' : FiniteTypeCommHopfAlgCat.{u, u} K), smoothCommHopfAlgProperty K G'.obj →
        geometricallyConnectedCommHopfAlgProperty K G'.obj →
        ringKrullDim G'.obj < ringKrullDim G.obj → ∀ B' : HopfIdeal K G'.obj,
        HopfIdeal.IsBorelOverAlgClosed K G' B' →
        Group.IsNilpotent (kPoints (_root_.CommHopfAlgCat.quotient G'.obj B')) →
        geometricallySolvablePointsCommHopfAlgProperty K G'.obj) →
      ¬ geometricallySolvablePointsCommHopfAlgProperty K G.obj →
      ∃ I : HopfIdeal K G.obj, TauCeti.CommHopfAlgCat.centerDefiningIdeal G.obj ≤ I ∧
        smoothCommHopfAlgProperty K (_root_.CommHopfAlgCat.quotient G.obj I) ∧
        geometricallyConnectedCommHopfAlgProperty K (_root_.CommHopfAlgCat.quotient G.obj I) ∧
        0 < ringKrullDim (G.obj ⧸ I.toIdeal) := by
  intro G hs hc B hB hnil hIH hns
  exact CentralComponentTransfer.centralStep_of_centrality G hs hB hnil
    (H5 G hs hc B hB hnil hIH hns) (H3 G hs hc B hB hnil hIH hns)

variable (L : FiniteTypeCommHopfAlgCat.{u, u} K) {X : Type u} [CommGroup X]
  (π : L →ₐc[K] MonoidAlgebra K X) (hπ : Function.Surjective π)

/-- **The literal `hS` of centralizer containment in characteristic two, CONDITIONAL on `hstepIH`** (characteristic two). -/
theorem hS_of_centralStepIH [CharP K 2] [Algebra.Smooth K L]
    (hL : geometricallyConnectedCommHopfAlgProperty K L.obj)
    (hT : HopfIdeal.IsMaximalTorus K L.obj (HopfIdeal.kerOfSurjective π hπ))
    (hstepIH : ∀ (G : FiniteTypeCommHopfAlgCat.{u, u} K), smoothCommHopfAlgProperty K G.obj →
      geometricallyConnectedCommHopfAlgProperty K G.obj → ∀ B : HopfIdeal K G.obj,
      HopfIdeal.IsBorelOverAlgClosed K G B →
      Group.IsNilpotent (kPoints (_root_.CommHopfAlgCat.quotient G.obj B)) →
      (∀ (G' : FiniteTypeCommHopfAlgCat.{u, u} K), smoothCommHopfAlgProperty K G'.obj →
        geometricallyConnectedCommHopfAlgProperty K G'.obj →
        ringKrullDim G'.obj < ringKrullDim G.obj → ∀ B' : HopfIdeal K G'.obj,
        HopfIdeal.IsBorelOverAlgClosed K G' B' →
        Group.IsNilpotent (kPoints (_root_.CommHopfAlgCat.quotient G'.obj B')) →
        geometricallySolvablePointsCommHopfAlgProperty K G'.obj) →
      ¬ geometricallySolvablePointsCommHopfAlgProperty K G.obj →
      ∃ I : HopfIdeal K G.obj, TauCeti.CommHopfAlgCat.centerDefiningIdeal G.obj ≤ I ∧
        smoothCommHopfAlgProperty K (_root_.CommHopfAlgCat.quotient G.obj I) ∧
        geometricallyConnectedCommHopfAlgProperty K (_root_.CommHopfAlgCat.quotient G.obj I) ∧
        0 < ringKrullDim (G.obj ⧸ I.toIdeal)) :
    geometricallySolvablePointsCommHopfAlgProperty K
      (FiniteTypeCommHopfAlgCat.quotient L (BialgHom.centralizerHopfIdeal π)).obj := by
  obtain ⟨BC, hBC, hnil⟩ := CentralizerSolvableExit.exists_nilpotent_borel L π hπ hT
  exact solvable_of_nilpotentBorel_of_centralStepIH hstepIH _
    (smooth_quotient_centralizer L π)
    (geometricallyConnected_quotient_centralizer_of_isMaximalTorus L hL π hπ hT) hBC hnil

/-- **Milne 17.29 in characteristic two, CONDITIONAL on `hstepIH` only**: centralizer containment in characteristic two with `hS` from
`hS_of_centralStepIH`. -/
theorem centralizer_le_of_isBorel_of_centralStepIH [CharP K 2] [Algebra.Smooth K L]
    (hL : geometricallyConnectedCommHopfAlgProperty K L.obj)
    (hT : HopfIdeal.IsMaximalTorus K L.obj (HopfIdeal.kerOfSurjective π hπ))
    (hstepIH : ∀ (G : FiniteTypeCommHopfAlgCat.{u, u} K), smoothCommHopfAlgProperty K G.obj →
      geometricallyConnectedCommHopfAlgProperty K G.obj → ∀ B : HopfIdeal K G.obj,
      HopfIdeal.IsBorelOverAlgClosed K G B →
      Group.IsNilpotent (kPoints (_root_.CommHopfAlgCat.quotient G.obj B)) →
      (∀ (G' : FiniteTypeCommHopfAlgCat.{u, u} K), smoothCommHopfAlgProperty K G'.obj →
        geometricallyConnectedCommHopfAlgProperty K G'.obj →
        ringKrullDim G'.obj < ringKrullDim G.obj → ∀ B' : HopfIdeal K G'.obj,
        HopfIdeal.IsBorelOverAlgClosed K G' B' →
        Group.IsNilpotent (kPoints (_root_.CommHopfAlgCat.quotient G'.obj B')) →
        geometricallySolvablePointsCommHopfAlgProperty K G'.obj) →
      ¬ geometricallySolvablePointsCommHopfAlgProperty K G.obj →
      ∃ I : HopfIdeal K G.obj, TauCeti.CommHopfAlgCat.centerDefiningIdeal G.obj ≤ I ∧
        smoothCommHopfAlgProperty K (_root_.CommHopfAlgCat.quotient G.obj I) ∧
        geometricallyConnectedCommHopfAlgProperty K (_root_.CommHopfAlgCat.quotient G.obj I) ∧
        0 < ringKrullDim (G.obj ⧸ I.toIdeal))
    {B : HopfIdeal K L} (hB : HopfIdeal.IsBorelOverAlgClosed K L B)
    (hBT : B ≤ HopfIdeal.kerOfSurjective π hπ) :
    B ≤ BialgHom.centralizerHopfIdeal π :=
  CentralizerBorelCharTwo.centralizer_le_of_isBorel_charTwo L hL π hπ hT
    (hS_of_centralStepIH L π hπ hL hT hstepIH) hB hBT

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.NilpotentBorelInductionIH
