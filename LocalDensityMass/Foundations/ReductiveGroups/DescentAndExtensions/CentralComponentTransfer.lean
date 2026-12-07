import LocalDensityMass.Foundations.ReductiveGroups.BorelAndTori.BorelCentreComponent
import LocalDensityMass.Foundations.GroupCentres.GeometricCenterFactor
import TauCeti.Algebra.AlgebraicGroup.Center.Basic
import TauCeti.Algebra.AlgebraicGroup.Hopf.CentralPoint
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Basic

/-! # Transfer of the central component to `O(G)` (background for Milne 17.61(a))

Notation: `K` algebraically closed (any characteristic), `G = Spec O(G)` with
`O(G) = G.obj`, `B` a Hopf ideal (a Borel), `Q = O(G) ⧸ B` (`FiniteTypeCommHopfAlgCat.quotient G B`),
`J0 = BorelCentreComponent.component Q`.

The ambient centrality hypothesis `hcent` states that every `K`-point of `B` central in `B(K)` is central in `G(K)`.

* `centralPoint_of_component`: a `K`-point of `Q` factoring through `Q ⧸ J0` is central in `Q(K)`.
* `pointsEquiv_toConv`: the Spec-points equivalence sends `toConv φ` to `affineMap φ`.
* `centre_le_ker` (`hcent`): the whole centre ideal of `O(G)` lies in the kernel of `O(G) → Q → Q ⧸ J0`
 (`GeometricCenterFactor.ideal_le_ker`, `nativeIdeal_eq`).
* `ambientIdeal`, `ambientIso`, `centre_le_ambientIdeal`: the ideal `I = J0.comapOfSurjective (O(G) → Q)`,
 the quotient isomorphism `O(G) ⧸ I ≅ Q ⧸ J0`, and `centerDefiningIdeal O(G) ≤ I` under `hcent`.
* `centralStep_of_centrality` (`hpos`, `hcent`): the conclusion of the dimension induction premise `hstep` for one `G`, `B`.
* `hstep_of_centrality_of_dim` (ambient centrality and positive Borel dimension): the dimension induction premise `hstep` itself, from the universal forms of the
 ambient centrality and of positive Borel dimension for non-solvable `G`.

The transfer applies in arbitrary characteristic. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory WithConv TauCeti
open scoped TensorProduct CategoryTheory.MonObj
open LocalDensityMass.AffineEtaleReduction

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.CentralComponentTransfer

open NilpotentBorelInduction BorelCentreComponent

universe u

attribute [local instance] Over.cartesianMonoidalCategory
attribute [local instance] LocalDensityMass.Foundations.ReductiveGroups.specGroup

/-- The Spec-points equivalence sends the convolution point `toConv φ` to the literal `affineMap φ`. -/
theorem pointsEquiv_toConv {K : Type u} [Field K] (H : Type u) [CommRing H] [_root_.HopfAlgebra K H]
    (φ : H →ₐ[K] K) :
    BorelTorusComparison.pointsEquiv H K (toConv φ) = affineMap φ := by
  apply (BorelTorusComparison.pointsEquiv H K).symm.injective
  rw [MulEquiv.symm_apply_apply, BorelTorusComparison.pointsEquiv_symm, coordinates_affineMap]

variable {K : Type u} [Field K] [IsAlgClosed K]

/-- A `K`-point of `Q` factoring through `Q ⧸ J0` is central in `Q(K)` (`J0` contains the whole centre ideal;
TauCeti `mem_centerPointsSubgroup_iff`, `IsCentralPoint.commute`). -/
theorem centralPoint_of_component (Q : FiniteTypeCommHopfAlgCat.{u, u} K)
    (t : (Q.obj ⧸ (component Q).toIdeal) →ₐ[K] K) :
    (toConv (t.comp (Ideal.Quotient.mkₐ K (component Q).toIdeal)) : kPoints Q.obj) ∈
      Subgroup.center (kPoints Q.obj) := by
  have hq : (toConv (t.comp (Ideal.Quotient.mkₐ K (component Q).toIdeal)) : kPoints Q.obj) ∈
      TauCeti.CommHopfAlgCat.quotientPointsSubgroup Q.obj
        (TauCeti.CommHopfAlgCat.centerDefiningIdeal Q.obj) (CommAlgCat.of K K) := by
    rw [TauCeti.CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
    intro h hh
    rw [ofConv_toConv, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem.mpr
        (HopfIdeal.mem_toIdeal.mpr (centerDefiningIdeal_le_component Q hh)), map_zero]
  have hcp := (TauCeti.CommHopfAlgCat.mem_centerPointsSubgroup_iff Q.obj (CommAlgCat.of K K) _).mp hq
  rw [Subgroup.mem_center_iff]
  intro g
  exact (hcp.commute g).eq.symm

variable (G : FiniteTypeCommHopfAlgCat.{u, u} K) {B : HopfIdeal K G.obj}

/-- The coordinate map `O(G) → Q → Q ⧸ J0`. -/
noncomputable abbrev toComponent :
    G.obj →ₐ[K] (FiniteTypeCommHopfAlgCat.quotient G B).obj ⧸
      (component (FiniteTypeCommHopfAlgCat.quotient G B)).toIdeal :=
  (Ideal.Quotient.mkₐ K (component (FiniteTypeCommHopfAlgCat.quotient G B)).toIdeal).comp
    (FiniteTypeCommHopfAlgCat.toBialgHom (FiniteTypeCommHopfAlgCat.mkQuotient G B) :
      G.obj →ₐ[K] (FiniteTypeCommHopfAlgCat.quotient G B).obj)

/-- **The whole centre ideal of `O(G)` lies in the kernel of `O(G) → Q ⧸ J0`**, under `hcent`. -/
theorem centre_le_ker (hs : smoothCommHopfAlgProperty K G.obj)
    (hcent : ∀ b ∈ Subgroup.center (kPoints (_root_.CommHopfAlgCat.quotient G.obj B)),
      ∀ g : kPoints G.obj,
        Commute (((_root_.CommHopfAlgCat.Hom.mapPointsFunctor
          (_root_.CommHopfAlgCat.mkQuotient G.obj B)).app (CommAlgCat.of K K)).hom b) g) :
    (TauCeti.CommHopfAlgCat.centerDefiningIdeal G.obj).toIdeal ≤ RingHom.ker (toComponent G (B := B)) := by
  let Q := FiniteTypeCommHopfAlgCat.quotient G B
  haveI : Algebra.FiniteType K G.obj := G.property
  haveI : Algebra.Smooth K G.obj := hs
  haveI : Algebra.IsGeometricallyReduced K G.obj := TauCeti.isGeometricallyReduced_of_smooth K G.obj
  haveI : IsReduced G.obj := Algebra.isReduced_of_isGeometricallyReduced K
  haveI : Algebra.FiniteType K (Q.obj ⧸ (component Q).toIdeal) :=
    (FiniteTypeCommHopfAlgCat.quotient Q (component Q)).property
  haveI : Algebra.Smooth K (Q.obj ⧸ (component Q).toIdeal) := component_smooth Q
  haveI : Algebra.IsGeometricallyReduced K (Q.obj ⧸ (component Q).toIdeal) :=
    TauCeti.isGeometricallyReduced_of_smooth K _
  haveI : IsReduced (Q.obj ⧸ (component Q).toIdeal) := Algebra.isReduced_of_isGeometricallyReduced K
  have hle := GeometricCenterFactor.ideal_le_ker (toComponent G (B := B)) (fun t q => by
    have hb := centralPoint_of_component Q t
    have h := hcent _ hb (toConv q)
    have hval : ((_root_.CommHopfAlgCat.Hom.mapPointsFunctor
        (_root_.CommHopfAlgCat.mkQuotient G.obj B)).app (CommAlgCat.of K K)).hom
          (toConv (t.comp (Ideal.Quotient.mkₐ K (component Q).toIdeal))) =
        toConv (t.comp (toComponent G (B := B))) := rfl
    rw [hval] at h
    have h2 := h.map (BorelTorusComparison.pointsEquiv G.obj K).toMonoidHom
    simp only [MulEquiv.coe_toMonoidHom, pointsEquiv_toConv] at h2
    exact h2)
  rw [nativeIdeal_eq] at hle
  exact hle

/-- Surjectivity of `O(G) → Q` in the `toBialgHom` form. -/
theorem mkQuotient_surjective :
    Function.Surjective
      (FiniteTypeCommHopfAlgCat.toBialgHom (FiniteTypeCommHopfAlgCat.mkQuotient G B)) :=
  CommHopfAlgCat.mkQuotient_surjective G.obj B

/-- **The ambient ideal** `I = J0.comapOfSurjective (O(G) → Q)`: the whole inverse image of `J0` in `O(G)`. -/
noncomputable def ambientIdeal : HopfIdeal K G.obj :=
  (component (FiniteTypeCommHopfAlgCat.quotient G B)).comapOfSurjective
    (FiniteTypeCommHopfAlgCat.toBialgHom (FiniteTypeCommHopfAlgCat.mkQuotient G B))
    (mkQuotient_surjective G)

/-- **The quotient isomorphism** `O(G) ⧸ I ≅ Q ⧸ J0` (TauCeti `quotientIsoOfSurjective`). -/
noncomputable abbrev ambientIso :
    _root_.CommHopfAlgCat.quotient G.obj (ambientIdeal G (B := B)) ≅
      _root_.CommHopfAlgCat.quotient (FiniteTypeCommHopfAlgCat.quotient G B).obj
        (component (FiniteTypeCommHopfAlgCat.quotient G B)) :=
  CommHopfAlgCat.Hom.quotientIsoOfSurjective (FiniteTypeCommHopfAlgCat.mkQuotient G B).hom
    (mkQuotient_surjective G) (component (FiniteTypeCommHopfAlgCat.quotient G B))

/-- **The whole centre ideal of `O(G)` lies in the ambient ideal**, under `hcent`. -/
theorem centre_le_ambientIdeal (hs : smoothCommHopfAlgProperty K G.obj)
    (hcent : ∀ b ∈ Subgroup.center (kPoints (_root_.CommHopfAlgCat.quotient G.obj B)),
      ∀ g : kPoints G.obj,
        Commute (((_root_.CommHopfAlgCat.Hom.mapPointsFunctor
          (_root_.CommHopfAlgCat.mkQuotient G.obj B)).app (CommAlgCat.of K K)).hom b) g) :
    TauCeti.CommHopfAlgCat.centerDefiningIdeal G.obj ≤ ambientIdeal G (B := B) := by
  intro x hx
  rw [ambientIdeal, HopfIdeal.mem_comapOfSurjective]
  have h0 : toComponent G (B := B) x = 0 :=
    RingHom.mem_ker.mp (centre_le_ker G hs hcent (HopfIdeal.mem_toIdeal.mpr hx))
  rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem] at h0
  exact HopfIdeal.mem_toIdeal.mp h0

/-- **The conclusion of the dimension induction premise `hstep` for one `G`, `B`**, CONDITIONAL on `hpos` (positive Borel
dimension) and `hcent` (ambient centrality, the ambient centrality output form). -/
theorem centralStep_of_centrality (hs : smoothCommHopfAlgProperty K G.obj)
    (hB : HopfIdeal.IsBorelOverAlgClosed K G B)
    (hnil : Group.IsNilpotent (kPoints (_root_.CommHopfAlgCat.quotient G.obj B)))
    (hpos : 0 < ringKrullDim (G.obj ⧸ B.toIdeal))
    (hcent : ∀ b ∈ Subgroup.center (kPoints (_root_.CommHopfAlgCat.quotient G.obj B)),
      ∀ g : kPoints G.obj,
        Commute (((_root_.CommHopfAlgCat.Hom.mapPointsFunctor
          (_root_.CommHopfAlgCat.mkQuotient G.obj B)).app (CommAlgCat.of K K)).hom b) g) :
    ∃ I : HopfIdeal K G.obj, TauCeti.CommHopfAlgCat.centerDefiningIdeal G.obj ≤ I ∧
      smoothCommHopfAlgProperty K (_root_.CommHopfAlgCat.quotient G.obj I) ∧
      geometricallyConnectedCommHopfAlgProperty K (_root_.CommHopfAlgCat.quotient G.obj I) ∧
      0 < ringKrullDim (G.obj ⧸ I.toIdeal) := by
  let Q := FiniteTypeCommHopfAlgCat.quotient G B
  have hc := hB.2.prop
  have hQs : smoothCommHopfAlgProperty K Q.obj := hc.smooth
  have hQc : geometricallyConnectedCommHopfAlgProperty K Q.obj := hc.geometricallyConnected
  refine ⟨ambientIdeal G (B := B), centre_le_ambientIdeal G hs hcent, ?_, ?_, ?_⟩
  · exact (smoothCommHopfAlgProperty K).prop_of_iso (ambientIso G (B := B)).symm (component_smooth Q)
  · exact (geometricallyConnectedCommHopfAlgProperty K).prop_of_iso (ambientIso G (B := B)).symm
      (component_connected Q)
  · have hdim : ringKrullDim (G.obj ⧸ (ambientIdeal G (B := B)).toIdeal) =
        ringKrullDim (Q.obj ⧸ (component Q).toIdeal) :=
      ringKrullDim_eq_of_ringEquiv (RingEquiv.ofBijective
        (ambientIso G (B := B)).hom.hom.toAlgHom.toRingHom
        (ConcreteCategory.bijective_of_isIso (ambientIso G (B := B)).hom))
    rw [hdim, component_dim_eq Q]
    exact centre_dim_pos Q hQs hQc hnil hpos

/-- **The dimension induction premise `hstep`, CONDITIONAL on ambient centrality and positive Borel dimension**: the universal ambient centrality of central
`K`-points of a nilpotent Borel and positive Borel dimension for non-solvable `G`. -/
theorem hstep_of_centrality_of_dim
    (H3 : ∀ (G : FiniteTypeCommHopfAlgCat.{u, u} K), smoothCommHopfAlgProperty K G.obj →
      geometricallyConnectedCommHopfAlgProperty K G.obj → ∀ B : HopfIdeal K G.obj,
      HopfIdeal.IsBorelOverAlgClosed K G B →
      Group.IsNilpotent (kPoints (_root_.CommHopfAlgCat.quotient G.obj B)) →
      ∀ b ∈ Subgroup.center (kPoints (_root_.CommHopfAlgCat.quotient G.obj B)),
        ∀ g : kPoints G.obj,
          Commute (((_root_.CommHopfAlgCat.Hom.mapPointsFunctor
            (_root_.CommHopfAlgCat.mkQuotient G.obj B)).app (CommAlgCat.of K K)).hom b) g)
    (H5 : ∀ (G : FiniteTypeCommHopfAlgCat.{u, u} K), smoothCommHopfAlgProperty K G.obj →
      geometricallyConnectedCommHopfAlgProperty K G.obj → ∀ B : HopfIdeal K G.obj,
      HopfIdeal.IsBorelOverAlgClosed K G B →
      Group.IsNilpotent (kPoints (_root_.CommHopfAlgCat.quotient G.obj B)) →
      ¬ geometricallySolvablePointsCommHopfAlgProperty K G.obj →
      0 < ringKrullDim (G.obj ⧸ B.toIdeal)) :
    ∀ (G : FiniteTypeCommHopfAlgCat.{u, u} K), smoothCommHopfAlgProperty K G.obj →
      geometricallyConnectedCommHopfAlgProperty K G.obj → ∀ B : HopfIdeal K G.obj,
      HopfIdeal.IsBorelOverAlgClosed K G B →
      Group.IsNilpotent (kPoints (_root_.CommHopfAlgCat.quotient G.obj B)) →
      ¬ geometricallySolvablePointsCommHopfAlgProperty K G.obj →
      ∃ I : HopfIdeal K G.obj, TauCeti.CommHopfAlgCat.centerDefiningIdeal G.obj ≤ I ∧
        smoothCommHopfAlgProperty K (_root_.CommHopfAlgCat.quotient G.obj I) ∧
        geometricallyConnectedCommHopfAlgProperty K (_root_.CommHopfAlgCat.quotient G.obj I) ∧
        0 < ringKrullDim (G.obj ⧸ I.toIdeal) := by
  intro G hs hc B hB hnil hns
  exact centralStep_of_centrality G hs hB hnil (H5 G hs hc B hB hnil hns) (H3 G hs hc B hB hnil)

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.CentralComponentTransfer
