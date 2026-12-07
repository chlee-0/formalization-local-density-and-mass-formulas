import LocalDensityMass.Foundations.ReductiveGroups.BorelAndTori.CentralQuotientBorel
import TauCeti.Algebra.AlgebraicGroup.Smooth.AlgebraicallyClosed
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.RingTheory.Smooth.GeometricallyReduced

/-! # The dimension induction of Milne 17.28 (background for Milne 17.61(a))

Setting: `K` algebraically closed (any characteristic), `G = Spec H` with `H` a finite-type
commutative Hopf algebra, smooth and geometrically connected, and `B` a Borel subgroup of `G`
(`IsBorelOverAlgClosed`) whose `K`-points form a nilpotent group.

* `kPoints A`: the `K`-points `HopfAlgebra.points (H := A) (CommAlgCat.of K K)`, an `abbrev` whose only
 purpose is that the Hopf algebra `A` stays visible in printed types.
* Quotient step (`quotient_smooth`, `quotient_connected`, `quotient_dim_lt`, `quotient_borel`,
 `quotient_points_nilpotent`): for a central `Z = Spec(H/I)` (`hZ : centerDefiningIdeal H ≤ I`), smooth,
 geometrically connected and of positive dimension, `C = O(G/Z)` (`quotientObj`) is again
 smooth and geometrically connected, of strictly smaller Krull dimension, and the image `J_B` ( `imageIdeal`) is a Borel of `C` with nilpotent `K`-points.
* `solvable_of_nilpotentBorel_of_centralStep`: **Milne 17.28, CONDITIONAL on the central step
 `hstep`**: if every smooth geometrically connected `G` with a Borel with nilpotent `K`-points that is
 not geometrically solvable has a smooth, geometrically connected central subgroup of positive
 dimension, then every such `G` has geometrically solvable points. Well-founded induction on
 `ringKrullDim H`, use `solvable_exit` to conclude solvability.

`hstep` is the Milne 17.28 central-step content (positive-dimensional `Z(B)°` and its centrality in
`G` by the closed-orbit argument); it is an explicit premise here and is not proved. No characteristic
premise. -/

open CategoryTheory WithConv TauCeti

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.NilpotentBorelInduction

open CentralQuotientBorel

universe u

/-- Dimension arithmetic: `a + c = h`, `0 < a`, `h ≠ ⊤` and `c ≠ ⊥` give `c < h` in `WithBot ℕ∞`. -/
theorem dim_lt_of_add_eq {a c h : WithBot ℕ∞} (hsum : a + c = h) (ha : 0 < a) (hh : h ≠ ⊤)
    (hc : c ≠ ⊥) : c < h := by
  obtain ⟨a', rfl⟩ := WithBot.ne_bot_iff_exists.mp (ne_bot_of_gt ha)
  obtain ⟨c', rfl⟩ := WithBot.ne_bot_iff_exists.mp hc
  subst hsum
  have ha' : 0 < a' := by exact_mod_cast ha
  have hh' : a' + c' ≠ ⊤ := by
    intro h
    apply hh
    rw [← WithBot.coe_add, h]
    rfl
  obtain ⟨a'', rfl⟩ := ENat.ne_top_iff_exists.mp (WithTop.add_ne_top.mp hh').1
  obtain ⟨c'', rfl⟩ := ENat.ne_top_iff_exists.mp (WithTop.add_ne_top.mp hh').2
  have : 0 < a'' := by exact_mod_cast ha'
  rw [← WithBot.coe_add, WithBot.coe_lt_coe, ← ENat.natCast_add, ENat.natCast_lt_natCast]
  omega

variable {K : Type u} [Field K]

/-- The `K`-points of `A`, with `A` explicit in the display. -/
noncomputable abbrev kPoints (A : _root_.CommHopfAlgCat.{u} K) : GrpCat.{u} :=
  HopfAlgebra.points (H := A) (CommAlgCat.of K K)

/-- A finite-type commutative Hopf algebra over a field has finite Krull dimension. -/
theorem finiteRingKrullDim_obj (G : FiniteTypeCommHopfAlgCat.{u, u} K) :
    FiniteRingKrullDim G.obj := by
  haveI : Nontrivial G.obj := (Bialgebra.counitAlgHom K G.obj).toRingHom.domain_nontrivial
  haveI : Algebra.FiniteType K G.obj := G.property
  exact TauCeti.finiteRingKrullDim_of_finiteType K G.obj

section Step

variable [IsAlgClosed K] (G : FiniteTypeCommHopfAlgCat.{u, u} K)
  [Algebra.IsGeometricallyReduced K G.obj] {I : HopfIdeal K G.obj}

/-- `C = O(G/Z)` is smooth: it is a reduced subalgebra of the reduced `O(G)`, `K` algebraically closed. -/
theorem quotient_smooth (hI : I.IsNormal) :
    smoothCommHopfAlgProperty K (quotientObj G hI).obj := by
  haveI : Algebra.FiniteType K (quotientObj G hI).obj := hI.finiteType_coinvariants
  haveI : IsReduced G.obj := Algebra.isReduced_of_isGeometricallyReduced K
  haveI : IsReduced (quotientObj G hI).obj :=
    isReduced_of_injective (proj G hI).hom.toAlgHom (proj_faithfullyFlat G hI).injective
  exact smoothCommHopfAlgProperty_of_isAlgClosed_of_isReduced K _

/-- `C = O(G/Z)` is geometrically connected (it embeds into `O(G)`). -/
theorem quotient_connected (hI : I.IsNormal)
    (hc : geometricallyConnectedCommHopfAlgProperty K G.obj) :
    geometricallyConnectedCommHopfAlgProperty K (quotientObj G hI).obj :=
  geometricallyConnectedCommHopfAlgProperty.of_injective (H := (quotientObj G hI).obj) (H' := G.obj)
    (proj G hI).hom.toAlgHom (proj_faithfullyFlat G hI).injective hc

/-- **Strict dimension decrease**: `dim C < dim G` when `Z = Spec(H/I)` has positive dimension. -/
theorem quotient_dim_lt (hI : I.IsNormal) (hpos : 0 < ringKrullDim (G.obj ⧸ I.toIdeal)) :
    ringKrullDim (quotientObj G hI).obj < ringKrullDim G.obj := by
  haveI := finiteRingKrullDim_obj G
  haveI := finiteRingKrullDim_obj (quotientObj G hI)
  exact dim_lt_of_add_eq (dim_add G hI) hpos ringKrullDim_ne_top ringKrullDim_ne_bot

/-- The image `J_B` of a Borel `B` of `G` is a Borel of `C` (central quotient argument (b), first component). -/
theorem quotient_borel (hZ : TauCeti.CommHopfAlgCat.centerDefiningIdeal G.obj ≤ I)
    (hZs : smoothCommHopfAlgProperty K (_root_.CommHopfAlgCat.quotient G.obj I))
    (hZc : geometricallyConnectedCommHopfAlgProperty K (_root_.CommHopfAlgCat.quotient G.obj I))
    {B : HopfIdeal K G.obj} (hB : HopfIdeal.IsBorelOverAlgClosed K G B) :
    HopfIdeal.IsBorelOverAlgClosed K (quotientObj G (isNormal_of_le G hZ)) (imageIdeal G hZ B) :=
  (image_isBorelOverAlgClosed G hZ B hZs hZc hB).1

/-- **Nilpotence of the image of the rational points**: nilpotent `K`-points of
`H/B` give nilpotent `K`-points of `C/J_B`, with both Hopf algebras visible. The conclusion is on
`TauCeti.CommHopfAlgCat.image (imageMap G hZ B)`, the abbreviation of
`CommHopfAlgCat.quotient C (HopfIdeal.ker (imageMap G hZ B).hom) = CommHopfAlgCat.quotient C J_B`. -/
theorem quotient_points_nilpotent (hZ : TauCeti.CommHopfAlgCat.centerDefiningIdeal G.obj ≤ I)
    (B : HopfIdeal K G.obj)
    (hnil : Group.IsNilpotent (kPoints (_root_.CommHopfAlgCat.quotient G.obj B))) :
    Group.IsNilpotent (kPoints (_root_.CommHopfAlgCat.quotient
      (quotientObj G (isNormal_of_le G hZ)).obj (imageIdeal G hZ B))) :=
  image_points_nilpotent G hZ B hnil

end Step

/-- **Milne 17.28, CONDITIONAL on the central step `hstep`.** Over an algebraically closed `K` (any
characteristic), let `G = Spec H` be smooth and geometrically connected of finite type with a Borel `B`
whose `K`-points are nilpotent. Assume `hstep`: every such `G` (same universe) that is not geometrically
solvable has a Hopf ideal `I` with `centerDefiningIdeal ≤ I` (central `Z = Spec(H/I)`), `H/I` smooth and
geometrically connected, and `0 < dim (H/I)`. Then `G` has geometrically solvable points. -/
theorem solvable_of_nilpotentBorel_of_centralStep [IsAlgClosed K]
    (hstep : ∀ (G : FiniteTypeCommHopfAlgCat.{u, u} K), smoothCommHopfAlgProperty K G.obj →
      geometricallyConnectedCommHopfAlgProperty K G.obj → ∀ B : HopfIdeal K G.obj,
      HopfIdeal.IsBorelOverAlgClosed K G B →
      Group.IsNilpotent (kPoints (_root_.CommHopfAlgCat.quotient G.obj B)) →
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
  obtain ⟨I, hZ, hZs, hZc, hpos⟩ := hstep G hs hc B hB hnil hns
  haveI : Algebra.Smooth K G.obj := hs
  haveI : Algebra.IsGeometricallyReduced K G.obj := TauCeti.isGeometricallyReduced_of_smooth K G.obj
  have hC := ih _ ((quotient_dim_lt G (isNormal_of_le G hZ) hpos).trans_eq hd)
    (quotientObj G (isNormal_of_le G hZ)) rfl (quotient_smooth G (isNormal_of_le G hZ))
    (quotient_connected G (isNormal_of_le G hZ) hc) (imageIdeal G hZ B)
    (quotient_borel G hZ hZs hZc hB) (quotient_points_nilpotent G hZ B hnil)
  exact hns (solvable_exit G hZ hC)

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.NilpotentBorelInduction
