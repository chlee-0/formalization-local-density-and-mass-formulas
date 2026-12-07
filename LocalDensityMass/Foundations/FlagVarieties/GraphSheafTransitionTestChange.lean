import LocalDensityMass.Foundations.FlagVarieties.GraphSheafTestChange

/-! OLD whole graph sheaf transitions commute with same change of Scheme test. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module
universe u
namespace LocalDensityMass.SubspaceGraphChart

/-- A whole subobject square is determined by its ambient square and target Mono. -/
theorem wholeSubobjectTestChange_square {C D : Type*} [Category C] [Category D]
    (F : C ⥤ D) {P Q E : C} {P' Q' E' : D}
    (i : P ⟶ E) (j : Q ⟶ E) (i' : P' ⟶ E') (j' : Q' ⟶ E') [Mono j']
    (g : P ⟶ Q) (g' : P' ⟶ Q') (a : F.obj P ⟶ P') (b : F.obj Q ⟶ Q') (c : F.obj E ⟶ E')
    (hg : g ≫ j = i) (hg' : g' ≫ j' = i')
    (ha : F.map i ≫ c = a ≫ i') (hb : F.map j ≫ c = b ≫ j') :
    F.map g ≫ b = a ≫ g' := by
  apply (cancel_mono j').mp
  rw [Category.assoc, ← hb, ← Category.assoc, ← F.map_comp, hg, ha, Category.assoc, hg']

variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]
  {I J I' J' : Type} [Fintype I] [Fintype J] [Fintype I'] [Fintype J']
  [DecidableEq I] [DecidableEq J] [DecidableEq I'] [DecidableEq J']
  (b : Basis (I ⊕ J) k V) (c : Basis (I' ⊕ J') k V)
  {X Y : Over (NaiveOrthogonal.Base (A := k))} (f : Y ⟶ X)
  (q : X ⟶ object k I J) (r : X ⟶ object k I' J')
  (h : scalarGraph b (NaiveOrthogonal.globalRing X) (coordinates q) =
    scalarGraph c (NaiveOrthogonal.globalRing X) (coordinates r))

/-- The OLD finite whole incidence theorem transports equality on every Scheme test. -/
theorem scalarGraph_eq_precompose
    (h : scalarGraph b (NaiveOrthogonal.globalRing X) (coordinates q) =
      scalarGraph c (NaiveOrthogonal.globalRing X) (coordinates r)) :
    scalarGraph b (NaiveOrthogonal.globalRing Y) (coordinates (f ≫ q)) =
      scalarGraph c (NaiveOrthogonal.globalRing Y) (coordinates (f ≫ r)) :=
  le_antisymm (incidence_precompose b c f q r h.le) (incidence_precompose c b f r q h.ge)

/-- The OLD whole forward transition commutes with same test-change maps. -/
theorem graphSheafIsoOfEq_testChange_hom :
    (Scheme.Modules.pullback f.left).map
        (pulledGraphSheafIsoOfEq b (NaiveOrthogonal.globalRing X) (coordinates q) X.left.toSpecΓ
          c (coordinates r) h).hom ≫ (canonicalGraphSheafTestChangeIso (I := I') f).hom =
      (canonicalGraphSheafTestChangeIso (I := I) f).hom ≫
        (pulledGraphSheafIsoOfEq b (NaiveOrthogonal.globalRing Y) (coordinates (f ≫ q)) Y.left.toSpecΓ
          c (coordinates (f ≫ r)) (scalarGraph_eq_precompose b c f q r h)).hom := by
  letI := pulledGraphSheafInclusion_mono c (NaiveOrthogonal.globalRing Y) (coordinates (f ≫ r)) Y.left.toSpecΓ
  exact wholeSubobjectTestChange_square (Scheme.Modules.pullback f.left)
    (pulledGraphSheafInclusion b (NaiveOrthogonal.globalRing X) (coordinates q) X.left.toSpecΓ)
    (pulledGraphSheafInclusion c (NaiveOrthogonal.globalRing X) (coordinates r) X.left.toSpecΓ)
    (pulledGraphSheafInclusion b (NaiveOrthogonal.globalRing Y) (coordinates (f ≫ q)) Y.left.toSpecΓ)
    (pulledGraphSheafInclusion c (NaiveOrthogonal.globalRing Y) (coordinates (f ≫ r)) Y.left.toSpecΓ)
    _ _ _ _ (canonicalCarrierSheafTestChangeIso (V := V) f).hom
    (pulledGraphSheafIsoOfEq_hom_inclusion b _ _ _ c _ h)
    (pulledGraphSheafIsoOfEq_hom_inclusion b _ _ _ c _ (scalarGraph_eq_precompose b c f q r h))
    (canonicalGraphSheafTestChange_inclusion f b q) (canonicalGraphSheafTestChange_inclusion f c r)

/-- The inverse OLD transition satisfies its whole change-of-test square. -/
theorem graphSheafIsoOfEq_testChange_inv :
    (Scheme.Modules.pullback f.left).map
        (pulledGraphSheafIsoOfEq b (NaiveOrthogonal.globalRing X) (coordinates q) X.left.toSpecΓ
          c (coordinates r) h).inv ≫ (canonicalGraphSheafTestChangeIso (I := I) f).hom =
      (canonicalGraphSheafTestChangeIso (I := I') f).hom ≫
        (pulledGraphSheafIsoOfEq b (NaiveOrthogonal.globalRing Y) (coordinates (f ≫ q)) Y.left.toSpecΓ
          c (coordinates (f ≫ r)) (scalarGraph_eq_precompose b c f q r h)).inv := by
  letI := pulledGraphSheafInclusion_mono b (NaiveOrthogonal.globalRing Y) (coordinates (f ≫ q)) Y.left.toSpecΓ
  exact wholeSubobjectTestChange_square (Scheme.Modules.pullback f.left)
    (pulledGraphSheafInclusion c (NaiveOrthogonal.globalRing X) (coordinates r) X.left.toSpecΓ)
    (pulledGraphSheafInclusion b (NaiveOrthogonal.globalRing X) (coordinates q) X.left.toSpecΓ)
    (pulledGraphSheafInclusion c (NaiveOrthogonal.globalRing Y) (coordinates (f ≫ r)) Y.left.toSpecΓ)
    (pulledGraphSheafInclusion b (NaiveOrthogonal.globalRing Y) (coordinates (f ≫ q)) Y.left.toSpecΓ)
    _ _ _ _ (canonicalCarrierSheafTestChangeIso (V := V) f).hom
    (pulledGraphSheafIsoOfEq_inv_inclusion b _ _ _ c _ h)
    (pulledGraphSheafIsoOfEq_inv_inclusion b _ _ _ c _ (scalarGraph_eq_precompose b c f q r h))
    (canonicalGraphSheafTestChange_inclusion f c r) (canonicalGraphSheafTestChange_inclusion f b q)

/-- Equality of whole Isos, retaining both maps and all inverse laws. -/
theorem graphSheafIsoOfEq_testChange :
    (Scheme.Modules.pullback f.left).mapIso
        (pulledGraphSheafIsoOfEq b (NaiveOrthogonal.globalRing X) (coordinates q) X.left.toSpecΓ
          c (coordinates r) h) ≪≫ canonicalGraphSheafTestChangeIso (I := I') f =
      canonicalGraphSheafTestChangeIso (I := I) f ≪≫
        pulledGraphSheafIsoOfEq b (NaiveOrthogonal.globalRing Y) (coordinates (f ≫ q)) Y.left.toSpecΓ
          c (coordinates (f ≫ r)) (scalarGraph_eq_precompose b c f q r h) := by
  apply Iso.ext
  exact graphSheafIsoOfEq_testChange_hom b c f q r h

/-- Whole transition squares compose through the same middle comparison. -/
theorem wholeTestChange_composition {C D : Type*} [Category C] [Category D]
    (F : C ⥤ D) {P Q T : C} {P' Q' T' : D}
    (g : P ⟶ Q) (v : Q ⟶ T) (g' : P' ⟶ Q') (v' : Q' ⟶ T')
    (a : F.obj P ⟶ P') (b : F.obj Q ⟶ Q') (c : F.obj T ⟶ T')
    (hg : F.map g ≫ b = a ≫ g') (hv : F.map v ≫ c = b ≫ v') :
    F.map (g ≫ v) ≫ c = a ≫ g' ≫ v' := by
  rw [F.map_comp, Category.assoc, hv, ← Category.assoc, hg, Category.assoc]

/-- The OLD entire triple transition product commutes with test change. -/
theorem graphSheafIsoOfEq_testChange_triple
    {I'' J'' : Type} [Fintype I''] [Fintype J''] [DecidableEq I''] [DecidableEq J'']
    (d : Basis (I'' ⊕ J'') k V) (v : X ⟶ object k I'' J'')
    (h' : scalarGraph c (NaiveOrthogonal.globalRing X) (coordinates r) =
      scalarGraph d (NaiveOrthogonal.globalRing X) (coordinates v)) :
    (Scheme.Modules.pullback f.left).map
      ((pulledGraphSheafIsoOfEq b (NaiveOrthogonal.globalRing X) (coordinates q) X.left.toSpecΓ c (coordinates r) h).hom ≫
        (pulledGraphSheafIsoOfEq c (NaiveOrthogonal.globalRing X) (coordinates r) X.left.toSpecΓ d (coordinates v) h').hom) ≫
          (canonicalGraphSheafTestChangeIso (I := I'') f).hom =
      (canonicalGraphSheafTestChangeIso (I := I) f).hom ≫
        (pulledGraphSheafIsoOfEq b (NaiveOrthogonal.globalRing Y) (coordinates (f ≫ q)) Y.left.toSpecΓ
          c (coordinates (f ≫ r)) (scalarGraph_eq_precompose b c f q r h)).hom ≫
        (pulledGraphSheafIsoOfEq c (NaiveOrthogonal.globalRing Y) (coordinates (f ≫ r)) Y.left.toSpecΓ
          d (coordinates (f ≫ v)) (scalarGraph_eq_precompose c d f r v h')).hom :=
  wholeTestChange_composition (Scheme.Modules.pullback f.left) _ _ _ _ _ _ _
    (graphSheafIsoOfEq_testChange_hom b c f q r h)
    (graphSheafIsoOfEq_testChange_hom c d f r v h')

section NativeOverlap
variable (b₀ c₀ : Basis (I ⊕ J) k V) (X₀ : Over (NaiveOrthogonal.Base (A := k)))
  (z₀ : X₀ ⟶ overlapObject (basisMatrix b₀ c₀))

/-- The OLD whole equal-family Iso on an OLD basis overlap. -/
def overlapGraphSheafIso :
    pulledGraphSheaf (I := I) (NaiveOrthogonal.globalRing X₀) X₀.left.toSpecΓ ≅
      pulledGraphSheaf (I := I) (NaiveOrthogonal.globalRing X₀) X₀.left.toSpecΓ :=
  pulledGraphSheafIsoOfEq b₀ (NaiveOrthogonal.globalRing X₀)
    (coordinates (z₀ ≫ overlapInclusion (basisMatrix b₀ c₀))) X₀.left.toSpecΓ
    c₀ (coordinates (z₀ ≫ overlapSender (basisMatrix b₀ c₀))) (overlap_family b₀ c₀ X₀ z₀)

/-- The forward overlap transition fixes the same ambient carrier inclusion. -/
theorem overlapGraphSheafIso_hom_inclusion :
    (overlapGraphSheafIso b₀ c₀ X₀ z₀).hom ≫
      pulledGraphSheafInclusion c₀ (NaiveOrthogonal.globalRing X₀)
        (coordinates (z₀ ≫ overlapSender (basisMatrix b₀ c₀))) X₀.left.toSpecΓ =
    pulledGraphSheafInclusion b₀ (NaiveOrthogonal.globalRing X₀)
      (coordinates (z₀ ≫ overlapInclusion (basisMatrix b₀ c₀))) X₀.left.toSpecΓ :=
  pulledGraphSheafIsoOfEq_hom_inclusion _ _ _ _ _ _ (overlap_family b₀ c₀ X₀ z₀)

/-- The inverse overlap transition has its whole carrier triangle. -/
theorem overlapGraphSheafIso_inv_inclusion :
    (overlapGraphSheafIso b₀ c₀ X₀ z₀).inv ≫
      pulledGraphSheafInclusion b₀ (NaiveOrthogonal.globalRing X₀)
        (coordinates (z₀ ≫ overlapInclusion (basisMatrix b₀ c₀))) X₀.left.toSpecΓ =
    pulledGraphSheafInclusion c₀ (NaiveOrthogonal.globalRing X₀)
      (coordinates (z₀ ≫ overlapSender (basisMatrix b₀ c₀))) X₀.left.toSpecΓ :=
  pulledGraphSheafIsoOfEq_inv_inclusion _ _ _ _ _ _ (overlap_family b₀ c₀ X₀ z₀)

/-- Overlap transitions commute with same test-change Isos. -/
theorem overlapGraphSheafIso_testChange {Y₀ : Over (NaiveOrthogonal.Base (A := k))} (f₀ : Y₀ ⟶ X₀) :
    (Scheme.Modules.pullback f₀.left).mapIso (overlapGraphSheafIso b₀ c₀ X₀ z₀) ≪≫
        canonicalGraphSheafTestChangeIso (I := I) f₀ =
      canonicalGraphSheafTestChangeIso (I := I) f₀ ≪≫ overlapGraphSheafIso b₀ c₀ Y₀ (f₀ ≫ z₀) := by
  simpa only [overlapGraphSheafIso, Category.assoc] using
    graphSheafIsoOfEq_testChange b₀ c₀ f₀
      (z₀ ≫ overlapInclusion (basisMatrix b₀ c₀)) (z₀ ≫ overlapSender (basisMatrix b₀ c₀))
      (overlap_family b₀ c₀ X₀ z₀)

/-- On the self-overlap, the whole transition Iso is the identity. -/
theorem overlapGraphSheafIso_self (z : X₀ ⟶ overlapObject (basisMatrix b₀ b₀)) :
    overlapGraphSheafIso b₀ b₀ X₀ z = Iso.refl _ := by
  apply Iso.ext
  letI := pulledGraphSheafInclusion_mono b₀ (NaiveOrthogonal.globalRing X₀)
    (coordinates (z ≫ overlapInclusion (basisMatrix b₀ b₀))) X₀.left.toSpecΓ
  apply (cancel_mono (pulledGraphSheafInclusion b₀ (NaiveOrthogonal.globalRing X₀)
    (coordinates (z ≫ overlapInclusion (basisMatrix b₀ b₀))) X₀.left.toSpecΓ)).mp
  simpa only [basisSelfOverlap_sender, Iso.refl_hom, Category.id_comp] using
    overlapGraphSheafIso_hom_inclusion b₀ b₀ X₀ z

/-- OLD triple composition gives the whole sheaf transition cocycle on every Scheme. -/
theorem overlapGraphSheafIso_cocycle (d₀ : Basis (I ⊕ J) k V)
    (z : X₀ ⟶ basisTripleObject b₀ c₀ d₀) :
    overlapGraphSheafIso b₀ c₀ X₀ (z ≫ pullback.fst _ _) ≪≫
        overlapGraphSheafIso c₀ d₀ X₀ (z ≫ pullback.snd _ _) =
      overlapGraphSheafIso b₀ d₀ X₀ (z ≫ basisTripleComposition b₀ c₀ d₀) := by
  have hm : (z ≫ pullback.fst _ _) ≫ overlapSender (basisMatrix b₀ c₀) =
      (z ≫ pullback.snd _ _) ≫ overlapInclusion (basisMatrix c₀ d₀) := by
    simpa only [Category.assoc] using congrArg (fun p => z ≫ p)
      (pullback.condition (f := overlapSender (basisMatrix b₀ c₀)) (g := overlapInclusion (basisMatrix c₀ d₀)))
  have hs : (z ≫ basisTripleComposition b₀ c₀ d₀) ≫ overlapInclusion (basisMatrix b₀ d₀) =
      (z ≫ pullback.fst _ _) ≫ overlapInclusion (basisMatrix b₀ c₀) := by
    simpa only [Category.assoc] using congrArg (fun p => z ≫ p) (basisTripleComposition_source b₀ c₀ d₀)
  have ht : (z ≫ basisTripleComposition b₀ c₀ d₀) ≫ overlapSender (basisMatrix b₀ d₀) =
      (z ≫ pullback.snd _ _) ≫ overlapSender (basisMatrix c₀ d₀) := by
    simpa only [Category.assoc] using congrArg (fun p => z ≫ p) (basisTripleComposition_target b₀ c₀ d₀)
  have hbc := overlapGraphSheafIso_hom_inclusion b₀ c₀ X₀ (z ≫ pullback.fst _ _)
  have hcd := overlapGraphSheafIso_hom_inclusion c₀ d₀ X₀ (z ≫ pullback.snd _ _)
  have hbd := overlapGraphSheafIso_hom_inclusion b₀ d₀ X₀ (z ≫ basisTripleComposition b₀ c₀ d₀)
  rw [hm] at hbc
  rw [hs, ht] at hbd
  letI := pulledGraphSheafInclusion_mono d₀ (NaiveOrthogonal.globalRing X₀)
    (coordinates ((z ≫ pullback.snd _ _) ≫ overlapSender (basisMatrix c₀ d₀))) X₀.left.toSpecΓ
  apply Iso.ext
  exact incidenceCompositionOfProjections _ _ _ _ _ _ hbc hcd hbd
end NativeOverlap

/-- Transport a whole subobject transition through source and ambient Isos. -/
theorem wholeSubobjectIso_transport {C : Type*} [Category C]
    {P₀ Q₀ E₀ F₀ P Q E : C} (g : P₀ ≅ P) (v : Q₀ ≅ Q) (e : P ≅ Q)
    (a : E₀ ≅ E) (b : F₀ ≅ E) (i₀ : P₀ ⟶ E₀) (j₀ : Q₀ ⟶ F₀)
    (i : P ⟶ E) (j : Q ⟶ E)
    (hi : i₀ ≫ a.hom = g.hom ≫ i) (hj : j₀ ≫ b.hom = v.hom ≫ j)
    (he : e.hom ≫ j = i) :
    i₀ ≫ (a ≪≫ b.symm).hom = (g ≪≫ e ≪≫ v.symm).hom ≫ j₀ := by
  apply (cancel_mono b.hom).mp
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
  calc
    _ = i₀ ≫ a.hom := by simp only [Iso.inv_hom_id, Category.comp_id]
    _ = g.hom ≫ i := hi
    _ = g.hom ≫ e.hom ≫ j := by rw [he]
    _ = _ := by rw [hj]; simp only [Category.assoc, Iso.inv_hom_id_assoc]

section ChartPullback
variable (b₀ c₀ : Basis (I ⊕ J) k V)

/-- The OLD universal chart source as a sheaf on that chart Scheme. -/
abbrev chartGraphSheaf := pulledGraphSheaf (I := I)
  (NaiveOrthogonal.globalRing (object k I J)) (object k I J).left.toSpecΓ

/-- The same universal chart tensor carrier, as a sheaf. -/
abbrev chartCarrierSheaf :=
  letI : Algebra k (NaiveOrthogonal.globalRing (object k I J)) := NaiveOrthogonal.globalAlgebra (A := k) (object k I J)
  pulledCarrierSheaf (k := k) (V := V)
    (NaiveOrthogonal.globalRing (object k I J)) (object k I J).left.toSpecΓ

def chartGraphSheafInclusion (b₀ : Basis (I ⊕ J) k V) : chartGraphSheaf (k := k) (I := I) (J := J) ⟶
    chartCarrierSheaf (k := k) (V := V) (I := I) (J := J) :=
  @pulledGraphSheafInclusion k V inferInstance inferInstance inferInstance I J inferInstance inferInstance
    b₀ (NaiveOrthogonal.globalRing (object k I J)) inferInstance
      (NaiveOrthogonal.globalAlgebra (A := k) (object k I J))
      (coordinates (𝟙 (object k I J))) (object k I J).left (object k I J).left.toSpecΓ

/-- Sheaves pulled from both old charts to the old overlap are Iso. -/
def chartOverlapGraphSheafIso :
    (Scheme.Modules.pullback (overlapInclusion (basisMatrix b₀ c₀)).left).obj
        (chartGraphSheaf (k := k) (I := I) (J := J)) ≅
      (Scheme.Modules.pullback (overlapSender (basisMatrix b₀ c₀)).left).obj
        (chartGraphSheaf (k := k) (I := I) (J := J)) :=
  canonicalGraphSheafTestChangeIso (overlapInclusion (basisMatrix b₀ c₀)) ≪≫
    overlapGraphSheafIso b₀ c₀ (overlapObject (basisMatrix b₀ c₀)) (𝟙 _) ≪≫
      (canonicalGraphSheafTestChangeIso (overlapSender (basisMatrix b₀ c₀))).symm

/-- The ambient comparison uses the same whole carrier on the overlap. -/
def chartOverlapCarrierSheafIso :
    (Scheme.Modules.pullback (overlapInclusion (basisMatrix b₀ c₀)).left).obj
        (chartCarrierSheaf (k := k) (V := V) (I := I) (J := J)) ≅
      (Scheme.Modules.pullback (overlapSender (basisMatrix b₀ c₀)).left).obj
        (chartCarrierSheaf (k := k) (V := V) (I := I) (J := J)) :=
  canonicalCarrierSheafTestChangeIso (V := V) (overlapInclusion (basisMatrix b₀ c₀)) ≪≫
    (canonicalCarrierSheafTestChangeIso (V := V) (overlapSender (basisMatrix b₀ c₀))).symm

/-- The whole forward chart-pullback transition has the exact carrier triangle. -/
theorem chartOverlapGraphSheafIso_hom_inclusion :
    (Scheme.Modules.pullback (overlapInclusion (basisMatrix b₀ c₀)).left).map (chartGraphSheafInclusion b₀) ≫
        (chartOverlapCarrierSheafIso b₀ c₀).hom =
      (chartOverlapGraphSheafIso b₀ c₀).hom ≫
        (Scheme.Modules.pullback (overlapSender (basisMatrix b₀ c₀)).left).map (chartGraphSheafInclusion c₀) := by
  have hi := canonicalGraphSheafTestChange_inclusion (overlapInclusion (basisMatrix b₀ c₀)) b₀ (𝟙 _)
  have hj := canonicalGraphSheafTestChange_inclusion (overlapSender (basisMatrix b₀ c₀)) c₀ (𝟙 _)
  have he := overlapGraphSheafIso_hom_inclusion b₀ c₀ (overlapObject (basisMatrix b₀ c₀)) (𝟙 _)
  simp only [Category.comp_id] at hi hj
  simp only [Category.id_comp] at he
  exact wholeSubobjectIso_transport _ _ _ _ _ _ _ _ _ hi hj he

/-- The inverse chart-pullback transition has its whole carrier triangle. -/
theorem chartOverlapGraphSheafIso_inv_inclusion :
    (Scheme.Modules.pullback (overlapSender (basisMatrix b₀ c₀)).left).map (chartGraphSheafInclusion c₀) ≫
        (chartOverlapCarrierSheafIso b₀ c₀).inv =
      (chartOverlapGraphSheafIso b₀ c₀).inv ≫
        (Scheme.Modules.pullback (overlapInclusion (basisMatrix b₀ c₀)).left).map (chartGraphSheafInclusion b₀) := by
  have hi := canonicalGraphSheafTestChange_inclusion (overlapInclusion (basisMatrix b₀ c₀)) b₀ (𝟙 _)
  have hj := canonicalGraphSheafTestChange_inclusion (overlapSender (basisMatrix b₀ c₀)) c₀ (𝟙 _)
  have he := overlapGraphSheafIso_inv_inclusion b₀ c₀ (overlapObject (basisMatrix b₀ c₀)) (𝟙 _)
  simp only [Category.comp_id] at hi hj
  simp only [Category.id_comp] at he
  simpa only [chartGraphSheafInclusion, chartGraphSheaf, chartCarrierSheaf,
    chartOverlapGraphSheafIso, chartOverlapCarrierSheafIso, Iso.trans_inv, Iso.symm_hom,
    Iso.symm_inv, Iso.trans_hom, Category.assoc] using
      wholeSubobjectIso_transport _ _ (overlapGraphSheafIso b₀ c₀ (overlapObject (basisMatrix b₀ c₀)) (𝟙 _)).symm
        _ _ _ _ _ _ hj hi he
end ChartPullback

end LocalDensityMass.SubspaceGraphChart
