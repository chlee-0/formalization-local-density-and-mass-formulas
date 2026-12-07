import LocalDensityMass.Foundations.FlagVarieties.SchubertCells.FlagSchubertPointCover

/-! Whole union restriction off the entire preceding union.
No ideal is radicalized. This identifies receiver restrictions, not yet the cells. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module TensorProduct
open MonoidalCategory CartesianMonoidalCategory Topology TopologicalSpace
open scoped BigOperators TensorProduct
universe u
namespace LocalDensityMass.WholeClosedUnion

/-- OPEN pullback retains the whole intersection of ideal sheaves. -/
theorem comap_inf_open {X Y : Scheme.{u}} (I J : Y.IdealSheafData)
    (f : X ⟶ Y) [IsOpenImmersion f] : (I ⊓ J).comap f = I.comap f ⊓ J.comap f := by
  apply Scheme.IdealSheafData.ext
  funext U
  let V : Y.affineOpens := ⟨f ''ᵁ U, (show IsAffineOpen (U : X.Opens) from U.2).image_of_isOpenImmersion f⟩
  let φ := (f.appIso (U : X.Opens)).inv.hom
  have hi : (I.comap f).ideal U = (I.ideal V).comap φ :=
    Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion I f U
  have hj : (J.comap f).ideal U = (J.ideal V).comap φ :=
    Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion J f U
  have hij : ((I ⊓ J).comap f).ideal U = (I.ideal V ⊓ J.ideal V).comap φ :=
    Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion (I ⊓ J) f U
  have he : (I.ideal V ⊓ J.ideal V).comap φ = (I.ideal V).comap φ ⊓ (J.ideal V).comap φ := Ideal.comap_inf φ _ _
  exact hij.trans (he.trans (congrArg₂ (· ⊓ ·) hi.symm hj.symm))

/-- Avoiding whole ideal support makes its pullback the UNIT ideal, without reducedness. -/
theorem comap_top_of_disjoint {X Y : Scheme.{u}} (J : Y.IdealSheafData) (f : X ⟶ Y)
    (h : Disjoint (Set.range f) (J.support : Set Y)) : J.comap f = ⊤ := by
  apply (Scheme.IdealSheafData.support_eq_bot_iff _).mp
  rw [Scheme.IdealSheafData.support_comap]
  ext x
  change (f x ∈ J.support) ↔ False
  exact ⟨fun hx => Set.disjoint_left.mp h ⟨x,rfl⟩ hx,False.elim⟩

/-- On the same open complement, annihilating the whole union ideal is exactly annihilating I. -/
theorem inf_le_ker_comp_iff {X Y T : Scheme.{u}} (I J : Y.IdealSheafData)
    (u : X ⟶ Y) [IsOpenImmersion u] (h : Disjoint (Set.range u) (J.support : Set Y))
    (f : T ⟶ X) : (I ⊓ J) ≤ (f ≫ u).ker ↔ I ≤ (f ≫ u).ker := by
  rw [Scheme.Hom.ker_comp,Scheme.IdealSheafData.le_map_iff_comap_le,
    Scheme.IdealSheafData.le_map_iff_comap_le,comap_inf_open,
    comap_top_of_disjoint J u h,inf_top_eq]

/-- Every scheme test of a closed immersion lifts uniquely iff it kills the entire kernel. -/
theorem closed_over_lift_iff {B : Scheme.{u}} {X Y Z : Over B} (i : Y ⟶ Z)
    [IsClosedImmersion i.left] (f : X ⟶ Z) :
    (∃! g : X ⟶ Y, g ≫ i = f) ↔ i.left.ker ≤ f.left.ker := by
  have : Mono i := Over.mono_of_mono_left _
  constructor
  · rintro ⟨g,hg,_⟩
    have he : g.left ≫ i.left = f.left := congrArg (fun v => v.left) hg
    exact he ▸ Scheme.Hom.le_ker_comp g.left i.left
  · intro h
    let g : X ⟶ Y := Over.homMk (IsClosedImmersion.lift i.left f.left h) (by
      rw [← i.w,← Category.assoc,IsClosedImmersion.lift_fac]
      exact f.w)
    have hg : g ≫ i = f := Over.OverMorphism.ext (IsClosedImmersion.lift_fac _ _ _)
    exact ⟨g,hg,fun t ht => (cancel_mono i).mp (ht.trans hg.symm)⟩
end LocalDensityMass.WholeClosedUnion

namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
attribute [local instance] graphChartCentralQGroup graphChartCentralQAffine graphChartCentralQFT
variable (K : Type u) [Field K] [Algebra κ K] [IsAlgClosed K]
attribute [local instance] graphChartFieldQGroup graphChartFieldQAffine graphChartFieldQFT
open SubspaceGraphChart SchubertChartIndex
variable (s : List (Submodule K (L.quotientFieldBorelLineIndex D m hm K → K)))
  {N : ℕ} (e : Basis (Fin N) K (L.quotientFieldBorelLineIndex D m hm K → K))

variable (E : Finset (Equiv.Perm (Fin N))) (w : Equiv.Perm (Fin N))
local notation "ri" => (fun v : Equiv.Perm (Fin N) => L.quotientFieldFlagSchubertInclusion D m hm K s (prefixReferences e)
  (fun ia => finrank K (s.get (Prod.fst ia))-SchubertPivot.rankCount v (Fin.val (Prod.snd ia)) (finrank K (s.get (Prod.fst ia)))+1))
local notation "recv" => (fun v : Equiv.Perm (Fin N) => L.quotientFieldFlagSchubertReceiver D m hm K s (prefixReferences e)
  (fun ia => finrank K (s.get (Prod.fst ia))-SchubertPivot.rankCount v (Fin.val (Prod.snd ia)) (finrank K (s.get (Prod.fst ia)))+1))
local notation "ui" => L.quotientFieldSchubertUnionInclusion D m hm K s e
local notation "uid" => L.quotientFieldSchubertUnionIdeal D m hm K s e

/-- The open complement of the entire preceding whole union in same Z. -/
def quotientFieldSchubertUnionComplementOpen : (L.quotientFieldFiniteFlagSpace D m hm K s).left.Opens :=
  ⟨((uid E).support : Set _)ᶜ,(uid E).support.isClosed.isOpen_compl⟩

/-- The same open complement as a Scheme over the base-field base. -/
def quotientFieldSchubertUnionComplement : Over (NaiveOrthogonal.Base (A := K)) :=
  Over.mk ((L.quotientFieldSchubertUnionComplementOpen D m hm K s e E).ι ≫
    (L.quotientFieldFiniteFlagSpace D m hm K s).hom)

def quotientFieldSchubertUnionComplementInclusion :
    L.quotientFieldSchubertUnionComplement D m hm K s e E ⟶
      L.quotientFieldFiniteFlagSpace D m hm K s :=
  Over.homMk (L.quotientFieldSchubertUnionComplementOpen D m hm K s e E).ι rfl

local notation "outside" => L.quotientFieldSchubertUnionComplementInclusion D m hm K s e E

theorem quotientFieldSchubertUnionComplementInclusion_open : IsOpenImmersion (outside).left := by
  change IsOpenImmersion (L.quotientFieldSchubertUnionComplementOpen D m hm K s e E).ι
  infer_instance

/-- The complement misses the whole preceding union support. -/
theorem quotientFieldSchubertUnionComplement_disjoint :
    Disjoint (Set.range (outside).left) ((uid E).support : Set _) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨y,rfl⟩ hx
  exact y.property hx

/-- The entire old union ideal becomes the UNIT ideal on its complement. -/
theorem quotientFieldSchubertUnionComplement_ideal_top : (uid E).comap (outside).left = ⊤ :=
  WholeClosedUnion.comap_top_of_disjoint _ _
    (L.quotientFieldSchubertUnionComplement_disjoint D m hm K s e E)

/-- On the complement, the added union has EXACTLY the next receiver's whole ideal. -/
theorem quotientFieldSchubertUnion_open_ideal :
    (uid (Insert.insert w E)).comap (outside).left = (ri w).left.ker.comap (outside).left := by
  have := L.quotientFieldSchubertUnionComplementInclusion_open D m hm K s e E
  rw [L.quotientFieldSchubertUnionIdeal_insert,WholeClosedUnion.comap_inf_open,
    L.quotientFieldSchubertUnionComplement_ideal_top,inf_top_eq]

/-- Every Scheme test on this same open has equivalent UNIQUE whole union and receiver lifts. -/
theorem quotientFieldSchubertUnion_open_lift_iff
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (x : X ⟶ L.quotientFieldSchubertUnionComplement D m hm K s e E) :
    (∃! z : X ⟶ L.quotientFieldSchubertUnion D m hm K s e (Insert.insert w E),
      z ≫ ui (Insert.insert w E) = x ≫ outside) ↔
    (∃! z : X ⟶ recv w, z ≫ ri w = x ≫ outside) := by
  have := L.quotientFieldSchubertUnionComplementInclusion_open D m hm K s e E
  have := L.quotientFieldFlagSchubertInclusion_closed D m hm K s (prefixReferences e)
    (fun ia => finrank K (s.get ia.1)-SchubertPivot.rankCount w ia.2.val (finrank K (s.get ia.1))+1)
  rw [L.quotientFieldSchubertUnion_lift_iff,WholeClosedUnion.closed_over_lift_iff,
    L.quotientFieldSchubertUnionIdeal_insert]
  exact WholeClosedUnion.inf_le_ker_comp_iff _ _ (outside).left
    (L.quotientFieldSchubertUnionComplement_disjoint D m hm K s e E) x.left

/-- The added-union restriction on the complement of the entire preceding union. -/
def quotientFieldSchubertUnionOpenRestriction := pullback (ui (Insert.insert w E)) outside

/-- The same open restricts the next rank receiver. -/
def quotientFieldSchubertReceiverOpenRestriction := pullback (ri w) outside

local notation "V" => L.quotientFieldSchubertUnionOpenRestriction D m hm K s e E w
local notation "W" => L.quotientFieldSchubertReceiverOpenRestriction D m hm K s e E w

/-- The whole union restriction has its exact receiver factor internally. -/
def quotientFieldSchubertUnionOpenToReceiver : V ⟶ W := by
  have := L.quotientFieldSchubertUnionInclusion_closed D m hm K s e (Insert.insert w E)
  have : Mono (ui (Insert.insert w E)) := Over.mono_of_mono_left _
  have h : ∃! z : V ⟶ L.quotientFieldSchubertUnion D m hm K s e (Insert.insert w E),
      z ≫ ui (Insert.insert w E) = pullback.snd (ui (Insert.insert w E)) outside ≫ outside :=
    ⟨pullback.fst _ _,pullback.condition,fun z hz => (cancel_mono (ui (Insert.insert w E))).mp (hz.trans pullback.condition.symm)⟩
  let hr := (L.quotientFieldSchubertUnion_open_lift_iff D m hm K s e E w V (pullback.snd _ _)).mp h
  exact pullback.lift hr.choose (pullback.snd _ _) hr.choose_spec.1

/-- The regular map retains its exact open projection. -/
theorem quotientFieldSchubertUnionOpenToReceiver_snd :
    L.quotientFieldSchubertUnionOpenToReceiver D m hm K s e E w ≫ pullback.snd (ri w) outside =
      pullback.snd (ui (Insert.insert w E)) outside := by
  unfold quotientFieldSchubertUnionOpenToReceiver
  exact pullback.lift_snd _ _ _

/-- The receiver restriction has its exact whole union factor internally. -/
def quotientFieldSchubertReceiverOpenToUnion : W ⟶ V := by
  have := L.quotientFieldFlagSchubertInclusion_closed D m hm K s (prefixReferences e)
    (fun ia => finrank K (s.get ia.1)-SchubertPivot.rankCount w ia.2.val (finrank K (s.get ia.1))+1)
  have : Mono (ri w) := Over.mono_of_mono_left _
  have h : ∃! z : W ⟶ recv w, z ≫ ri w = pullback.snd (ri w) outside ≫ outside :=
    ⟨pullback.fst _ _,pullback.condition,fun z hz => (cancel_mono (ri w)).mp (hz.trans pullback.condition.symm)⟩
  let hr := (L.quotientFieldSchubertUnion_open_lift_iff D m hm K s e E w W (pullback.snd _ _)).mpr h
  exact pullback.lift hr.choose (pullback.snd _ _) hr.choose_spec.1

/-- The reverse map retains the same open projection. -/
theorem quotientFieldSchubertReceiverOpenToUnion_snd :
    L.quotientFieldSchubertReceiverOpenToUnion D m hm K s e E w ≫ pullback.snd (ui (Insert.insert w E)) outside =
      pullback.snd (ri w) outside := by
  unfold quotientFieldSchubertReceiverOpenToUnion
  exact pullback.lift_snd _ _ _

/-- Both whole inverse equations follow from the same open projections. -/
theorem quotientFieldSchubertUnionOpenRestriction_inverse :
    L.quotientFieldSchubertUnionOpenToReceiver D m hm K s e E w ≫
      L.quotientFieldSchubertReceiverOpenToUnion D m hm K s e E w = 𝟙 V ∧
    L.quotientFieldSchubertReceiverOpenToUnion D m hm K s e E w ≫
      L.quotientFieldSchubertUnionOpenToReceiver D m hm K s e E w = 𝟙 W := by
  have := L.quotientFieldSchubertUnionInclusion_closed D m hm K s e (Insert.insert w E)
  have : Mono (ui (Insert.insert w E)) := Over.mono_of_mono_left _
  have := L.quotientFieldFlagSchubertInclusion_closed D m hm K s (prefixReferences e)
    (fun ia => finrank K (s.get ia.1)-SchubertPivot.rankCount w ia.2.val (finrank K (s.get ia.1))+1)
  have : Mono (ri w) := Over.mono_of_mono_left _
  let f : V ⟶ W := L.quotientFieldSchubertUnionOpenToReceiver D m hm K s e E w
  let g : W ⟶ V := L.quotientFieldSchubertReceiverOpenToUnion D m hm K s e E w
  let pv : V ⟶ L.quotientFieldSchubertUnionComplement D m hm K s e E := pullback.snd _ _
  let pw : W ⟶ L.quotientFieldSchubertUnionComplement D m hm K s e E := pullback.snd _ _
  have hf : f ≫ pw = pv := L.quotientFieldSchubertUnionOpenToReceiver_snd D m hm K s e E w
  have hg : g ≫ pv = pw := L.quotientFieldSchubertReceiverOpenToUnion_snd D m hm K s e E w
  have : Mono pv := (inferInstance : Mono (pullback.snd (ui (Insert.insert w E)) outside))
  have : Mono pw := (inferInstance : Mono (pullback.snd (ri w) outside))
  constructor
  · change f ≫ g = 𝟙 V
    apply (cancel_mono pv).mp
    rw [Category.assoc,hg,hf,Category.id_comp]
  · change g ≫ f = 𝟙 W
    apply (cancel_mono pw).mp
    rw [Category.assoc,hf,hg,Category.id_comp]

/-- Whole union restriction and same receiver restriction are natively isomorphic. -/
def quotientFieldSchubertUnionOpenRestrictionIso : V ≅ W where
  hom := L.quotientFieldSchubertUnionOpenToReceiver D m hm K s e E w
  inv := L.quotientFieldSchubertReceiverOpenToUnion D m hm K s e E w
  hom_inv_id := (L.quotientFieldSchubertUnionOpenRestriction_inverse D m hm K s e E w).1
  inv_hom_id := (L.quotientFieldSchubertUnionOpenRestriction_inverse D m hm K s e E w).2

/-- Both Iso maps retain the same open projection and Z triangle. -/
theorem quotientFieldSchubertUnionOpenRestrictionIso_triangles :
    (L.quotientFieldSchubertUnionOpenRestrictionIso D m hm K s e E w).hom ≫
      pullback.snd (ri w) outside = pullback.snd (ui (Insert.insert w E)) outside ∧
    (L.quotientFieldSchubertUnionOpenRestrictionIso D m hm K s e E w).inv ≫
      pullback.snd (ui (Insert.insert w E)) outside = pullback.snd (ri w) outside ∧
    (L.quotientFieldSchubertUnionOpenRestrictionIso D m hm K s e E w).hom ≫
      (pullback.fst (ri w) outside ≫ ri w) = pullback.fst (ui (Insert.insert w E)) outside ≫ ui (Insert.insert w E) ∧
    (L.quotientFieldSchubertUnionOpenRestrictionIso D m hm K s e E w).inv ≫
      (pullback.fst (ui (Insert.insert w E)) outside ≫ ui (Insert.insert w E)) = pullback.fst (ri w) outside ≫ ri w := by
  let i : V ≅ W := L.quotientFieldSchubertUnionOpenRestrictionIso D m hm K s e E w
  let pv : V ⟶ L.quotientFieldSchubertUnionComplement D m hm K s e E := pullback.snd _ _
  let pw : W ⟶ L.quotientFieldSchubertUnionComplement D m hm K s e E := pullback.snd _ _
  let av : V ⟶ L.quotientFieldFiniteFlagSpace D m hm K s := pullback.fst _ _ ≫ ui (Insert.insert w E)
  let aw : W ⟶ L.quotientFieldFiniteFlagSpace D m hm K s := pullback.fst _ _ ≫ ri w
  have hV : av = pv ≫ outside := pullback.condition
  have hW : aw = pw ≫ outside := pullback.condition
  have hf : i.hom ≫ pw = pv := L.quotientFieldSchubertUnionOpenToReceiver_snd D m hm K s e E w
  have hg : i.inv ≫ pv = pw := L.quotientFieldSchubertReceiverOpenToUnion_snd D m hm K s e E w
  refine ⟨hf,hg,?_,?_⟩
  · change i.hom ≫ aw = av
    exact (congrArg (fun v => i.hom ≫ v) hW).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (fun v => v ≫ outside) hf).trans hV.symm))
  · change i.inv ≫ av = aw
    exact (congrArg (fun v => i.inv ≫ v) hV).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (fun v => v ≫ outside) hg).trans hW.symm))

/-- Every Scheme test retains both whole inverse equations for these regular maps. -/
theorem quotientFieldSchubertUnionOpenRestrictionIso_test
    (X : Over (NaiveOrthogonal.Base (A := K))) (f : X ⟶ V) (g : X ⟶ W) :
    (f ≫ (L.quotientFieldSchubertUnionOpenRestrictionIso D m hm K s e E w).hom) ≫
      (L.quotientFieldSchubertUnionOpenRestrictionIso D m hm K s e E w).inv = f ∧
    (g ≫ (L.quotientFieldSchubertUnionOpenRestrictionIso D m hm K s e E w).inv) ≫
      (L.quotientFieldSchubertUnionOpenRestrictionIso D m hm K s e E w).hom = g := by
  let i : V ≅ W := L.quotientFieldSchubertUnionOpenRestrictionIso D m hm K s e E w
  constructor
  · exact (Category.assoc f i.hom i.inv).trans ((congrArg (fun v => f ≫ v) i.hom_inv_id).trans (Category.comp_id f))
  · exact (Category.assoc g i.inv i.hom).trans ((congrArg (fun v => g ≫ v) i.inv_hom_id).trans (Category.comp_id g))

/-- The finite initial successor retains exactly the next OLD receiver ideal on this same open. -/
theorem quotientFieldSchubertInitialUnion_open_ideal
    (k : ℕ) (hk : k < Fintype.card (Equiv.Perm (Fin N))) :
    (uid (SchubertPivot.rankInitialLabels (k+1))).comap
      (L.quotientFieldSchubertUnionComplementInclusion D m hm K s e (SchubertPivot.rankInitialLabels k)).left =
    (ri (SchubertPivot.rankEnumeration ⟨k,hk⟩)).left.ker.comap
      (L.quotientFieldSchubertUnionComplementInclusion D m hm K s e (SchubertPivot.rankInitialLabels k)).left := by
  rw [SchubertPivot.rankInitialLabels_succ k hk]
  exact L.quotientFieldSchubertUnion_open_ideal D m hm K s e _ _

/-- The initial successor restriction has an Iso with the same next receiver restriction. -/
theorem quotientFieldSchubertInitialUnion_open_iso
    (k : ℕ) (hk : k < Fintype.card (Equiv.Perm (Fin N))) :
    ∃ i : pullback (ui (SchubertPivot.rankInitialLabels (k+1)))
        (L.quotientFieldSchubertUnionComplementInclusion D m hm K s e (SchubertPivot.rankInitialLabels k)) ≅
      L.quotientFieldSchubertReceiverOpenRestriction D m hm K s e (SchubertPivot.rankInitialLabels k)
        (SchubertPivot.rankEnumeration ⟨k,hk⟩),
      i.hom ≫ pullback.snd _ _ = pullback.snd _ _ ∧ i.inv ≫ pullback.snd _ _ = pullback.snd _ _ := by
  rw [SchubertPivot.rankInitialLabels_succ k hk]
  exact ⟨L.quotientFieldSchubertUnionOpenRestrictionIso D m hm K s e _ _,
    (L.quotientFieldSchubertUnionOpenRestrictionIso_triangles D m hm K s e _ _).1,
    (L.quotientFieldSchubertUnionOpenRestrictionIso_triangles D m hm K s e _ _).2.1⟩

/-- Same chosen Borel supplies its reference basis and every prefix membership internally.
No order, completeness, reducedness or whole-restriction certificate is supplied. -/
theorem quotientFieldBorelSchubertUnion_open_restrictions :
    ∃ N : ℕ, ∃ e : Basis (Fin N) K (L.quotientFieldBorelLineIndex D m hm K → K),
      (∀ a : Fin (N+1), SchubertPrefix.space e a.val ∈ L.quotientFieldBorelChevalleyFlag D m hm K) ∧
      ∀ (E : Finset (Equiv.Perm (Fin N))) (w : Equiv.Perm (Fin N)),
        ∃ i : L.quotientFieldSchubertUnionOpenRestriction D m hm K
            (L.quotientFieldBorelChevalleyFlag D m hm K) e E w ≅
          L.quotientFieldSchubertReceiverOpenRestriction D m hm K
            (L.quotientFieldBorelChevalleyFlag D m hm K) e E w,
          i.hom ≫ pullback.snd _ _ = pullback.snd _ _ ∧ i.inv ≫ pullback.snd _ _ = pullback.snd _ _ := by
  obtain ⟨N,e,he⟩ := L.quotientFieldBorelSchubertPrefix_basis D m hm K
  exact ⟨N,e,he,fun E w => ⟨L.quotientFieldSchubertUnionOpenRestrictionIso D m hm K _ e E w,
    (L.quotientFieldSchubertUnionOpenRestrictionIso_triangles D m hm K _ e E w).1,
    (L.quotientFieldSchubertUnionOpenRestrictionIso_triangles D m hm K _ e E w).2.1⟩⟩
end LocalDensityMass.BasedLattice
