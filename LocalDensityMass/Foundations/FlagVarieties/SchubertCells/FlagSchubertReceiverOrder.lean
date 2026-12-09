import LocalDensityMass.Foundations.FlagVarieties.SchubertCells.FlagSchubertOpenRestriction
import LocalDensityMass.Foundations.FlagVarieties.SchubertCells.FlagSchubertExtreme
import LocalDensityMass.Foundations.FlagVarieties.SchubertCells.FlagSchubertPointCover

/-! Exact all-point receiver order and successor open strata in same Z. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module TensorProduct
open MonoidalCategory CartesianMonoidalCategory Topology TopologicalSpace
open scoped BigOperators TensorProduct
universe u
namespace LocalDensityMass.OpenStratum
variable {B : Scheme.{u}} {X Y Z : Over B}

/-- The pullback has the exact inverse image of the second map's entire range. -/
theorem pullback_fst_range (f : X ⟶ Z) (g : Y ⟶ Z) :
    Set.range (pullback.fst f g).left = f.left ⁻¹' Set.range g.left := by
  let h := (IsPullback.of_hasPullback f g).map (Over.forget B)
  ext x
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨(pullback.snd f g).left z,
      (congrArg (fun t => t.left z) (pullback.condition (f := f) (g := g))).symm⟩
  · rintro ⟨y,hy⟩
    obtain ⟨z,hz,_⟩ := Scheme.exists_preimage_of_isPullback h x y hy.symm
    exact ⟨z,hz⟩

/-- Equal images of two open immersions give a whole Iso over same base. -/
def isoOfRangeEq (f : X ⟶ Z) (g : Y ⟶ Z) [IsOpenImmersion f.left] [IsOpenImmersion g.left]
    (h : Set.range f.left = Set.range g.left) : X ≅ Y := by
  let i := IsOpenImmersion.isoOfRangeEq f.left g.left h
  refine {
    hom := Over.homMk i.hom ?_
    inv := Over.homMk i.inv ?_
    hom_inv_id := Over.OverMorphism.ext i.hom_inv_id
    inv_hom_id := Over.OverMorphism.ext i.inv_hom_id }
  · rw [← g.w,← Category.assoc,IsOpenImmersion.isoOfRangeEq_hom_fac]
    exact f.w
  · rw [← f.w,← Category.assoc,IsOpenImmersion.isoOfRangeEq_inv_fac]
    exact g.w

/-- Both factor triangles retain the open maps. -/
theorem isoOfRangeEq_triangles (f : X ⟶ Z) (g : Y ⟶ Z)
    [IsOpenImmersion f.left] [IsOpenImmersion g.left] (h : Set.range f.left = Set.range g.left) :
    (isoOfRangeEq f g h).hom ≫ g = f ∧ (isoOfRangeEq f g h).inv ≫ f = g := by
  exact ⟨Over.OverMorphism.ext (IsOpenImmersion.isoOfRangeEq_hom_fac f.left g.left h),
    Over.OverMorphism.ext (IsOpenImmersion.isoOfRangeEq_inv_fac f.left g.left h)⟩
end LocalDensityMass.OpenStratum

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


local notation "ri" => (fun v : Equiv.Perm (Fin N) => L.quotientFieldFlagSchubertInclusion D m hm K s (prefixReferences e)
  (fun ia => finrank K (s.get (Prod.fst ia))-SchubertPivot.rankCount v (Fin.val (Prod.snd ia)) (finrank K (s.get (Prod.fst ia)))+1))
local notation "recv" => (fun v : Equiv.Perm (Fin N) => L.quotientFieldFlagSchubertReceiver D m hm K s (prefixReferences e)
  (fun ia => finrank K (s.get (Prod.fst ia))-SchubertPivot.rankCount v (Fin.val (Prod.snd ia)) (finrank K (s.get (Prod.fst ia)))+1))
local notation "ui" => L.quotientFieldSchubertUnionInclusion D m hm K s e
local notation "uid" => L.quotientFieldSchubertUnionIdeal D m hm K s e


local notation "kTest" => NaiveOrthogonal.affineTest (A := K) K
local notation "SpecPoint" => 𝟙_ (Over (NaiveOrthogonal.Base (A := K)))
local notation "ci" => (fun v : Equiv.Perm (Fin N) => L.quotientFieldSchubertCellInclusion D m hm K e v s)

/-- Each whole closed receiver is locally of finite type internally. -/
theorem quotientFieldSchubertReceiver_locallyFiniteType (v : Equiv.Perm (Fin N)) :
    LocallyOfFiniteType (recv v).hom := by
  have := L.quotientFieldFlagSchubertInclusion_closed D m hm K s (prefixReferences e)
    (fun ia => finrank K (s.get ia.1)-SchubertPivot.rankCount v ia.2.val (finrank K (s.get ia.1))+1)
  have := L.quotientFieldFiniteFlag_locallyFiniteType D m hm K s
  rw [← Over.w (ri v)]
  infer_instance

/-- The entire receiver image is constructible in same Z. -/
theorem quotientFieldSchubertReceiver_image_constructible (v : Equiv.Perm (Fin N)) :
    IsConstructible (Set.range (ri v).left) := by
  have := L.quotientFieldFiniteFlag_noetherianSpace D m hm K s
  have := L.quotientFieldFlagSchubertInclusion_closed D m hm K s (prefixReferences e)
    (fun ia => finrank K (s.get ia.1)-SchubertPivot.rankCount v ia.2.val (finrank K (s.get ia.1))+1)
  simpa only [compl_compl] using ((NoetherianSpace.isCompact _).isConstructible
    (ri v).left.isClosedEmbedding.isClosed_range.isOpen_compl).compl

/-- The complement has exactly the complement of the entire union image. -/
theorem quotientFieldSchubertUnionComplement_range (E : Finset (Equiv.Perm (Fin N))) :
    Set.range (L.quotientFieldSchubertUnionComplementInclusion D m hm K s e E).left =
      (Set.range (ui E).left)ᶜ := by
  have hu : Set.range (ui E).left = ((uid E).support : Set _) := by
    change Set.range (uid E).subschemeι = _
    exact Scheme.IdealSheafData.range_subschemeι _
  rw [hu]
  change Set.range (L.quotientFieldSchubertUnionComplementOpen D m hm K s e E).ι = _
  exact Scheme.Opens.range_ι _

variable (hs : s.Pairwise (· ≤ ·))
  (hc : ∀ j : Fin N, ∃ t : Fin s.length, finrank K (s.get t) = j.val+1)

include hs hc

/-- CELL field points detect the receiver order. -/
theorem quotientFieldSchubertCell_field_receiver_iff (w v : Equiv.Perm (Fin N))
    (f : kTest ⟶ L.quotientFieldSchubertCellObject D m hm K e w s) :
    (∃! z : kTest ⟶ recv v, z ≫ ri v = f ≫ ci w) ↔ SchubertPivot.rankLE w v := by
  let i := L.quotientFieldSchubertQuotientCellIso D m hm K e w s hs hc
  have ht : i.hom ≫ ci w = L.quotientFieldSchubertQuotientFlag D m hm K e w s hs :=
    L.quotientFieldSchubertQuotientToCell_triangle D m hm K e w s hs
  have he : (f ≫ i.inv) ≫ L.quotientFieldSchubertQuotientFlag D m hm K e w s hs = f ≫ ci w := by
    rw [← ht,← Category.assoc,Category.assoc f i.inv i.hom,i.inv_hom_id,Category.comp_id]
  rw [← he]
  exact L.quotientFieldSchubertQuotientFlag_field_rankOrder_iff D m hm K e w s hs hc v (f ≫ i.inv)

/-- All underlying cell points have exactly the receiver order, including generic points. -/
theorem quotientFieldSchubertCell_receiver_inter (w v : Equiv.Perm (Fin N)) :
    Set.range (ci w).left ∩ Set.range (ri v).left =
      {x | x ∈ Set.range (ci w).left ∧ SchubertPivot.rankLE w v} := by
  classical
  have := L.quotientFieldFiniteFlag_jacobsonSpace D m hm K s
  have := L.quotientFieldFiniteFlag_locallyFiniteType D m hm K s
  have := L.quotientFieldSchubertCell_locallyFiniteType D m hm K e s w
  have := L.quotientFieldSchubertReceiver_locallyFiniteType D m hm K s e v
  have := L.quotientFieldSchubertCellInclusion_immersion D m hm K e w s
  have := L.quotientFieldFlagSchubertInclusion_closed D m hm K s (prefixReferences e)
    (fun ia => finrank K (s.get ia.1)-SchubertPivot.rankCount v ia.2.val (finrank K (s.get ia.1))+1)
  have hw := L.quotientFieldSchubertCell_image_constructible D m hm K e s w
  have hv := L.quotientFieldSchubertReceiver_image_constructible D m hm K s e v
  have hr : IsConstructible {x | x ∈ Set.range (ci w).left ∧ SchubertPivot.rankLE w v} := by
    by_cases h : SchubertPivot.rankLE w v
    · simpa only [h,and_true,Set.ofPred_mem_eq] using hw
    · simpa only [h,and_false,Set.ofPred_false] using (IsConstructible.empty : IsConstructible (∅ : Set (L.quotientFieldFiniteFlagSpace D m hm K s).left))
  apply ConstructibleImage.eq_of_closed _ _ (hw.inter hv) hr
  intro x hxc
  let i : kTest ≅ SpecPoint := ConnectedOpenGroupImage.baseIso (k := K)
  let p := i.hom ≫ (ClosedPoints.overEquiv
    (L.quotientFieldFiniteFlagSpace D m hm K s)).symm ⟨x,hxc⟩
  have hp : p.left (IsLocalRing.closedPoint K) = x := congrArg Subtype.val
    ((ClosedPoints.overEquiv (L.quotientFieldFiniteFlagSpace D m hm K s)).apply_symm_apply ⟨x,hxc⟩)
  constructor
  · rintro ⟨hx,hy⟩
    obtain ⟨f,hf,_⟩ := ClosedPoints.immersion_point_lift (ci w) p (hp ▸ hx)
    obtain ⟨g,hg,hgu⟩ := ClosedPoints.immersion_point_lift (ri v) p (hp ▸ hy)
    exact ⟨hx,(L.quotientFieldSchubertCell_field_receiver_iff D m hm K s e hs hc w v f).mp
      ⟨g,hg.trans hf.symm,fun z hz => hgu z (hz.trans hf)⟩⟩
  · rintro ⟨hx,hrank⟩
    obtain ⟨f,hf,_⟩ := ClosedPoints.immersion_point_lift (ci w) p (hp ▸ hx)
    obtain ⟨g,hg,_⟩ := (L.quotientFieldSchubertCell_field_receiver_iff D m hm K s e hs hc w v f).mpr hrank
    refine ⟨hx,g.left (IsLocalRing.closedPoint K),?_⟩
    exact (congrArg (fun t => t.left (IsLocalRing.closedPoint K)) (hg.trans hf)).trans hp

/-- On ANY cell point, receiver membership is the exact rank order. -/
theorem quotientFieldSchubertCell_point_receiver_iff (w v : Equiv.Perm (Fin N))
    (x : (L.quotientFieldFiniteFlagSpace D m hm K s).left) (hx : x ∈ Set.range (ci w).left) :
    x ∈ Set.range (ri v).left ↔ SchubertPivot.rankLE w v := by
  have he := Set.ext_iff.mp (L.quotientFieldSchubertCell_receiver_inter D m hm K s e hs hc w v) x
  simpa only [Set.mem_inter_iff,Set.mem_ofPred_eq,hx,true_and] using he

/-- On a downset union, a cell point belongs exactly when its label belongs. -/
theorem quotientFieldSchubertCell_point_union_iff
    (E : Finset (Equiv.Perm (Fin N)))
    (hE : ∀ v w, SchubertPivot.rankLE v w → w ∈ E → v ∈ E)
    (w : Equiv.Perm (Fin N)) (x : (L.quotientFieldFiniteFlagSpace D m hm K s).left)
    (hx : x ∈ Set.range (ci w).left) : x ∈ Set.range (ui E).left ↔ w ∈ E := by
  rw [L.quotientFieldSchubertUnion_range]
  constructor
  · intro h
    obtain ⟨v,hv0⟩ := Set.mem_iUnion.mp h
    obtain ⟨hv,hxv⟩ := Set.mem_iUnion.mp hv0
    exact hE w v ((L.quotientFieldSchubertCell_point_receiver_iff D m hm K s e hs hc w v x hx).mp
      hxv) hv
  · intro hw
    exact Set.mem_iUnion.mpr ⟨w,Set.mem_iUnion.mpr ⟨hw,
      (L.quotientFieldSchubertCell_point_receiver_iff D m hm K s e hs hc w w x hx).mpr
        (SchubertPivot.rankLE_refl w)⟩⟩

/-- The entire image of a whole downset union is exactly its cell images. -/
theorem quotientFieldSchubertUnion_downset_range
    (E : Finset (Equiv.Perm (Fin N)))
    (hE : ∀ v w, SchubertPivot.rankLE v w → w ∈ E → v ∈ E) :
    Set.range (ui E).left = ⋃ w ∈ E, Set.range (ci w).left := by
  ext x
  obtain ⟨w,⟨z,hz,_⟩,_⟩ := L.quotientFieldSchubertCell_point_partition D m hm K e s hs hc x
  have hx : x ∈ Set.range (ci w).left := ⟨z,hz⟩
  constructor
  · intro h
    exact Set.mem_iUnion.mpr ⟨w,Set.mem_iUnion.mpr ⟨
      (L.quotientFieldSchubertCell_point_union_iff D m hm K s e hs hc E hE w x hx).mp h,hx⟩⟩
  · intro h
    obtain ⟨v,hv⟩ := Set.mem_iUnion.mp h
    obtain ⟨hve,hxv⟩ := Set.mem_iUnion.mp hv
    exact (L.quotientFieldSchubertCell_point_union_iff D m hm K s e hs hc E hE v x hxv).mpr hve

/-- The next receiver outside the preceding initial union has precisely its cell image. -/
theorem quotientFieldSchubertInitialReceiver_difference
    (k : ℕ) (hk : k < Fintype.card (Equiv.Perm (Fin N))) :
    Set.range (ri (SchubertPivot.rankEnumeration ⟨k,hk⟩)).left \
      Set.range (ui (SchubertPivot.rankInitialLabels k)).left =
        Set.range (ci (SchubertPivot.rankEnumeration ⟨k,hk⟩)).left := by
  classical
  let w : Equiv.Perm (Fin N) := SchubertPivot.rankEnumeration ⟨k,hk⟩
  have hwpos : (SchubertPivot.rankEnumeration.symm w).val = k := by simp [w]
  have hdown : ∀ v z : Equiv.Perm (Fin N), SchubertPivot.rankLE v z →
      z ∈ SchubertPivot.rankInitialLabels k → v ∈ SchubertPivot.rankInitialLabels k :=
    fun _ _ h hz => SchubertPivot.rankInitialLabels_downset k h hz
  ext x
  constructor
  · rintro ⟨hx,hn⟩
    obtain ⟨v,⟨z,hz,_⟩,_⟩ := L.quotientFieldSchubertCell_point_partition D m hm K e s hs hc x
    have hxv : x ∈ Set.range (ci v).left := ⟨z,hz⟩
    have hvw := (L.quotientFieldSchubertCell_point_receiver_iff D m hm K s e hs hc v w x hxv).mp hx
    have he : v = w := by
      by_contra hne
      have hpos : (SchubertPivot.rankEnumeration.symm v).val < (SchubertPivot.rankEnumeration.symm w).val := SchubertPivot.rankEnumeration_strict hvw hne
      have hv : v ∈ SchubertPivot.rankInitialLabels k :=
        (SchubertPivot.mem_rankInitialLabels k v).mpr (by simpa only [hwpos] using hpos)
      exact hn ((L.quotientFieldSchubertCell_point_union_iff D m hm K s e hs hc _ hdown v x hxv).mpr hv)
    change x ∈ Set.range (ci w).left
    exact he ▸ hxv
  · intro hx
    refine ⟨(L.quotientFieldSchubertCell_point_receiver_iff D m hm K s e hs hc w w x hx).mpr
      (SchubertPivot.rankLE_refl w),?_⟩
    intro hu
    have hw := (L.quotientFieldSchubertCell_point_union_iff D m hm K s e hs hc _ hdown w x hx).mp hu
    have hh := (SchubertPivot.mem_rankInitialLabels k w).mp hw
    omega

/-- On the same next receiver, the union-complement open and cell open have equal ranges. -/
theorem quotientFieldSchubertInitialReceiver_open_range
    (k : ℕ) (hk : k < Fintype.card (Equiv.Perm (Fin N))) :
    Set.range (pullback.fst (ri (SchubertPivot.rankEnumeration ⟨k,hk⟩))
      (L.quotientFieldSchubertUnionComplementInclusion D m hm K s e (SchubertPivot.rankInitialLabels k))).left =
    Set.range (L.quotientFieldSchubertCellToReceiver D m hm K e (SchubertPivot.rankEnumeration ⟨k,hk⟩) s).left := by
  let w : Equiv.Perm (Fin N) := SchubertPivot.rankEnumeration ⟨k,hk⟩
  let r := L.quotientFieldSchubertCellToReceiver D m hm K e w s
  have htri : r ≫ ri w = ci w := L.quotientFieldSchubertCell_condition D m hm K e w s
  have := L.quotientFieldFlagSchubertInclusion_closed D m hm K s (prefixReferences e)
    (fun ia => finrank K (s.get ia.1)-SchubertPivot.rankCount w ia.2.val (finrank K (s.get ia.1))+1)
  rw [OpenStratum.pullback_fst_range,L.quotientFieldSchubertUnionComplement_range]
  ext x
  have he := Set.ext_iff.mp (L.quotientFieldSchubertInitialReceiver_difference D m hm K s e hs hc k hk) ((ri w).left x)
  constructor
  · intro hn
    obtain ⟨z,hz⟩ := he.mp ⟨⟨x,rfl⟩,hn⟩
    refine ⟨z,(ri w).left.isClosedEmbedding.injective ?_⟩
    exact (congrArg (fun t => t.left z) htri).trans hz
  · rintro ⟨z,hz⟩
    have hx : (ri w).left x ∈ Set.range (ci w).left := ⟨z,
      (congrArg (fun t => t.left z) htri).symm.trans (congrArg (ri w).left hz)⟩
    exact (he.mpr hx).2

omit hs hc in
/-- The receiver restriction is an open, with no reduction assumption. -/
theorem quotientFieldSchubertReceiverOpenToReceiver_open
    (E : Finset (Equiv.Perm (Fin N))) (w : Equiv.Perm (Fin N)) :
    IsOpenImmersion (pullback.fst (ri w)
      (L.quotientFieldSchubertUnionComplementInclusion D m hm K s e E)).left := by
  have h := (IsPullback.of_hasPullback (ri w)
    (L.quotientFieldSchubertUnionComplementInclusion D m hm K s e E)).map (Over.forget _)
  exact MorphismProperty.of_isPullback (P := @IsOpenImmersion) h.flip
    (L.quotientFieldSchubertUnionComplementInclusion_open D m hm K s e E)

/-- Equal opens on same receiver identify its whole restriction with the cell. -/
def quotientFieldSchubertInitialReceiverCellIso
    (k : ℕ) (hk : k < Fintype.card (Equiv.Perm (Fin N))) :
    L.quotientFieldSchubertReceiverOpenRestriction D m hm K s e (SchubertPivot.rankInitialLabels k)
      (SchubertPivot.rankEnumeration ⟨k,hk⟩) ≅
    L.quotientFieldSchubertCellObject D m hm K e (SchubertPivot.rankEnumeration ⟨k,hk⟩) s := by
  let w : Equiv.Perm (Fin N) := SchubertPivot.rankEnumeration ⟨k,hk⟩
  let p : L.quotientFieldSchubertReceiverOpenRestriction D m hm K s e (SchubertPivot.rankInitialLabels k) w ⟶ recv w :=
    pullback.fst (ri w) (L.quotientFieldSchubertUnionComplementInclusion D m hm K s e (SchubertPivot.rankInitialLabels k))
  let c : L.quotientFieldSchubertCellObject D m hm K e w s ⟶ recv w :=
    L.quotientFieldSchubertCellToReceiver D m hm K e w s
  have : IsOpenImmersion p.left := L.quotientFieldSchubertReceiverOpenToReceiver_open D m hm K s e _ w
  have : IsOpenImmersion c.left := L.quotientFieldSchubertCellToReceiver_open D m hm K e w s
  exact OpenStratum.isoOfRangeEq p c
    (L.quotientFieldSchubertInitialReceiver_open_range D m hm K s e hs hc k hk)

/-- Both receiver triangles retain the maps and the next enumeration label. -/
theorem quotientFieldSchubertInitialReceiverCellIso_triangles
    (k : ℕ) (hk : k < Fintype.card (Equiv.Perm (Fin N))) :
    (L.quotientFieldSchubertInitialReceiverCellIso D m hm K s e hs hc k hk).hom ≫
      L.quotientFieldSchubertCellToReceiver D m hm K e (SchubertPivot.rankEnumeration ⟨k,hk⟩) s =
      pullback.fst (ri (SchubertPivot.rankEnumeration ⟨k,hk⟩))
        (L.quotientFieldSchubertUnionComplementInclusion D m hm K s e (SchubertPivot.rankInitialLabels k)) ∧
    (L.quotientFieldSchubertInitialReceiverCellIso D m hm K s e hs hc k hk).inv ≫
      pullback.fst (ri (SchubertPivot.rankEnumeration ⟨k,hk⟩))
        (L.quotientFieldSchubertUnionComplementInclusion D m hm K s e (SchubertPivot.rankInitialLabels k)) =
      L.quotientFieldSchubertCellToReceiver D m hm K e (SchubertPivot.rankEnumeration ⟨k,hk⟩) s := by
  let w : Equiv.Perm (Fin N) := SchubertPivot.rankEnumeration ⟨k,hk⟩
  let p : L.quotientFieldSchubertReceiverOpenRestriction D m hm K s e (SchubertPivot.rankInitialLabels k) w ⟶ recv w :=
    pullback.fst (ri w) (L.quotientFieldSchubertUnionComplementInclusion D m hm K s e (SchubertPivot.rankInitialLabels k))
  let c : L.quotientFieldSchubertCellObject D m hm K e w s ⟶ recv w :=
    L.quotientFieldSchubertCellToReceiver D m hm K e w s
  have : IsOpenImmersion p.left := L.quotientFieldSchubertReceiverOpenToReceiver_open D m hm K s e _ w
  have : IsOpenImmersion c.left := L.quotientFieldSchubertCellToReceiver_open D m hm K e w s
  exact OpenStratum.isoOfRangeEq_triangles p c
    (L.quotientFieldSchubertInitialReceiver_open_range D m hm K s e hs hc k hk)

local notation "outsideAt" => (fun k : ℕ => L.quotientFieldSchubertUnionComplementInclusion D m hm K s e (SchubertPivot.rankInitialLabels k))
local notation "stratumAt" => (fun k : ℕ => pullback (ui (SchubertPivot.rankInitialLabels (k+1))) (outsideAt k))
local notation "stratumMap" => (fun k : ℕ => pullback.fst (ui (SchubertPivot.rankInitialLabels (k+1))) (outsideAt k) ≫ ui (SchubertPivot.rankInitialLabels (k+1)))

/-- The whole successive initial-union stratum is the cell, over same Z. -/
def quotientFieldSchubertInitialStratumCellIso
    (k : ℕ) (hk : k < Fintype.card (Equiv.Perm (Fin N))) :
    stratumAt k ≅ L.quotientFieldSchubertCellObject D m hm K e (SchubertPivot.rankEnumeration ⟨k,hk⟩) s :=
  (L.quotientFieldSchubertInitialUnion_open_iso D m hm K s e k hk).choose ≪≫
    L.quotientFieldSchubertInitialReceiverCellIso D m hm K s e hs hc k hk

/-- Both whole stratum triangles retain the inclusions into same Z. -/
theorem quotientFieldSchubertInitialStratumCellIso_triangles
    (k : ℕ) (hk : k < Fintype.card (Equiv.Perm (Fin N))) :
    (L.quotientFieldSchubertInitialStratumCellIso D m hm K s e hs hc k hk).hom ≫
      ci (SchubertPivot.rankEnumeration ⟨k,hk⟩) = stratumMap k ∧
    (L.quotientFieldSchubertInitialStratumCellIso D m hm K s e hs hc k hk).inv ≫
      stratumMap k = ci (SchubertPivot.rankEnumeration ⟨k,hk⟩) := by
  let w : Equiv.Perm (Fin N) := SchubertPivot.rankEnumeration ⟨k,hk⟩
  let i := (L.quotientFieldSchubertInitialUnion_open_iso D m hm K s e k hk).choose
  let j := L.quotientFieldSchubertInitialReceiverCellIso D m hm K s e hs hc k hk
  let a : stratumAt k ⟶ L.quotientFieldFiniteFlagSpace D m hm K s := stratumMap k
  let p : L.quotientFieldSchubertReceiverOpenRestriction D m hm K s e (SchubertPivot.rankInitialLabels k) w ⟶ recv w :=
    pullback.fst (ri w) (outsideAt k)
  let b := p ≫ ri w
  let c := L.quotientFieldSchubertCellToReceiver D m hm K e w s
  let q : L.quotientFieldSchubertReceiverOpenRestriction D m hm K s e (SchubertPivot.rankInitialLabels k) w ⟶
      L.quotientFieldSchubertUnionComplement D m hm K s e (SchubertPivot.rankInitialLabels k) := pullback.snd _ _
  let r : stratumAt k ⟶ L.quotientFieldSchubertUnionComplement D m hm K s e (SchubertPivot.rankInitialLabels k) := pullback.snd _ _
  have hi : i.hom ≫ q = r := (L.quotientFieldSchubertInitialUnion_open_iso D m hm K s e k hk).choose_spec.1
  have hb : b = q ≫ outsideAt k := pullback.condition
  have ha : a = r ≫ outsideAt k := pullback.condition
  have hj : j.hom ≫ c = p := (L.quotientFieldSchubertInitialReceiverCellIso_triangles D m hm K s e hs hc k hk).1
  have hjZ : j.hom ≫ ci w = b := by
    have hcz : c ≫ ri w = ci w := L.quotientFieldSchubertCell_condition D m hm K e w s
    exact (congrArg (fun z => j.hom ≫ z) hcz.symm).trans
      ((Category.assoc j.hom c (ri w)).symm.trans (congrArg (fun z => z ≫ ri w) hj))
  have hiZ : i.hom ≫ b = a := by
    exact (congrArg (fun t => i.hom ≫ t) hb).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (fun t => t ≫ outsideAt k) hi).trans ha.symm))
  let t : stratumAt k ≅ L.quotientFieldSchubertCellObject D m hm K e w s := i ≪≫ j
  have ht : t.hom ≫ ci w = a := by
    exact (Category.assoc i.hom j.hom (ci w)).trans
      ((congrArg (fun z => i.hom ≫ z) hjZ).trans hiZ)
  refine ⟨ht,?_⟩
  change t.inv ≫ a = ci w
  exact (congrArg (fun z => t.inv ≫ z) ht.symm).trans (t.inv_hom_id_assoc (ci w))

/-- The whole stratum has the inversion-coordinate affine Scheme, including empty tests. -/
def quotientFieldSchubertInitialStratumAffineIso
    (k : ℕ) (hk : k < Fintype.card (Equiv.Perm (Fin N))) :
    stratumAt k ≅ AffineEtaleReduction.affine (A := K)
      (MvPolynomial (SchubertPivot.inversionIndex (SchubertPivot.rankEnumeration ⟨k,hk⟩)) K) :=
  L.quotientFieldSchubertInitialStratumCellIso D m hm K s e hs hc k hk ≪≫
    L.quotientFieldSchubertCellIso D m hm K e (SchubertPivot.rankEnumeration ⟨k,hk⟩) s hs hc

/-- Both inversion-flag triangles hold for the whole successive stratum. -/
theorem quotientFieldSchubertInitialStratumAffineIso_triangles
    (k : ℕ) (hk : k < Fintype.card (Equiv.Perm (Fin N))) :
    (L.quotientFieldSchubertInitialStratumAffineIso D m hm K s e hs hc k hk).hom ≫
      L.quotientFieldSchubertInversionFlag D m hm K e (SchubertPivot.rankEnumeration ⟨k,hk⟩) s hs = stratumMap k ∧
    (L.quotientFieldSchubertInitialStratumAffineIso D m hm K s e hs hc k hk).inv ≫ stratumMap k =
      L.quotientFieldSchubertInversionFlag D m hm K e (SchubertPivot.rankEnumeration ⟨k,hk⟩) s hs := by
  let w : Equiv.Perm (Fin N) := SchubertPivot.rankEnumeration ⟨k,hk⟩
  let i := L.quotientFieldSchubertInitialStratumCellIso D m hm K s e hs hc k hk
  let j := L.quotientFieldSchubertCellIso D m hm K e w s hs hc
  let f := L.quotientFieldSchubertInversionFlag D m hm K e w s hs
  have hi : i.hom ≫ ci w = stratumMap k :=
    (L.quotientFieldSchubertInitialStratumCellIso_triangles D m hm K s e hs hc k hk).1
  have hj : j.hom ≫ f = ci w := (L.quotientFieldSchubertCellIso_triangles D m hm K e w s hs hc).2
  let t := i ≪≫ j
  have ht : t.hom ≫ f = stratumMap k :=
    (Category.assoc _ _ _).trans ((congrArg (fun z => i.hom ≫ z) hj).trans hi)
  refine ⟨ht,?_⟩
  change t.inv ≫ stratumMap k = f
  exact (congrArg (fun z => t.inv ≫ z) ht.symm).trans (t.inv_hom_id_assoc f)

/-- The whole successive stratum is natively affine, with no radicalization or reduction. -/
theorem quotientFieldSchubertInitialStratum_affine
    (k : ℕ) (hk : k < Fintype.card (Equiv.Perm (Fin N))) : IsAffine (stratumAt k).left := by
  let i : (stratumAt k).left ≅ Spec (CommRingCat.of
      (MvPolynomial (SchubertPivot.inversionIndex (SchubertPivot.rankEnumeration ⟨k,hk⟩)) K)) :=
    (Over.forget _).mapIso (L.quotientFieldSchubertInitialStratumAffineIso D m hm K s e hs hc k hk)
  exact IsAffine.of_isIso i.hom

/-- Every Scheme test retains both whole stratum inverse laws. No field, nonempty or reduced test premise. -/
theorem quotientFieldSchubertInitialStratum_test
    (k : ℕ) (hk : k < Fintype.card (Equiv.Perm (Fin N)))
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (f : X ⟶ stratumAt k)
    (g : X ⟶ L.quotientFieldSchubertCellObject D m hm K e (SchubertPivot.rankEnumeration ⟨k,hk⟩) s) :
    (f ≫ (L.quotientFieldSchubertInitialStratumCellIso D m hm K s e hs hc k hk).hom) ≫
      (L.quotientFieldSchubertInitialStratumCellIso D m hm K s e hs hc k hk).inv = f ∧
    (g ≫ (L.quotientFieldSchubertInitialStratumCellIso D m hm K s e hs hc k hk).inv) ≫
      (L.quotientFieldSchubertInitialStratumCellIso D m hm K s e hs hc k hk).hom = g := by
  let i := L.quotientFieldSchubertInitialStratumCellIso D m hm K s e hs hc k hk
  constructor
  · exact (Category.assoc f i.hom i.inv).trans ((congrArg (fun z => f ≫ z) i.hom_inv_id).trans (Category.comp_id f))
  · exact (Category.assoc g i.inv i.hom).trans ((congrArg (fun z => g ≫ z) i.inv_hom_id).trans (Category.comp_id g))

/-- A finite whole closed filtration from empty to same Z with the affine cell strata. -/
theorem quotientFieldSchubertCell_filtration :
    IsEmpty (L.quotientFieldSchubertUnion D m hm K s e (SchubertPivot.rankInitialLabels 0)).left ∧
    IsIso (ui (SchubertPivot.rankInitialLabels (Fintype.card (Equiv.Perm (Fin N))))) ∧
    (∀ k l : ℕ, k ≤ l → ∃! z :
      L.quotientFieldSchubertUnion D m hm K s e (SchubertPivot.rankInitialLabels k) ⟶
      L.quotientFieldSchubertUnion D m hm K s e (SchubertPivot.rankInitialLabels l),
      z ≫ ui (SchubertPivot.rankInitialLabels l) = ui (SchubertPivot.rankInitialLabels k) ∧ IsClosedImmersion z.left) ∧
    ∀ (k : ℕ) (hk : k < Fintype.card (Equiv.Perm (Fin N))),
      ∃ i : stratumAt k ≅ AffineEtaleReduction.affine (A := K)
        (MvPolynomial (SchubertPivot.inversionIndex (SchubertPivot.rankEnumeration ⟨k,hk⟩)) K),
        i.hom ≫ L.quotientFieldSchubertInversionFlag D m hm K e (SchubertPivot.rankEnumeration ⟨k,hk⟩) s hs = stratumMap k ∧
        i.inv ≫ stratumMap k = L.quotientFieldSchubertInversionFlag D m hm K e (SchubertPivot.rankEnumeration ⟨k,hk⟩) s hs := by
  have hzero : IsEmpty (L.quotientFieldSchubertUnion D m hm K s e (SchubertPivot.rankInitialLabels 0)).left := by
    rw [SchubertPivot.rankInitialLabels_zero]
    exact L.quotientFieldSchubertUnion_empty D m hm K s e
  have htop : IsIso (ui (SchubertPivot.rankInitialLabels (Fintype.card (Equiv.Perm (Fin N))))) := by
    change IsIso (L.quotientFieldSchubertInitialUnionTopIso D m hm K s e).hom
    infer_instance
  exact ⟨hzero,htop,fun k l h => L.quotientFieldSchubertInitialUnion_inclusion D m hm K s e k l h,
    fun k hk => ⟨L.quotientFieldSchubertInitialStratumAffineIso D m hm K s e hs hc k hk,
      L.quotientFieldSchubertInitialStratumAffineIso_triangles D m hm K s e hs hc k hk⟩⟩

omit hs hc
/-- Same chosen Borel supplies its basis, reference memberships, order and completeness internally, including N=0. -/
theorem quotientFieldBorelSchubertCell_filtration :
    ∃ N : ℕ, ∃ e : Basis (Fin N) K (L.quotientFieldBorelLineIndex D m hm K → K),
      (∀ a : Fin (N+1), SchubertPrefix.space e a.val ∈ L.quotientFieldBorelChevalleyFlag D m hm K) ∧
      let s := L.quotientFieldBorelChevalleyFlag D m hm K
      let incl :=  L.quotientFieldSchubertUnionInclusion D m hm K s e
      IsEmpty (L.quotientFieldSchubertUnion D m hm K s e (SchubertPivot.rankInitialLabels 0)).left ∧
      IsIso (incl (SchubertPivot.rankInitialLabels (Fintype.card (Equiv.Perm (Fin N))))) ∧
      (∀ k l : ℕ, k ≤ l → ∃! z :
        L.quotientFieldSchubertUnion D m hm K s e (SchubertPivot.rankInitialLabels k) ⟶
        L.quotientFieldSchubertUnion D m hm K s e (SchubertPivot.rankInitialLabels l),
        z ≫ incl (SchubertPivot.rankInitialLabels l) = incl (SchubertPivot.rankInitialLabels k) ∧ IsClosedImmersion z.left) ∧
      ∀ (k : ℕ) (hk : k < Fintype.card (Equiv.Perm (Fin N))),
        ∃ i : pullback (incl (SchubertPivot.rankInitialLabels (k+1)))
            (L.quotientFieldSchubertUnionComplementInclusion D m hm K s e (SchubertPivot.rankInitialLabels k)) ≅
          AffineEtaleReduction.affine (A := K)
            (MvPolynomial (SchubertPivot.inversionIndex (SchubertPivot.rankEnumeration ⟨k,hk⟩)) K),
          IsAffine (pullback (incl (SchubertPivot.rankInitialLabels (k+1)))
            (L.quotientFieldSchubertUnionComplementInclusion D m hm K s e (SchubertPivot.rankInitialLabels k))).left := by
  obtain ⟨N,e,he,hs,hc,_⟩ := L.quotientFieldBorelSchubertRecovery D m hm K
  obtain ⟨hzero,htop,hinc,_⟩ := L.quotientFieldSchubertCell_filtration D m hm K _ e hs hc
  exact ⟨N,e,he,hzero,htop,hinc,fun k hk =>
    ⟨L.quotientFieldSchubertInitialStratumAffineIso D m hm K _ e hs hc k hk,
      L.quotientFieldSchubertInitialStratum_affine D m hm K _ e hs hc k hk⟩⟩

end LocalDensityMass.BasedLattice
