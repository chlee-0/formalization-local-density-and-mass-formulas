import LocalDensityMass.Foundations.FlagVarieties.Families.FiniteFlag
import LocalDensityMass.Foundations.FlagVarieties.Families.FlagSeries

/-! Zero flag and whole old coefficient stabilizer fibre. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj TensorProduct
universe u
namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
attribute [local instance] graphChartCentralQGroup graphChartCentralQAffine graphChartCentralQFT
variable (K : Type u) [Field K] [Algebra κ K]
attribute [local instance] graphChartFieldQGroup graphChartFieldQAffine graphChartFieldQFT
variable [IsAlgClosed K]


variable (s : List (Submodule K (L.quotientFieldBorelLineIndex D m hm K → K)))
attribute [local instance] quotientFieldGlobalIncidenceInclusion_mono


attribute [local instance] quotientFieldFiniteFlagInclusion_mono

/-- Same zero graphs in the finite ambient product. -/
def quotientFieldFiniteFlagZeroAmbient (X : Over (NaiveOrthogonal.Base (A := K))) :
    X ⟶ L.quotientFieldFiniteFlagAmbient D m hm K s :=
  CategoryTheory.Limits.Pi.lift (fun i => L.quotientFieldGraphBasepoint D m hm K (s.get i) X)

/-- ANY ordered list supplies the whole zero-flag lift on every Scheme. -/
theorem quotientFieldFiniteFlagBasepoint_exists (hs : s.Pairwise (· ≤ ·))
    (X : Over (NaiveOrthogonal.Base (A := K))) :
    ∃! q : X ⟶ L.quotientFieldFiniteFlagSpace D m hm K s,
      q ≫ L.quotientFieldFiniteFlagInclusion D m hm K s =
        L.quotientFieldFiniteFlagZeroAmbient D m hm K s X := by
  apply (L.quotientFieldFiniteFlag_lift_iff D m hm K s X _).mpr
  intro ij
  obtain ⟨q,hq,hu⟩ := L.quotientFieldGlobalIncidence_zero D m hm K
    (s.get ij.val.1) (s.get ij.val.2) (hs.rel_get_of_le ij.property) X
  have hp : L.quotientFieldFiniteFlagZeroAmbient D m hm K s X ≫
      L.quotientFieldFiniteFlagEvaluation D m hm K s ij =
      lift (L.quotientFieldGraphBasepoint D m hm K (s.get ij.val.1) X)
        (L.quotientFieldGraphBasepoint D m hm K (s.get ij.val.2) X) := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp only [quotientFieldFiniteFlagEvaluation,quotientFieldFiniteFlagZeroAmbient,
        Category.assoc,lift_fst,lift_snd,CategoryTheory.Limits.Pi.lift_comp_π]
  change ∃! q, q ≫ L.quotientFieldGlobalIncidenceInclusion D m hm K _ _ = _
  rw [hp]
  exact ⟨q,hq,hu⟩

def quotientFieldFiniteFlagBasepoint (hs : s.Pairwise (· ≤ ·))
    (X : Over (NaiveOrthogonal.Base (A := K))) : X ⟶ L.quotientFieldFiniteFlagSpace D m hm K s :=
  (L.quotientFieldFiniteFlagBasepoint_exists D m hm K s hs X).choose

theorem quotientFieldFiniteFlagBasepoint_projection (hs : s.Pairwise (· ≤ ·))
    (X : Over (NaiveOrthogonal.Base (A := K))) (i : Fin s.length) :
    L.quotientFieldFiniteFlagBasepoint D m hm K s hs X ≫
      L.quotientFieldFiniteFlagProjection D m hm K s i =
      L.quotientFieldGraphBasepoint D m hm K (s.get i) X := by
  have h : L.quotientFieldFiniteFlagBasepoint D m hm K s hs X ≫
      L.quotientFieldFiniteFlagInclusion D m hm K s =
      L.quotientFieldFiniteFlagZeroAmbient D m hm K s X :=
    (L.quotientFieldFiniteFlagBasepoint_exists D m hm K s hs X).choose_spec.1
  change _ ≫ (L.quotientFieldFiniteFlagInclusion D m hm K s ≫ CategoryTheory.Limits.Pi.π _ i) = _
  rw [← Category.assoc,h,quotientFieldFiniteFlagZeroAmbient,CategoryTheory.Limits.Pi.lift_comp_π]

theorem quotientFieldFiniteFlagBasepoint_natural (hs : s.Pairwise (· ≤ ·))
    {X Y : Over (NaiveOrthogonal.Base (A := K))} (f : Y ⟶ X) :
    f ≫ L.quotientFieldFiniteFlagBasepoint D m hm K s hs X =
      L.quotientFieldFiniteFlagBasepoint D m hm K s hs Y := by
  apply L.quotientFieldFiniteFlag_hom_ext D m hm K s Y
  intro i
  rw [Category.assoc,L.quotientFieldFiniteFlagBasepoint_projection,
    L.quotientFieldGraphBasepoint_natural,L.quotientFieldFiniteFlagBasepoint_projection]

/-- The complete rank-one source chain gives exact ordered inclusion for the same old list. -/
theorem quotientFieldCompleteFlag_ordered (hs : s.IsChain CompleteFlagBasis.step) : s.Pairwise (· ≤ ·) := by
  have h : s.IsChain (· ≤ ·) := hs.imp (fun _ _ h => h.1)
  exact List.isChain_iff_pairwise.mp h

/-- Same old entire finite-list coefficient group iff EACH zero graph is fixed. -/
theorem quotientFieldFiniteFlagClosed_graph_iff
    (X : Over (NaiveOrthogonal.Base (A := K))) (g : X ⟶ L.quotientFieldIncidenceGroup D m hm K) :
    (∃! q : X ⟶ L.quotientFieldFlagClosedObject D m hm K s,
      q ≫ L.quotientFieldFlagClosedInclusion D m hm K s = g) ↔
    ∀ i : Fin s.length,
      lift g (L.quotientFieldGraphBasepoint D m hm K (s.get i) X) ≫
        L.quotientFieldGraphGlobalTransform D m hm K (s.get i) false =
        L.quotientFieldGraphBasepoint D m hm K (s.get i) X := by
  rw [L.quotientFieldFlagClosed_gamma_lift_iff]
  constructor
  · intro hg i
    apply (L.quotientFieldGraphClosed_lift_iff D m hm K (s.get i) X g).mp
    apply (L.quotientFieldFlagClosed_gamma_lift_iff D m hm K [s.get i] X g).mpr
    intro W hW d v hv
    have he : W = s.get i := List.mem_singleton.mp hW
    subst W
    exact hg (s.get i) (List.get_mem s i) d v hv
  · intro hg W hW d v hv
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp hW
    subst W
    have h := (L.quotientFieldGraphClosed_lift_iff D m hm K (s.get i) X g).mpr (hg i)
    exact (L.quotientFieldFlagClosed_gamma_lift_iff D m hm K [s.get i] X g).mp h
      _ (List.mem_singleton_self _) d v hv

/-- Every Scheme: UNIQUE whole old coefficient-group lift iff same zero flag fixed. -/
theorem quotientFieldFiniteFlagClosed_lift_iff (hs : s.Pairwise (· ≤ ·))
    (X : Over (NaiveOrthogonal.Base (A := K))) (g : X ⟶ L.quotientFieldIncidenceGroup D m hm K) :
    (∃! q : X ⟶ L.quotientFieldFlagClosedObject D m hm K s,
      q ≫ L.quotientFieldFlagClosedInclusion D m hm K s = g) ↔
    lift g (L.quotientFieldFiniteFlagBasepoint D m hm K s hs X) ≫
      L.quotientFieldFiniteFlagTransform D m hm K s false =
        L.quotientFieldFiniteFlagBasepoint D m hm K s hs X := by
  rw [L.quotientFieldFiniteFlagClosed_graph_iff]
  constructor
  · intro hg
    apply L.quotientFieldFiniteFlag_hom_ext D m hm K s X
    intro i
    simpa only [Category.assoc,L.quotientFieldFiniteFlagTransform_component,
      L.quotientFieldFiniteFlagBasepoint_projection] using hg i
  · intro hg i
    have h := congrArg (fun f => f ≫ L.quotientFieldFiniteFlagProjection D m hm K s i) hg
    simpa only [Category.assoc,L.quotientFieldFiniteFlagTransform_component,
      L.quotientFieldFiniteFlagBasepoint_projection] using h

variable (hs : s.Pairwise (· ≤ ·))

/-- Regular orbit map of same zero flag for both old operators. -/
def quotientFieldFiniteFlagOrbitMap (d : Bool) :
    L.quotientFieldIncidenceGroup D m hm K ⟶ L.quotientFieldFiniteFlagSpace D m hm K s :=
  lift (𝟙 _) (L.quotientFieldFiniteFlagBasepoint D m hm K s hs _) ≫
    L.quotientFieldFiniteFlagTransform D m hm K s d

theorem quotientFieldFiniteFlagOrbitMap_tests (d : Bool)
    (X : Over (NaiveOrthogonal.Base (A := K))) (g : X ⟶ L.quotientFieldIncidenceGroup D m hm K) :
    g ≫ L.quotientFieldFiniteFlagOrbitMap D m hm K s hs d =
      lift g (L.quotientFieldFiniteFlagBasepoint D m hm K s hs X) ≫
        L.quotientFieldFiniteFlagTransform D m hm K s d := by
  simp only [quotientFieldFiniteFlagOrbitMap,← Category.assoc,comp_lift,Category.comp_id,
    L.quotientFieldFiniteFlagBasepoint_natural]

/-- Unique whole old coefficient-group lifts are exactly the orbit-map fibre condition. -/
theorem quotientFieldFiniteFlagOrbitMap_lift_iff
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (g : X ⟶ (Over.pullback (GroupFiberNeighborhood.scalarBaseMap (A := κ) K)).obj
      (L.identityRightInvariantObject D m hm)) :
    (∃! q : X ⟶ L.quotientFieldFlagClosedObject D m hm K s,
      q ≫ L.quotientFieldFlagClosedInclusion D m hm K s = g) ↔
    g ≫ L.quotientFieldFiniteFlagOrbitMap D m hm K s hs false =
      L.quotientFieldFiniteFlagBasepoint D m hm K s hs X := by
  rw [L.quotientFieldFiniteFlagOrbitMap_tests]
  exact L.quotientFieldFiniteFlagClosed_lift_iff D m hm K s hs X g

/-- The entire pullback of same old orbit map over same zero-graph basepoint. -/
abbrev quotientFieldFiniteFlagStabilizerObject :=
  pullback (L.quotientFieldFiniteFlagOrbitMap D m hm K s hs false)
    (L.quotientFieldFiniteFlagBasepoint D m hm K s hs (𝟙_ (Over (NaiveOrthogonal.Base (A := K)))))

/-- Exact group/basepoint triangle of the same old whole coefficient group. -/
theorem quotientFieldFiniteFlagStabilizer_inclusion :
    L.quotientFieldFlagClosedInclusion D m hm K s ≫
      L.quotientFieldFiniteFlagOrbitMap D m hm K s hs false =
    toUnit (L.quotientFieldFlagClosedObject D m hm K s) ≫
      L.quotientFieldFiniteFlagBasepoint D m hm K s hs (𝟙_ (Over (NaiveOrthogonal.Base (A := K)))) := by
  rw [L.quotientFieldFiniteFlagOrbitMap_tests,L.quotientFieldFiniteFlagBasepoint_natural]
  apply (L.quotientFieldFiniteFlagClosed_lift_iff D m hm K s hs _ _).mp
  refine ⟨𝟙 _, Category.id_comp _, ?_⟩
  intro q hq
  letI : Mono (L.quotientFieldFlagClosedInclusion D m hm K s) :=
    SchemeLinear.flagClosedInclusion_mono _ (L.quotientFieldBorelLineBasis D m hm K)
      (L.quotientFieldBorelLineRepresentation D m hm K) s
  apply (cancel_mono (L.quotientFieldFlagClosedInclusion D m hm K s)).mp
  simpa only [Category.id_comp] using hq

/-- Whole comparison into the orbit-map fibre. -/
def quotientFieldFiniteFlagStabilizerToFibre :
    L.quotientFieldFlagClosedObject D m hm K s ⟶
      L.quotientFieldFiniteFlagStabilizerObject D m hm K s hs :=
  pullback.lift (L.quotientFieldFlagClosedInclusion D m hm K s) (toUnit _)
    (L.quotientFieldFiniteFlagStabilizer_inclusion D m hm K s hs)

/-- The entire fibre has a unique whole regular lift to the same old closed coefficient group. -/
theorem quotientFieldFiniteFlagStabilizer_lift_exists :
    ∃! q : L.quotientFieldFiniteFlagStabilizerObject D m hm K s hs ⟶
      L.quotientFieldFlagClosedObject D m hm K s,
      q ≫ L.quotientFieldFlagClosedInclusion D m hm K s = pullback.fst _ _ := by
  apply (L.quotientFieldFiniteFlagOrbitMap_lift_iff D m hm K s hs _ (pullback.fst _ _)).mpr
  exact pullback.condition.trans (L.quotientFieldFiniteFlagBasepoint_natural D m hm K s hs (pullback.snd _ _))

def quotientFieldFiniteFlagStabilizerFromFibre :
    L.quotientFieldFiniteFlagStabilizerObject D m hm K s hs ⟶
      L.quotientFieldFlagClosedObject D m hm K s :=
  (L.quotientFieldFiniteFlagStabilizer_lift_exists D m hm K s hs).choose

theorem quotientFieldFiniteFlagStabilizerFromFibre_fac :
    L.quotientFieldFiniteFlagStabilizerFromFibre D m hm K s hs ≫
      L.quotientFieldFlagClosedInclusion D m hm K s = pullback.fst _ _ :=
  (L.quotientFieldFiniteFlagStabilizer_lift_exists D m hm K s hs).choose_spec.1

theorem quotientFieldFiniteFlagStabilizer_to_from :
    L.quotientFieldFiniteFlagStabilizerToFibre D m hm K s hs ≫
      L.quotientFieldFiniteFlagStabilizerFromFibre D m hm K s hs = 𝟙 _ := by
  letI : Mono (L.quotientFieldFlagClosedInclusion D m hm K s) :=
    SchemeLinear.flagClosedInclusion_mono _ (L.quotientFieldBorelLineBasis D m hm K)
    (L.quotientFieldBorelLineRepresentation D m hm K) s
  apply (cancel_mono (L.quotientFieldFlagClosedInclusion D m hm K s)).mp
  rw [Category.assoc,L.quotientFieldFiniteFlagStabilizerFromFibre_fac,
    quotientFieldFiniteFlagStabilizerToFibre,pullback.lift_fst,Category.id_comp]

theorem quotientFieldFiniteFlagStabilizer_from_to :
    L.quotientFieldFiniteFlagStabilizerFromFibre D m hm K s hs ≫
      L.quotientFieldFiniteFlagStabilizerToFibre D m hm K s hs = 𝟙 _ := by
  apply pullback.hom_ext
  · rw [Category.assoc,quotientFieldFiniteFlagStabilizerToFibre,pullback.lift_fst,
      L.quotientFieldFiniteFlagStabilizerFromFibre_fac,Category.id_comp]
  · exact Subsingleton.elim _ _

/-- Iso: same entire old closed coefficient group = whole graph stabilizer fibre. -/
def quotientFieldFiniteFlagStabilizerIso :
    L.quotientFieldFlagClosedObject D m hm K s ≅
      L.quotientFieldFiniteFlagStabilizerObject D m hm K s hs where
  hom := L.quotientFieldFiniteFlagStabilizerToFibre D m hm K s hs
  inv := L.quotientFieldFiniteFlagStabilizerFromFibre D m hm K s hs
  hom_inv_id := L.quotientFieldFiniteFlagStabilizer_to_from D m hm K s hs
  inv_hom_id := L.quotientFieldFiniteFlagStabilizer_from_to D m hm K s hs

/-- All FOUR exact forward/inverse projection triangles. -/
theorem quotientFieldFiniteFlagStabilizerIso_projections :
    (L.quotientFieldFiniteFlagStabilizerIso D m hm K s hs).hom ≫ pullback.fst _ _ =
      L.quotientFieldFlagClosedInclusion D m hm K s ∧
    (L.quotientFieldFiniteFlagStabilizerIso D m hm K s hs).hom ≫ pullback.snd _ _ = toUnit _ ∧
    (L.quotientFieldFiniteFlagStabilizerIso D m hm K s hs).inv ≫
      L.quotientFieldFlagClosedInclusion D m hm K s = pullback.fst _ _ ∧
    (L.quotientFieldFiniteFlagStabilizerIso D m hm K s hs).inv ≫ toUnit _ = pullback.snd _ _ :=
  ⟨pullback.lift_fst _ _ _,pullback.lift_snd _ _ _,
    L.quotientFieldFiniteFlagStabilizerFromFibre_fac D m hm K s hs,Subsingleton.elim _ _⟩

/-- Entire Scheme stabilizer square, with no reducedness or geometric-point substitute. -/
theorem quotientFieldFiniteFlagStabilizer_scheme_square :
    IsPullback (L.quotientFieldFlagClosedInclusion D m hm K s).left
      (toUnit (L.quotientFieldFlagClosedObject D m hm K s)).left
      (L.quotientFieldFiniteFlagOrbitMap D m hm K s hs false).left
      (L.quotientFieldFiniteFlagBasepoint D m hm K s hs (𝟙_ (Over (NaiveOrthogonal.Base (A := K))))).left := by
  have h : IsPullback (L.quotientFieldFlagClosedInclusion D m hm K s)
      (toUnit (L.quotientFieldFlagClosedObject D m hm K s))
      (L.quotientFieldFiniteFlagOrbitMap D m hm K s hs false)
      (L.quotientFieldFiniteFlagBasepoint D m hm K s hs (𝟙_ (Over (NaiveOrthogonal.Base (A := K))))) :=
    (IsPullback.of_hasPullback _ _).of_iso (L.quotientFieldFiniteFlagStabilizerIso D m hm K s hs).symm
      (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simpa using (L.quotientFieldFiniteFlagStabilizerIso_projections D m hm K s hs).2.2.1.symm)
      (by simpa using (L.quotientFieldFiniteFlagStabilizerIso_projections D m hm K s hs).2.2.2.symm)
      (by simp) (by simp)
  exact h.map (Over.forget _)


/-- Same old closed group structure transports along the fibre Iso. -/
def quotientFieldFiniteFlagStabilizerGroup :
    GrpObj (L.quotientFieldFiniteFlagStabilizerObject D m hm K s hs) := by
  letI : GrpObj (L.quotientFieldFlagClosedObject D m hm K s) :=
    SchemeLinear.flagGroupObject _ (L.quotientFieldBorelLineBasis D m hm K)
      (L.quotientFieldBorelLineRepresentation D m hm K) s
  exact GrpObj.ofIso (L.quotientFieldFiniteFlagStabilizerIso D m hm K s hs)

/-- Both whole Iso arrows are group maps of same closed stabilizer and fibre. -/
theorem quotientFieldFiniteFlagStabilizerIso_group :
    letI := L.quotientFieldFiniteFlagStabilizerGroup D m hm K s hs
    letI : GrpObj (L.quotientFieldFlagClosedObject D m hm K s) :=
      SchemeLinear.flagGroupObject _ (L.quotientFieldBorelLineBasis D m hm K)
        (L.quotientFieldBorelLineRepresentation D m hm K) s
    IsMonHom (L.quotientFieldFiniteFlagStabilizerIso D m hm K s hs).hom ∧
      IsMonHom (L.quotientFieldFiniteFlagStabilizerIso D m hm K s hs).inv := by
  letI := L.quotientFieldFiniteFlagStabilizerGroup D m hm K s hs
  letI : GrpObj (L.quotientFieldFlagClosedObject D m hm K s) :=
    SchemeLinear.flagGroupObject _ (L.quotientFieldBorelLineBasis D m hm K)
      (L.quotientFieldBorelLineRepresentation D m hm K) s
  letI : IsMonHom (L.quotientFieldFiniteFlagStabilizerIso D m hm K s hs).hom :=
    CategoryTheory.isMonHom_ofIso (L.quotientFieldFiniteFlagStabilizerIso D m hm K s hs)
  exact ⟨inferInstance,CategoryTheory.instIsMonHomInvOfHom _⟩

/-- The whole graph stabilizer has the old closed immersion into same group. -/
theorem quotientFieldFiniteFlagStabilizer_fst_closed :
    IsClosedImmersion (pullback.fst (L.quotientFieldFiniteFlagOrbitMap D m hm K s hs false)
      (L.quotientFieldFiniteFlagBasepoint D m hm K s hs (𝟙_ (Over (NaiveOrthogonal.Base (A := K)))))).left := by
  let e := L.quotientFieldFiniteFlagStabilizerIso D m hm K s hs
  letI : IsIso e.inv.left := by
    change IsIso (((Over.forget _).mapIso e).inv)
    infer_instance
  letI := L.quotientFieldFlagClosedInclusion_closed D m hm K s
  have he := congrArg (fun f => f.left)
    (L.quotientFieldFiniteFlagStabilizerIso_projections D m hm K s hs).2.2.1
  rw [← he]
  change IsClosedImmersion (e.inv.left ≫ (L.quotientFieldFlagClosedInclusion D m hm K s).left)
  infer_instance


/-- The whole stabilizer projection is a group map into same E. -/
theorem quotientFieldFiniteFlagStabilizer_fst_group :
    letI := L.quotientFieldFiniteFlagStabilizerGroup D m hm K s hs
    IsMonHom (pullback.fst (L.quotientFieldFiniteFlagOrbitMap D m hm K s hs false)
      (L.quotientFieldFiniteFlagBasepoint D m hm K s hs (𝟙_ (Over (NaiveOrthogonal.Base (A := K)))))) := by
  letI := L.quotientFieldFiniteFlagStabilizerGroup D m hm K s hs
  letI : GrpObj (L.quotientFieldFlagClosedObject D m hm K s) :=
    SchemeLinear.flagGroupObject _ (L.quotientFieldBorelLineBasis D m hm K)
      (L.quotientFieldBorelLineRepresentation D m hm K) s
  letI : IsMonHom (L.quotientFieldFiniteFlagStabilizerIso D m hm K s hs).inv :=
    (L.quotientFieldFiniteFlagStabilizerIso_group D m hm K s hs).2
  letI := L.quotientFieldFlagClosedInclusion_group D m hm K s
  rw [← (L.quotientFieldFiniteFlagStabilizerIso_projections D m hm K s hs).2.2.1]
  infer_instance


/-- COMPLETE flags transfer their already-proved series to the whole orbit fibre. -/
theorem quotientFieldCompleteFlagStabilizer_series
    (hc : s.IsChain CompleteFlagBasis.step) (hh : s.head? = some ⊥) (hl : s.getLast? = some ⊤) :
    letI := L.quotientFieldFiniteFlagStabilizerGroup D m hm K s
      (L.quotientFieldCompleteFlag_ordered D m hm K s hc)
    BorelSubgroup.HasSolvableSeries (L.quotientFieldFiniteFlagStabilizerObject D m hm K s
      (L.quotientFieldCompleteFlag_ordered D m hm K s hc)) := by
  let ho := L.quotientFieldCompleteFlag_ordered D m hm K s hc
  letI := L.quotientFieldFiniteFlagStabilizerGroup D m hm K s ho
  letI : GrpObj (L.quotientFieldFlagClosedObject D m hm K s) :=
    SchemeLinear.flagGroupObject _ (L.quotientFieldBorelLineBasis D m hm K)
      (L.quotientFieldBorelLineRepresentation D m hm K) s
  letI := (L.quotientFieldFiniteFlagStabilizerIso_group D m hm K s ho).2
  haveI : IsIso (L.quotientFieldFiniteFlagStabilizerIso D m hm K s ho).inv := inferInstance
  exact (L.quotientFieldCompleteFlagClosedObject_series D m hm K s hc hh hl).of_mono
    (L.quotientFieldFiniteFlagStabilizerIso D m hm K s ho).inv

/-- The complete character flag is ordered in the carrier. -/
theorem quotientFieldBorelFlag_ordered :
    (L.quotientFieldBorelChevalleyFlag D m hm K).Pairwise (· ≤ ·) :=
  L.quotientFieldCompleteFlag_ordered D m hm K _
    (CompleteFlagBasis.chain_of_character _ _ (L.quotientFieldBorelChevalleyFlag_chain D m hm K))

/-- Same old chosen Borel is ACTUALLY isomorphic to the whole zero-complete-flag orbit fibre. -/
def schemeQuotientFieldBorelFlagStabilizerIso :
    (L.quotientFieldBorel D m hm K).object ≅
      L.quotientFieldFiniteFlagStabilizerObject D m hm K
        (L.quotientFieldBorelChevalleyFlag D m hm K)
        (L.quotientFieldBorelFlag_ordered D m hm K) :=
  (L.quotientFieldBorelFlagStabilizerIso D m hm K) ≪≫
    L.quotientFieldFiniteFlagStabilizerIso D m hm K _
      (L.quotientFieldBorelFlag_ordered D m hm K)

/-- Exact same inclusion into E for the chosen Borel's whole flag-fibre comparison. -/
theorem quotientFieldBorelFlagStabilizer_triangle :
    (L.schemeQuotientFieldBorelFlagStabilizerIso D m hm K).hom ≫ pullback.fst _ _ =
      (L.quotientFieldBorel D m hm K).inclusion := by
  change (L.quotientFieldBorelFlagStabilizerIso D m hm K).hom ≫
    (L.quotientFieldFiniteFlagStabilizerIso D m hm K _
      (L.quotientFieldBorelFlag_ordered D m hm K)).hom ≫ pullback.fst _ _ = _
  rw [(L.quotientFieldFiniteFlagStabilizerIso_projections D m hm K _
    (L.quotientFieldBorelFlag_ordered D m hm K)).1]
  exact L.quotientFieldBorelFlagToClosed_triangle D m hm K

/-- Both regular chosen-Borel comparison arrows are group maps with the same whole structures. -/
theorem quotientFieldBorelFlagStabilizerIso_group :
    letI := L.quotientFieldFiniteFlagStabilizerGroup D m hm K
      (L.quotientFieldBorelChevalleyFlag D m hm K)
      (L.quotientFieldBorelFlag_ordered D m hm K)
    IsMonHom (L.schemeQuotientFieldBorelFlagStabilizerIso D m hm K).hom ∧
      IsMonHom (L.schemeQuotientFieldBorelFlagStabilizerIso D m hm K).inv := by
  let s₀ := L.quotientFieldBorelChevalleyFlag D m hm K
  let h₀ := L.quotientFieldBorelFlag_ordered D m hm K
  letI := L.quotientFieldFiniteFlagStabilizerGroup D m hm K s₀ h₀
  letI : GrpObj (L.quotientFieldFlagClosedObject D m hm K s₀) :=
    SchemeLinear.flagGroupObject _ (L.quotientFieldBorelLineBasis D m hm K)
      (L.quotientFieldBorelLineRepresentation D m hm K) s₀
  letI := (L.quotientFieldFiniteFlagStabilizerIso_group D m hm K s₀ h₀).1
  letI := (L.quotientFieldFiniteFlagStabilizerIso_group D m hm K s₀ h₀).2
  letI := L.quotientFieldBorelFlagToClosed_group D m hm K
  letI := L.quotientFieldBorelFlagFromClosed_group D m hm K
  constructor
  · change IsMonHom (L.quotientFieldBorelFlagToClosed D m hm K ≫
      (L.quotientFieldFiniteFlagStabilizerIso D m hm K s₀ h₀).hom)
    infer_instance
  · change IsMonHom ((L.quotientFieldFiniteFlagStabilizerIso D m hm K s₀ h₀).inv ≫
      L.quotientFieldBorelFlagFromClosed D m hm K)
    infer_instance

end LocalDensityMass.BasedLattice
