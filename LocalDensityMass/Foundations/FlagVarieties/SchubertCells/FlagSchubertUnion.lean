import LocalDensityMass.Foundations.FlagVarieties.SchubertCells.FlagSchubertEnumeration

/-! Finite whole closed unions of the rank receivers.
The all-Scheme lift criterion is whole ideal annihilation, not a disjunction
of member lifts. No extreme-label equality, cell cover or strata are assumed. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module MonoidalCategory
  CartesianMonoidalCategory Opposite
open scoped BigOperators TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.WholeClosedUnion

/-- Whole ideal intersection has the union support, without radicalizing either ideal. -/
theorem support_inf {X : Scheme.{u}} (I J : X.IdealSheafData) :
    (I ⊓ J).support = I.support ⊔ J.support := by
  apply le_antisymm
  · have hm : I * J ≤ I ⊓ J := fun U => Ideal.mul_le_inf
    exact (Scheme.IdealSheafData.support_antitone hm).trans_eq (Scheme.IdealSheafData.support_mul I J)
  · exact sup_le (Scheme.IdealSheafData.support_antitone inf_le_left)
      (Scheme.IdealSheafData.support_antitone inf_le_right)

/-- The finite whole ideal intersection retains exactly the finite union of supports. -/
theorem support_finsetInf {X : Scheme.{u}} {T : Type} (I : T → X.IdealSheafData) (E : Finset T) :
    (⨅ w ∈ E, I w).support = ⨆ w ∈ E, (I w).support := by
  classical
  induction E using Finset.induction_on with
  | empty => simp
  | @insert w E hw ih => simp only [Finset.iInf_insert,Finset.iSup_insert,support_inf,ih]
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

/-- Finite intersection of the whole receiver kernels in same Z. -/
def quotientFieldSchubertUnionIdeal (E : Finset (Equiv.Perm (Fin N))) :
    (L.quotientFieldFiniteFlagSpace D m hm K s).left.IdealSheafData :=
  ⨅ w ∈ E, (L.quotientFieldFlagSchubertInclusion D m hm K s (prefixReferences e)
    (fun ia => finrank K (s.get ia.1) - SchubertPivot.rankCount w ia.2.val (finrank K (s.get ia.1)) + 1)).left.ker

/-- Every affine restriction retains the literal finite intersection of OLD whole kernel ideals. -/
theorem quotientFieldSchubertUnionIdeal_affine (E : Finset (Equiv.Perm (Fin N)))
    (U : (L.quotientFieldFiniteFlagSpace D m hm K s).left.affineOpens) :
    (L.quotientFieldSchubertUnionIdeal D m hm K s e E).ideal U =
    ⨅ w ∈ E, ((L.quotientFieldFlagSchubertInclusion D m hm K s (prefixReferences e)
      (fun ia => finrank K (s.get ia.1) - SchubertPivot.rankCount w ia.2.val (finrank K (s.get ia.1)) + 1)).left.ker).ideal U := by
  have h := Scheme.IdealSheafData.ideal_biInf
    (fun w : Equiv.Perm (Fin N) => (L.quotientFieldFlagSchubertInclusion D m hm K s (prefixReferences e)
      (fun ia => finrank K (s.get ia.1) - SchubertPivot.rankCount w ia.2.val (finrank K (s.get ia.1)) + 1)).left.ker)
    E.finite_toSet
  simpa only [quotientFieldSchubertUnionIdeal, iInf_apply,Finset.mem_coe] using congrFun h U

/-- Enlarging finite label sets decreases the whole ideal. -/
theorem quotientFieldSchubertUnionIdeal_antitone :
    Antitone (L.quotientFieldSchubertUnionIdeal D m hm K s e) := by
  intro E T h
  apply le_iInf
  intro w
  apply le_iInf
  intro hw
  exact iInf_le_of_le w (iInf_le_of_le (h hw) le_rfl)

theorem quotientFieldSchubertUnionIdeal_empty :
    L.quotientFieldSchubertUnionIdeal D m hm K s e ∅ = ⊤ := by
  simp [quotientFieldSchubertUnionIdeal]

theorem quotientFieldSchubertUnionIdeal_insert (E : Finset (Equiv.Perm (Fin N)))
    (w : Equiv.Perm (Fin N)) :
    L.quotientFieldSchubertUnionIdeal D m hm K s e (Insert.insert w E) =
      (L.quotientFieldFlagSchubertInclusion D m hm K s (prefixReferences e)
        (fun ia => finrank K (s.get ia.1) - SchubertPivot.rankCount w ia.2.val (finrank K (s.get ia.1)) + 1)).left.ker ⊓
      L.quotientFieldSchubertUnionIdeal D m hm K s e E := by
  classical
  simp only [quotientFieldSchubertUnionIdeal,Finset.iInf_insert]

/-- The whole finite union as a Scheme over the base. -/
def quotientFieldSchubertUnion (E : Finset (Equiv.Perm (Fin N))) :
    Over (NaiveOrthogonal.Base (A := K)) :=
  Over.mk ((L.quotientFieldSchubertUnionIdeal D m hm K s e E).subschemeι ≫
    (L.quotientFieldFiniteFlagSpace D m hm K s).hom)

def quotientFieldSchubertUnionInclusion (E : Finset (Equiv.Perm (Fin N))) :
    L.quotientFieldSchubertUnion D m hm K s e E ⟶ L.quotientFieldFiniteFlagSpace D m hm K s :=
  Over.homMk (L.quotientFieldSchubertUnionIdeal D m hm K s e E).subschemeι rfl

theorem quotientFieldSchubertUnionInclusion_closed (E : Finset (Equiv.Perm (Fin N))) :
    IsClosedImmersion (L.quotientFieldSchubertUnionInclusion D m hm K s e E).left  := by
  change IsClosedImmersion (L.quotientFieldSchubertUnionIdeal D m hm K s e E).subschemeι
  infer_instance

/-- The inclusion retains its entire finite intersection ideal, not its radical. -/
theorem quotientFieldSchubertUnionInclusion_ker (E : Finset (Equiv.Perm (Fin N))) :
    (L.quotientFieldSchubertUnionInclusion D m hm K s e E).left.ker =
      L.quotientFieldSchubertUnionIdeal D m hm K s e E :=
  Scheme.IdealSheafData.ker_subschemeι _

/-- Every Scheme test lifts uniquely exactly when its map annihilates the whole union ideal. -/
theorem quotientFieldSchubertUnion_lift_iff (E : Finset (Equiv.Perm (Fin N)))
    (X : Over (NaiveOrthogonal.Base (A := K))) (x : X ⟶ L.quotientFieldFiniteFlagSpace D m hm K s) :
    (∃! z : X ⟶ L.quotientFieldSchubertUnion D m hm K s e E,
      z ≫ L.quotientFieldSchubertUnionInclusion D m hm K s e E = x) ↔
      L.quotientFieldSchubertUnionIdeal D m hm K s e E ≤ x.left.ker := by
  let j := L.quotientFieldSchubertUnionInclusion D m hm K s e E
  letI : IsClosedImmersion j.left := L.quotientFieldSchubertUnionInclusion_closed D m hm K s e E
  letI : Mono j := Over.mono_of_mono_left _
  constructor
  · rintro ⟨z,hz,_⟩
    have he : z.left ≫ j.left = x.left := congrArg (fun a => a.left) hz
    rw [← L.quotientFieldSchubertUnionInclusion_ker D m hm K s e E]
    exact he ▸ Scheme.Hom.le_ker_comp z.left j.left
  · intro h
    have hk : j.left.ker ≤ x.left.ker := by
      rw [L.quotientFieldSchubertUnionInclusion_ker]
      exact h
    let z : X ⟶ L.quotientFieldSchubertUnion D m hm K s e E :=
      Over.homMk (IsClosedImmersion.lift j.left x.left hk) (by
        rw [← j.w,← Category.assoc,IsClosedImmersion.lift_fac]
        exact x.w)
    have hz : z ≫ j = x := Over.OverMorphism.ext (IsClosedImmersion.lift_fac _ _ _)
    exact ⟨z,hz,fun t ht => (cancel_mono j).mp (ht.trans hz.symm)⟩

/-- Regular maps of whole finite unions, from label-set inclusion. -/
def quotientFieldSchubertUnionMap {E T : Finset (Equiv.Perm (Fin N))} (h : E ⊆ T) :
    L.quotientFieldSchubertUnion D m hm K s e E ⟶
      L.quotientFieldSchubertUnion D m hm K s e T :=
  Over.homMk (Scheme.IdealSheafData.inclusion
    (L.quotientFieldSchubertUnionIdeal_antitone D m hm K s e h)) (by
      change Scheme.IdealSheafData.inclusion _ ≫
        ((L.quotientFieldSchubertUnionIdeal D m hm K s e T).subschemeι ≫ _) =
          (L.quotientFieldSchubertUnionIdeal D m hm K s e E).subschemeι ≫ _
      rw [← Category.assoc,Scheme.IdealSheafData.inclusion_subschemeι])

theorem quotientFieldSchubertUnionMap_triangle
    {E T : Finset (Equiv.Perm (Fin N))} (h : E ⊆ T) :
    L.quotientFieldSchubertUnionMap D m hm K s e h ≫
      L.quotientFieldSchubertUnionInclusion D m hm K s e T =
        L.quotientFieldSchubertUnionInclusion D m hm K s e E :=
  Over.OverMorphism.ext (Scheme.IdealSheafData.inclusion_subschemeι _)

theorem quotientFieldSchubertUnionMap_closed
    {E T : Finset (Equiv.Perm (Fin N))} (h : E ⊆ T) :
    IsClosedImmersion (L.quotientFieldSchubertUnionMap D m hm K s e h).left := by
  let f := L.quotientFieldSchubertUnionMap D m hm K s e h
  let j := L.quotientFieldSchubertUnionInclusion D m hm K s e T
  letI : IsClosedImmersion j.left := L.quotientFieldSchubertUnionInclusion_closed D m hm K s e T
  have he : f.left ≫ j.left = (L.quotientFieldSchubertUnionInclusion D m hm K s e E).left :=
    congrArg (fun a => a.left) (L.quotientFieldSchubertUnionMap_triangle D m hm K s e h)
  letI : IsClosedImmersion (f.left ≫ j.left) := he.symm ▸
    L.quotientFieldSchubertUnionInclusion_closed D m hm K s e E
  exact IsClosedImmersion.of_comp_isClosedImmersion f.left j.left

theorem quotientFieldSchubertUnionMap_id (E : Finset (Equiv.Perm (Fin N))) :
    L.quotientFieldSchubertUnionMap D m hm K s e (E := E) (fun _ h => h) = 𝟙 _ :=
  Over.OverMorphism.ext (Scheme.IdealSheafData.inclusion_id _)

theorem quotientFieldSchubertUnionMap_comp
    {E T U : Finset (Equiv.Perm (Fin N))} (h : E ⊆ T) (h' : T ⊆ U) :
    L.quotientFieldSchubertUnionMap D m hm K s e h ≫
      L.quotientFieldSchubertUnionMap D m hm K s e h' =
        L.quotientFieldSchubertUnionMap D m hm K s e (h.trans h') :=
  Over.OverMorphism.ext (Scheme.IdealSheafData.inclusion_comp _ _)

/-- Every member receiver has its unique closed factor into its whole union. -/
theorem quotientFieldSchubertUnion_member (E : Finset (Equiv.Perm (Fin N)))
    (w : Equiv.Perm (Fin N)) (hw : w ∈ E) :
    ∃! z : L.quotientFieldFlagSchubertReceiver D m hm K s (prefixReferences e)
      (fun ia => finrank K (s.get ia.1) - SchubertPivot.rankCount w ia.2.val (finrank K (s.get ia.1)) + 1) ⟶
        L.quotientFieldSchubertUnion D m hm K s e E,
      z ≫ L.quotientFieldSchubertUnionInclusion D m hm K s e E =
        L.quotientFieldFlagSchubertInclusion D m hm K s (prefixReferences e)
          (fun ia => finrank K (s.get ia.1) - SchubertPivot.rankCount w ia.2.val (finrank K (s.get ia.1)) + 1) ∧
      IsClosedImmersion z.left := by
  let p : Fin s.length × Fin (prefixReferences e).length → ℕ :=
    fun ia => finrank K (s.get ia.1) - SchubertPivot.rankCount w ia.2.val (finrank K (s.get ia.1)) + 1
  let j := L.quotientFieldSchubertUnionInclusion D m hm K s e E
  let i := L.quotientFieldFlagSchubertInclusion D m hm K s (prefixReferences e) p
  have hk : L.quotientFieldSchubertUnionIdeal D m hm K s e E ≤ i.left.ker :=
    iInf_le_of_le w (iInf_le_of_le hw le_rfl)
  obtain ⟨z,hz,hu⟩ := (L.quotientFieldSchubertUnion_lift_iff D m hm K s e E _ i).mpr hk
  letI : IsClosedImmersion j.left := L.quotientFieldSchubertUnionInclusion_closed D m hm K s e E
  have he : z.left ≫ j.left = i.left := congrArg (fun a => a.left) hz
  letI : IsClosedImmersion (z.left ≫ j.left) := he.symm ▸
    L.quotientFieldFlagSchubertInclusion_closed D m hm K s (prefixReferences e) p
  exact ⟨z,⟨hz,IsClosedImmersion.of_comp_isClosedImmersion z.left j.left⟩,fun t ht => hu t ht.1⟩

/-- The underlying image is exactly the finite union of closed receiver images. -/
theorem quotientFieldSchubertUnion_range (E : Finset (Equiv.Perm (Fin N))) :
    Set.range (L.quotientFieldSchubertUnionInclusion D m hm K s e E).left =
      ⋃ w ∈ E, Set.range (L.quotientFieldFlagSchubertInclusion D m hm K s (prefixReferences e)
        (fun ia => finrank K (s.get ia.1) - SchubertPivot.rankCount w ia.2.val (finrank K (s.get ia.1)) + 1)).left := by
  classical
  change Set.range (L.quotientFieldSchubertUnionIdeal D m hm K s e E).subschemeι = _
  rw [Scheme.IdealSheafData.range_subschemeι]
  induction E using Finset.induction_on with
  | empty => simp [quotientFieldSchubertUnionIdeal]
  | @insert w E hw ih =>
    rw [L.quotientFieldSchubertUnionIdeal_insert D m hm K s e E w,WholeClosedUnion.support_inf]
    rw [TopologicalSpace.Closeds.coe_sup,ih]
    let j := L.quotientFieldFlagSchubertInclusion D m hm K s (prefixReferences e)
      (fun ia => finrank K (s.get ia.1) - SchubertPivot.rankCount w ia.2.val (finrank K (s.get ia.1)) + 1)
    letI : IsClosedImmersion j.left := L.quotientFieldFlagSchubertInclusion_closed D m hm K s _ _
    have hj : (j.left.ker.support : Set _) = Set.range j.left := by
      rw [Scheme.Hom.support_ker]
      exact j.left.isClosedEmbedding.isClosed_range.closure_eq
    rw [hj]
    simpa only [j,Finset.set_biUnion_insert]

/-- The initial whole union is empty, also for empty profiles. -/
theorem quotientFieldSchubertUnion_empty :
    IsEmpty (L.quotientFieldSchubertUnion D m hm K s e ∅).left := by
  change IsEmpty (L.quotientFieldSchubertUnionIdeal D m hm K s e ∅).subscheme
  rw [L.quotientFieldSchubertUnionIdeal_empty]
  infer_instance

/-- Initial finite downsets give unique closed inclusion maps in same Z. -/
theorem quotientFieldSchubertInitialUnion_inclusion (k l : ℕ) (h : k ≤ l) :
    ∃! z : L.quotientFieldSchubertUnion D m hm K s e (SchubertPivot.rankInitialLabels k) ⟶
      L.quotientFieldSchubertUnion D m hm K s e (SchubertPivot.rankInitialLabels l),
      z ≫ L.quotientFieldSchubertUnionInclusion D m hm K s e (SchubertPivot.rankInitialLabels l) =
        L.quotientFieldSchubertUnionInclusion D m hm K s e (SchubertPivot.rankInitialLabels k) ∧
      IsClosedImmersion z.left := by
  let hi := SchubertPivot.rankInitialLabels_mono (n := N) h
  let z := L.quotientFieldSchubertUnionMap D m hm K s e hi
  let j := L.quotientFieldSchubertUnionInclusion D m hm K s e (SchubertPivot.rankInitialLabels l)
  letI : IsClosedImmersion j.left := L.quotientFieldSchubertUnionInclusion_closed D m hm K s e _
  letI : Mono j := Over.mono_of_mono_left _
  have hz := L.quotientFieldSchubertUnionMap_triangle D m hm K s e hi
  exact ⟨z,⟨hz,L.quotientFieldSchubertUnionMap_closed D m hm K s e hi⟩,
    fun t ht => (cancel_mono j).mp (ht.1.trans hz.symm)⟩

/-- Each initial step retains the exact OLD member kernel and entire preceding union ideal. -/
theorem quotientFieldSchubertInitialUnion_successor (k : ℕ)
    (hk : k < Fintype.card (Equiv.Perm (Fin N))) :
    L.quotientFieldSchubertUnionIdeal D m hm K s e (SchubertPivot.rankInitialLabels (k+1)) =
      (L.quotientFieldFlagSchubertInclusion D m hm K s (prefixReferences e)
        (fun ia => finrank K (s.get ia.1) - SchubertPivot.rankCount (SchubertPivot.rankEnumeration ⟨k,hk⟩)
          ia.2.val (finrank K (s.get ia.1)) + 1)).left.ker ⊓
      L.quotientFieldSchubertUnionIdeal D m hm K s e (SchubertPivot.rankInitialLabels k) := by
  rw [SchubertPivot.rankInitialLabels_succ k hk]
  exact L.quotientFieldSchubertUnionIdeal_insert D m hm K s e _ _

/-- The final initial union exhausts all labels; equality with same Z is still a separate obligation. -/
theorem quotientFieldSchubertInitialUnion_all :
    L.quotientFieldSchubertUnionIdeal D m hm K s e
      (SchubertPivot.rankInitialLabels (Fintype.card (Equiv.Perm (Fin N)))) =
      L.quotientFieldSchubertUnionIdeal D m hm K s e Finset.univ := by
  rw [SchubertPivot.rankInitialLabels_full]

/-- Same chosen Borel supplies its reference data and the initial closed inclusion system internally. -/
theorem quotientFieldBorelSchubertInitialUnions :
    ∃ N : ℕ, ∃ e : Basis (Fin N) K (L.quotientFieldBorelLineIndex D m hm K → K),
      (∀ a : Fin (N+1), SchubertPrefix.space e a.val ∈ L.quotientFieldBorelChevalleyFlag D m hm K) ∧
      ∀ k l : ℕ, k ≤ l →
      ∃! z : L.quotientFieldSchubertUnion D m hm K s e (SchubertPivot.rankInitialLabels k) ⟶
        L.quotientFieldSchubertUnion D m hm K s e (SchubertPivot.rankInitialLabels l),
        z ≫ L.quotientFieldSchubertUnionInclusion D m hm K s e (SchubertPivot.rankInitialLabels l) =
          L.quotientFieldSchubertUnionInclusion D m hm K s e (SchubertPivot.rankInitialLabels k) ∧
        IsClosedImmersion z.left := by
  obtain ⟨N,e,he⟩ := L.quotientFieldBorelSchubertPrefix_basis D m hm K
  exact ⟨N,e,he,fun k l h => L.quotientFieldSchubertInitialUnion_inclusion D m hm K s e k l h⟩

end LocalDensityMass.BasedLattice
