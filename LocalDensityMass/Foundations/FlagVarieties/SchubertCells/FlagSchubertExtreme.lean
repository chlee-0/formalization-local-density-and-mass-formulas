import LocalDensityMass.Foundations.FlagVarieties.SchubertCells.FlagSchubertUnion

/-! The reverse-permutation receiver and whole union exhaust same Z.
All equations are whole determinant equations. Cell cover and successive
cell identifications do not follow merely from this exhaustion. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module MonoidalCategory
  CartesianMonoidalCategory Opposite
open scoped BigOperators TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.DeterminantalRank
variable {R : Type u} [CommRing R] {M N : Type} [Fintype M] [Fintype N]
  [DecidableEq M] [DecidableEq N]

/-- Every too-large minor vanishes over every ring, by repeated rows or columns. -/
theorem minors_zero_of_min_card_lt (A : Matrix M N R) (p : ℕ)
    (hp : min (Fintype.card M) (Fintype.card N) < p) :
    ∀ (r : Fin p → M) (c : Fin p → N), (A.submatrix r c).det = 0 := by
  intro r c
  by_cases hr : Fintype.card M < p
  · have hn : ¬ Function.Injective r := by
      intro hi
      have h := Fintype.card_le_of_injective r hi
      simp only [Fintype.card_fin] at h
      omega
    obtain ⟨i,j,he,hij⟩ := Function.not_injective_iff.mp hn
    apply Matrix.det_zero_of_row_eq hij
    funext k
    exact congrArg (fun t => A t (c k)) he
  · have hc : Fintype.card N < p := by omega
    exact minors_zero_of_column_support A Finset.univ p (by simpa using hc)
      (by intro i j hj; exact (hj (Finset.mem_univ j)).elim) r c
end LocalDensityMass.DeterminantalRank

namespace LocalDensityMass.SchubertPivot
variable {n : ℕ}

/-- Survivor labels of the reverse permutation are exactly the minimum-sized prefix. -/
def reverseSurvivorEquiv (a b : ℕ) :
    survivor (Fin.revPerm : Equiv.Perm (Fin n)) a b ≃ Fin (min b (n-a)) where
  toFun j := ⟨j.val.val,by
    have hj := j.property
    have hn := j.val.isLt
    simp only [Fin.revPerm_apply,Fin.val_rev] at hj
    omega⟩
  invFun j := ⟨⟨j.val,by have := j.isLt; omega⟩,by
    have := j.isLt
    simp only [Fin.revPerm_apply,Fin.val_rev]
    omega⟩
  left_inv j := rfl
  right_inv j := rfl

/-- Exact minor-size normalization at the extreme label, with zero/full cutoffs retained. -/
theorem reverse_minor_size (a : ℕ) (b : Fin (n+1)) :
    b.val - rankCount (Fin.revPerm : Equiv.Perm (Fin n)) a b.val + 1 = min b.val (n-a) + 1 := by
  rw [← survivor_card Fin.revPerm a b,Fintype.card_congr (reverseSurvivorEquiv a b.val),Fintype.card_fin]
end LocalDensityMass.SchubertPivot

namespace LocalDensityMass.SchubertPrefix
variable {n : ℕ}

/-- Literal complementary prefix coordinates, including a=0, a=n and n=0. -/
def suffixEquiv (a : ℕ) : suffix n a ≃ Fin (n-a) where
  toFun j := ⟨j.val.val-a,by have := j.property; have := j.val.isLt; omega⟩
  invFun j := ⟨⟨j.val+a,by have := j.isLt; omega⟩,by change a ≤ j.val+a; omega⟩
  left_inv j := by apply Subtype.ext; apply Fin.ext; have := j.property; dsimp; omega
  right_inv j := by apply Fin.ext; dsimp; omega

theorem suffix_card (a : ℕ) : Fintype.card (suffix n a) = n-a := by
  simpa only [Fintype.card_fin] using Fintype.card_congr (suffixEquiv (n := n) a)
end LocalDensityMass.SchubertPrefix

namespace LocalDensityMass.SubspaceGraphChart
attribute [local instance] Over.cartesianMonoidalCategory
variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]
  {I J I' J' I'' J'' : Type}
  [Fintype I] [Fintype J] [Fintype I'] [Fintype J'] [Fintype I''] [Fintype J'']
  [DecidableEq I] [DecidableEq J] [DecidableEq I'] [DecidableEq J'] [DecidableEq I''] [DecidableEq J'']
  (c : Basis (I' ⊕ J') k V) (d : Basis (I'' ⊕ J'') k V)

/-- The chart cover gives a whole global section when every minor is too large. -/
theorem schubertGlued_oversize_section (h : leftSpace c = leftSpace d) (p : ℕ)
    (hp : min (Fintype.card I) (Fintype.card J'') < p) :
    ∃! z : basisGluedOver (k := k) (V := V) (I := I) (J := J) ⟶
      schubertGluedOver (I := I) (J := J) c p,
      z ≫ schubertGluedInclusionOver c p = 𝟙 _ := by
  letI := schubertGluedInclusion_closed (I := I) (J := J) c p
  letI : Mono (schubertGluedInclusion (I := I) (J := J) c p) := inferInstance
  have hs : ∃! z : (basisGluedOver (k := k) (V := V) (I := I) (J := J)).left ⟶
      schubertGlued (I := I) (J := J) c p, z ≫ schubertGluedInclusion c p = 𝟙 _ := by
    let C : (basisGlued (k := k) (V := V) (I := I) (J := J)).OpenCover := (basisGlueData (k := k) (I := I) (J := J) (V := V)).openCover
    apply OrbitAtlasRelation.factor_of_cover (schubertGluedInclusion c p) (𝟙 _) C
    intro B
    let b : Basis (I ⊕ J) k V := B
    have hz : ∃! z : object k I J ⟶ schubertMinorObject b d p,
        z ≫ schubertMinorInclusion b d p = 𝟙 _ := by
      apply (schubertMinor_lift_iff b d p _ (𝟙 _)).mpr
      exact DeterminantalRank.minors_zero_of_min_card_lt _ p (by simpa only [min_comm] using hp)
    obtain ⟨z,hz,_⟩ := (schubertMinor_reference_lift_iff b c d h p _ (𝟙 _)).mpr hz
    refine ⟨z.left ≫ schubertGluedChart c p b,?_⟩
    calc
      _ = z.left ≫ ((schubertMinorInclusion b c p).left ≫ (basisGluedChartOver b).left) :=
        (Category.assoc _ _ _).trans (congrArg (fun j => z.left ≫ j) (schubertGluedChart_triangle c p b))
      _ = (z.left ≫ (schubertMinorInclusion b c p).left) ≫ (basisGluedChartOver b).left :=
        (Category.assoc _ _ _).symm
      _ = (𝟙 (object k I J).left) ≫ (basisGluedChartOver b).left :=
        congrArg (fun j => j ≫ (basisGluedChartOver b).left) (congrArg (fun a => a.left) hz)
      _ = _ := by
        change (𝟙 _ ≫ basisGluedChart b) = basisGluedChart b ≫ 𝟙 _
        rw [Category.id_comp,Category.comp_id]
  obtain ⟨z,hz,_⟩ := hs
  let a : basisGluedOver (k := k) (V := V) (I := I) (J := J) ⟶ schubertGluedOver c p :=
    Over.homMk z (by
      change z ≫ schubertGluedInclusion c p ≫ _ = _
      rw [← Category.assoc,hz,Category.id_comp])
  have ha : a ≫ schubertGluedInclusionOver c p = 𝟙 _ := Over.OverMorphism.ext hz
  letI := schubertGluedInclusionOver_mono (I := I) (J := J) c p
  exact ⟨a,ha,fun t ht => (cancel_mono (schubertGluedInclusionOver c p)).mp (ht.trans ha.symm)⟩

/-- The same global whole inclusion is an Iso. No reducedness or field-rank argument is used. -/
theorem schubertGlued_oversize_isIso (h : leftSpace c = leftSpace d) (p : ℕ)
    (hp : min (Fintype.card I) (Fintype.card J'') < p) :
    IsIso (schubertGluedInclusionOver (I := I) (J := J) c p) := by
  obtain ⟨z,hz,_⟩ := schubertGlued_oversize_section (I := I) (J := J) c d h p hp
  let i := schubertGluedInclusionOver (I := I) (J := J) c p
  letI : Mono i := schubertGluedInclusionOver_mono c p
  exact ⟨z,(cancel_mono i).mp (by rw [Category.assoc,hz,Category.comp_id,Category.id_comp]),hz⟩
end LocalDensityMass.SubspaceGraphChart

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

/-- Every own-rank extreme condition is automatic as a whole inclusion. -/
theorem quotientFieldSchubertExtreme_stage_isIso (i : Fin s.length) (a : Fin (N+1)) :
    IsIso (L.quotientFieldFlagGlobalRankInclusion D m hm K s i (SchubertPrefix.space e a.val)
      (finrank K (s.get i) - SchubertPivot.rankCount (Fin.revPerm (n := N)) a.val (finrank K (s.get i)) + 1)) := by
  let U := SchubertPrefix.space e a.val
  let c := L.quotientFieldSubspaceGraphBasis D m hm K U
  let d := SchubertPrefix.basis e a.val
  have hc : leftSpace c = leftSpace d := (adaptedBasis_leftSpace U).trans
    (SchubertPrefix.leftSpace_basis e a.val).symm
  have hb : finrank K (s.get i) ≤ N := by
    have he := finrank_eq_card_basis e
    simpa only [he,Fintype.card_fin] using Submodule.finrank_le (s.get i)
  let b : Fin (N+1) := ⟨finrank K (s.get i),by omega⟩
  have hp : min (Fintype.card (Fin (finrank K (s.get i))))
      (Fintype.card (SchubertPrefix.suffix N a.val)) <
      finrank K (s.get i) - SchubertPivot.rankCount (Fin.revPerm (n := N)) a.val (finrank K (s.get i)) + 1 := by
    simp only [Fintype.card_fin,SchubertPrefix.suffix_card]
    change min b.val (N-a.val) < b.val - SchubertPivot.rankCount (Fin.revPerm (n := N)) a.val b.val + 1
    rw [SchubertPivot.reverse_minor_size]
    omega
  exact schubertGlued_oversize_isIso (I := Fin (finrank K (s.get i)))
    (J := Fin (finrank K (complement (s.get i)))) c d hc _ hp

/-- Every Scheme test has a unique whole reverse-receiver lift in same Z. -/
theorem quotientFieldSchubertExtreme_lift
    (X : Over (NaiveOrthogonal.Base (A := K))) (x : X ⟶ L.quotientFieldFiniteFlagSpace D m hm K s) :
    ∃! z : X ⟶ L.quotientFieldFlagSchubertReceiver D m hm K s (prefixReferences e)
      (fun ia => finrank K (s.get ia.1) - SchubertPivot.rankCount (Fin.revPerm (n := N)) ia.2.val (finrank K (s.get ia.1)) + 1),
      z ≫ L.quotientFieldFlagSchubertInclusion D m hm K s (prefixReferences e)
        (fun ia => finrank K (s.get ia.1) - SchubertPivot.rankCount (Fin.revPerm (n := N)) ia.2.val (finrank K (s.get ia.1)) + 1) = x := by
  apply (L.quotientFieldFlagSchubert_lift_iff D m hm K s (prefixReferences e) _ X x).mpr
  intro ia
  let a : Fin (N+1) := ⟨ia.2.val,by simpa only [prefixReferences,List.length_ofFn] using ia.2.isLt⟩
  rw [prefixReferences_get e ia.2]
  let j := L.quotientFieldFlagGlobalRankInclusion D m hm K s ia.1 (SchubertPrefix.space e a.val)
    (finrank K (s.get ia.1) - SchubertPivot.rankCount (Fin.revPerm (n := N)) a.val (finrank K (s.get ia.1)) + 1)
  letI : IsIso j := L.quotientFieldSchubertExtreme_stage_isIso D m hm K s e ia.1 a
  have hz : ((x ≫ L.quotientFieldFiniteFlagProjection D m hm K s ia.1) ≫ inv j) ≫ j =
      x ≫ L.quotientFieldFiniteFlagProjection D m hm K s ia.1 := by
    rw [Category.assoc,IsIso.inv_hom_id,Category.comp_id]
  exact ⟨_,hz,fun z h => (cancel_mono j).mp (h.trans hz.symm)⟩

/-- The exact reverse-receiver inclusion is an Iso with same Z. -/
theorem quotientFieldSchubertExtreme_isIso :
    IsIso (L.quotientFieldFlagSchubertInclusion D m hm K s (prefixReferences e)
      (fun ia => finrank K (s.get ia.1) - SchubertPivot.rankCount (Fin.revPerm (n := N)) ia.2.val (finrank K (s.get ia.1)) + 1)) := by
  let j := L.quotientFieldFlagSchubertInclusion D m hm K s (prefixReferences e)
    (fun ia => finrank K (s.get ia.1) - SchubertPivot.rankCount (Fin.revPerm (n := N)) ia.2.val (finrank K (s.get ia.1)) + 1)
  letI : IsClosedImmersion j.left := L.quotientFieldFlagSchubertInclusion_closed D m hm K s _ _
  letI : Mono j := Over.mono_of_mono_left _
  obtain ⟨z,hz,_⟩ := L.quotientFieldSchubertExtreme_lift D m hm K s e _ (𝟙 _)
  exact ⟨z,(cancel_mono j).mp (by rw [Category.assoc,hz,Category.comp_id,Category.id_comp]),hz⟩

def quotientFieldSchubertExtremeIso :
    L.quotientFieldFlagSchubertReceiver D m hm K s (prefixReferences e)
      (fun ia => finrank K (s.get ia.1) - SchubertPivot.rankCount (Fin.revPerm (n := N)) ia.2.val (finrank K (s.get ia.1)) + 1) ≅
        L.quotientFieldFiniteFlagSpace D m hm K s := by
  letI := L.quotientFieldSchubertExtreme_isIso D m hm K s e
  exact asIso (L.quotientFieldFlagSchubertInclusion D m hm K s (prefixReferences e) _)

/-- Both arrows retain the reverse-receiver inclusion. -/
theorem quotientFieldSchubertExtremeIso_triangles :
    (L.quotientFieldSchubertExtremeIso D m hm K s e).hom =
      L.quotientFieldFlagSchubertInclusion D m hm K s (prefixReferences e)
        (fun ia => finrank K (s.get ia.1) - SchubertPivot.rankCount (Fin.revPerm (n := N)) ia.2.val (finrank K (s.get ia.1)) + 1) ∧
    (L.quotientFieldSchubertExtremeIso D m hm K s e).inv ≫
      L.quotientFieldFlagSchubertInclusion D m hm K s (prefixReferences e)
        (fun ia => finrank K (s.get ia.1) - SchubertPivot.rankCount (Fin.revPerm (n := N)) ia.2.val (finrank K (s.get ia.1)) + 1) = 𝟙 _ :=
  ⟨rfl,(L.quotientFieldSchubertExtremeIso D m hm K s e).inv_hom_id⟩

/-- Its entire kernel is zero, not merely nilpotent or radical-zero. -/
theorem quotientFieldSchubertExtreme_kernel :
    (L.quotientFieldFlagSchubertInclusion D m hm K s (prefixReferences e)
      (fun ia => finrank K (s.get ia.1) - SchubertPivot.rankCount (Fin.revPerm (n := N)) ia.2.val (finrank K (s.get ia.1)) + 1)).left.ker = ⊥ := by
  letI := L.quotientFieldSchubertExtreme_isIso D m hm K s e
  exact Scheme.Hom.ker_eq_bot_of_isIso _

/-- ANY whole finite union containing the reverse label has ZERO whole ideal in same Z. -/
theorem quotientFieldSchubertUnion_extreme_ideal (E : Finset (Equiv.Perm (Fin N)))
    (h : (Fin.revPerm (n := N)) ∈ E) : L.quotientFieldSchubertUnionIdeal D m hm K s e E = ⊥ := by
  apply le_antisymm _ bot_le
  rw [← L.quotientFieldSchubertExtreme_kernel D m hm K s e]
  exact iInf_le_of_le (Fin.revPerm (n := N)) (iInf_le_of_le h le_rfl)

/-- The union inclusion itself is an Iso, without reducing same Z. -/
theorem quotientFieldSchubertUnion_extreme_isIso (E : Finset (Equiv.Perm (Fin N)))
    (h : (Fin.revPerm (n := N)) ∈ E) : IsIso (L.quotientFieldSchubertUnionInclusion D m hm K s e E) := by
  let j := L.quotientFieldSchubertUnionInclusion D m hm K s e E
  letI : IsClosedImmersion j.left := L.quotientFieldSchubertUnionInclusion_closed D m hm K s e E
  letI : Mono j := Over.mono_of_mono_left _
  let x : L.quotientFieldFiniteFlagSpace D m hm K s ⟶ L.quotientFieldFiniteFlagSpace D m hm K s := 𝟙 _
  have hk : L.quotientFieldSchubertUnionIdeal D m hm K s e E ≤ x.left.ker := by
    rw [L.quotientFieldSchubertUnion_extreme_ideal D m hm K s e E h]
    exact bot_le
  obtain ⟨z,hz,_⟩ := (L.quotientFieldSchubertUnion_lift_iff D m hm K s e E _ x).mpr hk
  exact ⟨z,(cancel_mono j).mp (by rw [Category.assoc,hz,Category.comp_id,Category.id_comp]),hz⟩

def quotientFieldSchubertUnionExtremeIso (E : Finset (Equiv.Perm (Fin N))) (h : (Fin.revPerm (n := N)) ∈ E) :
    L.quotientFieldSchubertUnion D m hm K s e E ≅ L.quotientFieldFiniteFlagSpace D m hm K s := by
  letI := L.quotientFieldSchubertUnion_extreme_isIso D m hm K s e E h
  exact asIso (L.quotientFieldSchubertUnionInclusion D m hm K s e E)

theorem quotientFieldSchubertUnionExtremeIso_triangles (E : Finset (Equiv.Perm (Fin N)))
    (h : (Fin.revPerm (n := N)) ∈ E) :
    (L.quotientFieldSchubertUnionExtremeIso D m hm K s e E h).hom =
      L.quotientFieldSchubertUnionInclusion D m hm K s e E ∧
    (L.quotientFieldSchubertUnionExtremeIso D m hm K s e E h).inv ≫
      L.quotientFieldSchubertUnionInclusion D m hm K s e E = 𝟙 _ :=
  ⟨rfl,(L.quotientFieldSchubertUnionExtremeIso D m hm K s e E h).inv_hom_id⟩

/-- The LAST initial whole union has the ZERO ideal of same Z. -/
theorem quotientFieldSchubertInitialUnion_ideal_zero :
    L.quotientFieldSchubertUnionIdeal D m hm K s e
      (SchubertPivot.rankInitialLabels (Fintype.card (Equiv.Perm (Fin N)))) = ⊥ := by
  apply L.quotientFieldSchubertUnion_extreme_ideal D m hm K s e
  rw [SchubertPivot.rankInitialLabels_full]
  exact Finset.mem_univ _

/-- The exhausted finite initial closed system ends at the same Z. -/
def quotientFieldSchubertInitialUnionTopIso :
    L.quotientFieldSchubertUnion D m hm K s e
      (SchubertPivot.rankInitialLabels (Fintype.card (Equiv.Perm (Fin N)))) ≅
        L.quotientFieldFiniteFlagSpace D m hm K s :=
  L.quotientFieldSchubertUnionExtremeIso D m hm K s e _
    (by rw [SchubertPivot.rankInitialLabels_full]; exact Finset.mem_univ _)

/-- Both exhausted-system arrows retain the LAST union inclusion. -/
theorem quotientFieldSchubertInitialUnionTopIso_triangles :
    (L.quotientFieldSchubertInitialUnionTopIso D m hm K s e).hom =
      L.quotientFieldSchubertUnionInclusion D m hm K s e
        (SchubertPivot.rankInitialLabels (Fintype.card (Equiv.Perm (Fin N)))) ∧
    (L.quotientFieldSchubertInitialUnionTopIso D m hm K s e).inv ≫
      L.quotientFieldSchubertUnionInclusion D m hm K s e
        (SchubertPivot.rankInitialLabels (Fintype.card (Equiv.Perm (Fin N)))) = 𝟙 _ :=
  ⟨rfl,(L.quotientFieldSchubertInitialUnionTopIso D m hm K s e).inv_hom_id⟩

/-- Same chosen Borel supplies basis and references, with both exhaustive inclusion endpoints. -/
theorem quotientFieldBorelSchubert_exhaustion :
    ∃ N : ℕ, ∃ e : Basis (Fin N) K (L.quotientFieldBorelLineIndex D m hm K → K),
      (∀ a : Fin (N+1), SchubertPrefix.space e a.val ∈ L.quotientFieldBorelChevalleyFlag D m hm K) ∧
      IsIso (L.quotientFieldFlagSchubertInclusion D m hm K s (prefixReferences e)
        (fun ia => finrank K (s.get ia.1) - SchubertPivot.rankCount (Fin.revPerm (n := N)) ia.2.val (finrank K (s.get ia.1)) + 1)) ∧
      IsIso (L.quotientFieldSchubertUnionInclusion D m hm K s e Finset.univ) ∧
      IsIso (L.quotientFieldSchubertUnionInclusion D m hm K s e
        (SchubertPivot.rankInitialLabels (Fintype.card (Equiv.Perm (Fin N))))) := by
  obtain ⟨N,e,he⟩ := L.quotientFieldBorelSchubertPrefix_basis D m hm K
  exact ⟨N,e,he,L.quotientFieldSchubertExtreme_isIso D m hm K s e,
    L.quotientFieldSchubertUnion_extreme_isIso D m hm K s e _ (Finset.mem_univ _),
    L.quotientFieldSchubertUnion_extreme_isIso D m hm K s e _
      (by rw [SchubertPivot.rankInitialLabels_full]; exact Finset.mem_univ _)⟩
end LocalDensityMass.BasedLattice
