import LocalDensityMass.Foundations.FlagVarieties.SchubertCells.FlagSchubertStageIncidence
import LocalDensityMass.Foundations.FlagVarieties.SchubertCells.FlagSchubertGlobal

/-! Whole chart-index comparisons for the own-rank moving flags.
No pivot open, inverse affine-cell classifier or fixed point is asserted. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module TensorProduct
open MonoidalCategory CartesianMonoidalCategory
open scoped BigOperators TensorProduct
universe u
namespace LocalDensityMass.SchubertChartIndex
attribute [local instance] Over.cartesianMonoidalCategory
open SubspaceGraphChart SchubertNormalization SchubertStageIncidence
variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]
  {I J I' J' : Type} [Fintype I] [Fintype J] [Fintype I'] [Fintype J']
  [DecidableEq I] [DecidableEq J] [DecidableEq I'] [DecidableEq J']
  (b : Basis (I ⊕ J) k V) (eI : I ≃ I') (eJ : J ≃ J')
  (T : Type u) [CommRing T] [Algebra k T]

/-- Split basis with both finite block labels relabeled. -/
def relabelBasis : Basis (I' ⊕ J') k V := b.reindex (Equiv.sumCongr eI eJ)

/-- Whole scalar coordinates of that same basis, in the tensor carrier. -/
theorem relabelBasis_repr (z : T ⊗[k] V) (i : I' ⊕ J') :
    ((relabelBasis b eI eJ).baseChange T).repr z i =
      (b.baseChange T).repr z ((Equiv.sumCongr eI eJ).symm i) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,Finsupp.add_apply,hx,hy]
  | tmul c v => simp [relabelBasis,Basis.baseChange_repr_tmul,Basis.repr_reindex_apply]

/-- Relabeling preserves the whole old graph, over every commutative coefficient algebra. -/
theorem scalarGraph_relabel (A : Matrix J I T) :
    scalarGraph (relabelBasis b eI eJ) T (A.submatrix eJ.symm eI.symm) = scalarGraph b T A := by
  ext z
  simp only [mem_scalarGraph,relabelBasis_repr,Equiv.sumCongr_symm,Equiv.sumCongr_apply,
    Sum.map_inl,Sum.map_inr,Matrix.submatrix_apply]
  have hs (j : J') : (∑ i : I', A (eJ.symm j) (eI.symm i) * (b.baseChange T).repr z (Sum.inl (eI.symm i))) =
      ∑ i : I, A (eJ.symm j) i * (b.baseChange T).repr z (Sum.inl i) := by
    exact Fintype.sum_equiv eI.symm _ _ (fun i => rfl)
  simp only [hs]
  constructor
  · intro h j
    simpa only [eJ.symm_apply_apply] using h (eJ j)
  · intro h j; exact h (eJ.symm j)

/-- The regular point obtained by relabeling of its section-ring coordinates. -/
def relabelPoint {X : Over (NaiveOrthogonal.Base (A := k))} (q : X ⟶ object k I J) :
    X ⟶ object k I' J' := point X ((coordinates q).submatrix eJ.symm eI.symm)

/-- Its coordinates are the relabeled OLD matrix, on every Scheme. -/
theorem relabelPoint_coordinates {X : Over (NaiveOrthogonal.Base (A := k))} (q : X ⟶ object k I J) :
    coordinates (relabelPoint eI eJ q) = (coordinates q).submatrix eJ.symm eI.symm :=
  point_coordinates _ _

variable (d : Basis (I' ⊕ J') k V)

/-- Receiving coordinates after the OLD whole embedding. -/
def changeChartIndex (A : Matrix J I T) : (I → T) →ₗ[T] (I' → T) :=
  (scalarRetraction d T).comp (scalarEmbedding b T A)

/-- Whole graph equality supplies the mixed-index source-frame factor. -/
theorem changeChartIndex_factor (A : Matrix J I T) (B : Matrix J' I' T)
    (h : scalarGraph b T A = scalarGraph d T B) :
    (scalarEmbedding d T B).comp (changeChartIndex b T d A) = scalarEmbedding b T A := by
  apply LinearMap.ext
  intro x
  have hx : scalarEmbedding b T A x ∈ scalarGraph d T B := by
    rw [← h,← scalarEmbedding_range]; exact ⟨x,rfl⟩
  rw [← scalarEmbedding_range] at hx
  obtain ⟨y,hy⟩ := hx
  change scalarEmbedding d T B (scalarRetraction d T (scalarEmbedding b T A x)) = _
  rw [← hy]
  have hr := congrArg (fun f => f y) (scalarEmbedding_retraction d T B)
  change scalarRetraction d T (scalarEmbedding d T B y) = y at hr
  rw [hr]

/-- Opposite coordinates are inverse, including zero coefficient rings. -/
theorem changeChartIndex_inverse (A : Matrix J I T) (B : Matrix J' I' T)
    (h : scalarGraph b T A = scalarGraph d T B) :
    (changeChartIndex d T b B).comp (changeChartIndex b T d A) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  change scalarRetraction b T (scalarEmbedding d T B (changeChartIndex b T d A x)) = x
  have hf := congrArg (fun f => f x) (changeChartIndex_factor b T d A B h)
  change scalarEmbedding d T B (changeChartIndex b T d A x) = scalarEmbedding b T A x at hf
  rw [hf]
  exact congrArg (fun f => f x) (scalarEmbedding_retraction b T A)

/-- Whole Iso, with receiving coordinates in both directions. -/
def chartIndexEquiv (A : Matrix J I T) (B : Matrix J' I' T)
    (h : scalarGraph b T A = scalarGraph d T B) : (I → T) ≃ₗ[T] (I' → T) where
  toLinearMap := changeChartIndex b T d A
  invFun := changeChartIndex d T b B
  left_inv x := congrArg (fun f => f x) (changeChartIndex_inverse b T d A B h)
  right_inv x := congrArg (fun f => f x) (changeChartIndex_inverse d T b B A h.symm)

/-- Whole Iso between OLD graph presentations with different finite labels. -/
def sheafSourceIso (A : Matrix J I T) (B : Matrix J' I' T)
    (h : scalarGraph b T A = scalarGraph d T B) : graphSheaf (I := I) T ≅ graphSheaf (I := I') T :=
  (tilde.functor (CommRingCat.of T)).mapIso (chartIndexEquiv b T d A B h).toModuleIso

/-- This comparison retains the whole inclusion triangle. -/
theorem sheafSourceIso_triangle (A : Matrix J I T) (B : Matrix J' I' T)
    (h : scalarGraph b T A = scalarGraph d T B) :
    (sheafSourceIso b T d A B h).hom ≫ graphSheafInclusion d T B = graphSheafInclusion b T A := by
  have he : ModuleCat.ofHom (changeChartIndex b T d A) ≫ ModuleCat.ofHom (scalarEmbedding d T B) =
      ModuleCat.ofHom (scalarEmbedding b T A) := by
    apply ModuleCat.hom_ext
    exact changeChartIndex_factor b T d A B h
  exact ((tilde.functor (CommRingCat.of T)).map_comp _ _).symm.trans
    (congrArg (fun f => (tilde.functor (CommRingCat.of T)).map f) he)

/-- The same affine source has its new-label OLD universal presentation. -/
theorem affinePresentation_relabel
    (M : (Spec (CommRingCat.of T)).Modules) (i : M ⟶ carrierSheaf (k := k) (V := V) T)
    (q : NaiveOrthogonal.affineTest (A := k) T ⟶ object k I J)
    (hq : AffineUniversalPresentation T b M i q) :
    AffineUniversalPresentation T (relabelBasis b eI eJ) M i (relabelPoint eI eJ q) := by
  obtain ⟨s,hs⟩ := affineUniversalPresentation_graph T b M i q hq
  let A := (coordinates q).map (NaiveOrthogonal.affineGlobalEquiv (A := k) T)
  let B := (coordinates (relabelPoint eI eJ q)).map (NaiveOrthogonal.affineGlobalEquiv (A := k) T)
  have hB : B = A.submatrix eJ.symm eI.symm := by
    change (coordinates (relabelPoint eI eJ q)).map _ = _
    rw [relabelPoint_coordinates]
    rfl
  have hgraph : scalarGraph b T A = scalarGraph (relabelBasis b eI eJ) T B := by
    rw [hB]; exact (scalarGraph_relabel b eI eJ T A).symm
  apply (affineUniversalPresentation_iff_graph _ _ _ _).mpr
  refine ⟨s ≪≫ sheafSourceIso b T (relabelBasis b eI eJ) A B hgraph,?_⟩
  change (s.hom ≫ (sheafSourceIso b T (relabelBasis b eI eJ) A B hgraph).hom) ≫ _ = _
  rw [Category.assoc,sheafSourceIso_triangle]
  exact hs

/-- The derived classifier of the relabeled quotient family is the exact relabeled chart composite. -/
theorem reindexFamily_classifier (d : Basis (I' ⊕ J') k V)
    (q : NaiveOrthogonal.affineTest (A := k) T ⟶ object k I J) :
    nativeQuotientFamilyClassifier d
      (reindexFamily eJ (nativeUniversalQuotientFamily (q ≫ basisGluedChartOver b))) =
        relabelPoint eI eJ q ≫ basisGluedChartOver (relabelBasis b eI eJ) := by
  let v := q ≫ basisGluedChartOver b
  apply nativeFamily_classifyingMap_unique _ _ _ _ (nativeQuotientFamilyClassifier_presented d _) ?_
  intro x
  let R := CommAlgCat.of k T
  have hq := nativeUniversalInclusion_presentation v (𝟙 _) b q (Category.id_comp _)
  refine ⟨R,𝟙 _,inferInstance,⟨x,rfl⟩,relabelBasis b eI eJ,relabelPoint eI eJ q,?_,Category.id_comp _⟩
  exact affinePresentation_relabel b eI eJ T _ _ q hq

/-- Chart relabeling commutes with every Scheme test. -/
theorem relabelPoint_test {X Y : Over (NaiveOrthogonal.Base (A := k))}
    (f : X ⟶ Y) (q : Y ⟶ object k I J) :
    relabelPoint eI eJ (f ≫ q) = f ≫ relabelPoint eI eJ q := by
  apply SubspaceGraphChart.hom_ext
  rw [relabelPoint_coordinates,coordinates_precompose,coordinates_precompose,relabelPoint_coordinates]
  rfl

variable {I'' J'' : Type} [Fintype I''] [Fintype J''] [DecidableEq I''] [DecidableEq J'']
  (c : Basis (I'' ⊕ J'') k V)

/-- Whole equal source graphs with different labels give the rectangular matrix factor. -/
theorem incidence_source_factor (A : Matrix J I T) (B : Matrix J' I' T)
    (h : scalarGraph b T A = scalarGraph d T B) :
    incidenceMatrix b c A 0 = incidenceMatrix d c B 0 * LinearMap.toMatrix' (changeChartIndex b T d A) := by
  rw [incidenceMatrix_eq_toMatrix_at,incidenceMatrix_eq_toMatrix_at,← LinearMap.toMatrix'_comp]
  apply congrArg LinearMap.toMatrix'
  rw [LinearMap.comp_assoc,changeChartIndex_factor b T d A B h]

/-- Opposite rectangular factors preserve whole minor ideals over every ring. -/
theorem incidence_source_ideal (A : Matrix J I T) (B : Matrix J' I' T)
    (h : scalarGraph b T A = scalarGraph d T B) (p : ℕ) :
    DeterminantalRank.ideal (incidenceMatrix b c A 0) p =
      DeterminantalRank.ideal (incidenceMatrix d c B 0) p := by
  apply le_antisymm
  · rw [incidence_source_factor b T d c A B h]
    simpa only [Matrix.one_mul] using DeterminantalRank.ideal_sandwich_le
      (incidenceMatrix d c B 0) (1 : Matrix J'' J'' T) (LinearMap.toMatrix' (changeChartIndex b T d A)) p
  · rw [incidence_source_factor d T b c B A h.symm]
    simpa only [Matrix.one_mul] using DeterminantalRank.ideal_sandwich_le
      (incidenceMatrix b c A 0) (1 : Matrix J'' J'' T) (LinearMap.toMatrix' (changeChartIndex d T b B)) p

/-- Exact OLD whole incidence ideals agree after source-index relabeling. -/
theorem incidence_relabel_ideal (A : Matrix J I T) (p : ℕ) :
    DeterminantalRank.ideal
      (incidenceMatrix (relabelBasis b eI eJ) c (A.submatrix eJ.symm eI.symm) 0) p =
        DeterminantalRank.ideal (incidenceMatrix b c A 0) p :=
  incidence_source_ideal _ T b c _ _ (scalarGraph_relabel b eI eJ T A) p

/-- The NEW own-rank global receiver has the OLD whole minor criterion on every Scheme. -/
theorem relabel_global_lift_iff (p : ℕ) (X : Over (NaiveOrthogonal.Base (A := k)))
    (q : X ⟶ object k I J) :
    (∃! z : X ⟶ schubertGluedOver (I := I') (J := J') c p,
      z ≫ schubertGluedInclusionOver c p = relabelPoint eI eJ q ≫ basisGluedChartOver (relabelBasis b eI eJ)) ↔
        ∀ (r : Fin p → J'') (t : Fin p → I), ((incidenceMatrix b c (coordinates q) 0).submatrix r t).det = 0 := by
  rw [schubertGlued_lift_iff c p (relabelBasis b eI eJ),relabelPoint_coordinates,
    ← DeterminantalRank.ideal_eq_bot_iff,incidence_relabel_ideal b eI eJ _ c,
    DeterminantalRank.ideal_eq_bot_iff]

variable {n : ℕ} (e : Basis (Fin n) k V) (w : Equiv.Perm (Fin n)) (W : Submodule k V)

/-- The stage rank supplies the finite column-label equivalence internally. -/
def columnRankEquiv : SchubertPivot.column (n := n) (finrank k W) ≃ Fin (finrank k W) := by
  letI := Module.Finite.of_basis e
  have he := finrank_eq_card_basis e
  have hl : finrank k W ≤ n := by simpa only [he,Fintype.card_fin] using Submodule.finrank_le W
  exact SchubertPivot.prefixEquiv ⟨finrank k W,by omega⟩

/-- Own-rank chart basis in the same tensor carrier. -/
def ownRankBasis : Basis (Fin (finrank k W) ⊕ Fin (finrank k (complement W))) k V :=
  relabelBasis (pivotBasis e w (finrank k W)) (columnRankEquiv e W) (suffixRankEquiv e W)

/-- The regular own-rank chart point of the normalized columns. -/
def ownRankPoint (L : Matrix (Fin n) (Fin n) T) :
    NaiveOrthogonal.affineTest (A := k) T ⟶ object k (Fin (finrank k W)) (Fin (finrank k (complement W))) :=
  relabelPoint (columnRankEquiv e W) (suffixRankEquiv e W) (affinePoint (k := k) T L (finrank k W))

/-- The derived own-rank family classifier is its exact old own-rank chart composite. -/
theorem ownRankFamily_classifier (L : Matrix (Fin n) (Fin n) T)
    (d : Basis (Fin (finrank k W) ⊕ Fin (finrank k (complement W))) k V) :
    nativeQuotientFamilyClassifier d (ownRankFamily e T w L W) =
      ownRankPoint T e W L ≫ basisGluedChartOver (ownRankBasis e w W) :=
  reindexFamily_classifier (pivotBasis e w (finrank k W)) (columnRankEquiv e W) (suffixRankEquiv e W) T d _

/-- Every receiving Scheme retains that whole own-rank chart map and classifier. -/
theorem ownRankFamily_classifier_test (L : Matrix (Fin n) (Fin n) T)
    (d : Basis (Fin (finrank k W) ⊕ Fin (finrank k (complement W))) k V)
    {X : Over (NaiveOrthogonal.Base (A := k))} (f : X ⟶ NaiveOrthogonal.affineTest (A := k) T) :
    nativeQuotientFamilyClassifier d (nativeQuotientFamilyPullback d f (ownRankFamily e T w L W)) =
      f ≫ ownRankPoint T e W L ≫ basisGluedChartOver (ownRankBasis e w W) := by
  rw [nativeQuotientFamilyClassifier_pullback,ownRankFamily_classifier]

/-- The OLD section-ring Iso is the affine identity's coordinate map. -/
theorem affine_identity_coordinates :
    NaiveOrthogonal.affineOverHomEquiv T (NaiveOrthogonal.affineTest (A := k) T) (𝟙 _) =
      (NaiveOrthogonal.affineGlobalEquiv (A := k) T).symm.toAlgHom := by
  apply AlgHom.ext
  intro x
  change (NaiveOrthogonal.globalHomEquiv (Spec (CommRingCat.of T)) (CommRingCat.of T) (𝟙 _)) x = _
  rw [NaiveOrthogonal.globalHomEquiv_eq,Scheme.Hom.id_appTop,Category.comp_id]
  rfl

/-- Every Scheme test evaluates the normalized coefficients by its algebra map. -/
theorem affinePoint_coordinates_test (L : Matrix (Fin n) (Fin n) T) (b : ℕ)
    {X : Over (NaiveOrthogonal.Base (A := k))} (f : X ⟶ NaiveOrthogonal.affineTest (A := k) T) :
    coordinates (f ≫ affinePoint (k := k) T L b) =
      (normalized L b).map (NaiveOrthogonal.affineOverHomEquiv T X f) := by
  have hf := NaiveOrthogonal.affineOverHomEquiv_comp T f (𝟙 _)
  have hid : f ≫ 𝟙 (NaiveOrthogonal.affineTest (A := k) T) = f := Category.comp_id f
  have he := (congrArg (fun g : X ⟶ NaiveOrthogonal.affineTest (A := k) T =>
    NaiveOrthogonal.affineOverHomEquiv T X g) hid).symm.trans hf
  have hfinal := he.trans (congrArg
    (fun φ : T →ₐ[k] NaiveOrthogonal.globalRing (NaiveOrthogonal.affineTest (A := k) T) =>
      (NaiveOrthogonal.globalPullback f).comp φ) (affine_identity_coordinates T))
  rw [coordinates_precompose,affinePoint,point_coordinates]
  ext j i
  exact (congrArg (fun φ => φ (normalized L b j i)) hfinal).symm

/-- Exact whole prefix-rank receiver criterion for the derived own-rank family on every Scheme. -/
theorem ownRank_prefix_lift_iff (L : Matrix (Fin n) (Fin n) T)
    (hup : ∀ i j, i < j → L i j = 0) (hd : ∀ i, L i i = 1)
    (a p : ℕ) (c : Basis (I'' ⊕ J'') k V) (hc : leftSpace c = SchubertPrefix.space e a)
    (d : Basis (Fin (finrank k W) ⊕ Fin (finrank k (complement W))) k V)
    (X : Over (NaiveOrthogonal.Base (A := k))) (f : X ⟶ NaiveOrthogonal.affineTest (A := k) T) :
    (∃! z : X ⟶ schubertGluedOver (I := Fin (finrank k W))
        (J := Fin (finrank k (complement W))) c p,
      z ≫ schubertGluedInclusionOver c p =
        nativeQuotientFamilyClassifier d (nativeQuotientFamilyPullback d f (ownRankFamily e T w L W))) ↔
      DeterminantalRank.ideal (SchubertPivot.block L w a (finrank k W)) p ≤
        RingHom.ker (NaiveOrthogonal.affineOverHomEquiv T X f).toRingHom := by
  let q := f ≫ affinePoint (k := k) T L (finrank k W)
  have hcl : nativeQuotientFamilyClassifier d (nativeQuotientFamilyPullback d f (ownRankFamily e T w L W)) =
      relabelPoint (columnRankEquiv e W) (suffixRankEquiv e W) q ≫ basisGluedChartOver (ownRankBasis e w W) := by
    rw [ownRankFamily_classifier_test,relabelPoint_test]
    exact (Category.assoc _ _ _).symm
  rw [hcl]
  refine (relabel_global_lift_iff (pivotBasis e w (finrank k W))
    (columnRankEquiv e W) (suffixRankEquiv e W) c p X q).trans ?_
  let φ := NaiveOrthogonal.affineOverHomEquiv T X f
  have hq : coordinates q = (normalized L (finrank k W)).map φ := affinePoint_coordinates_test T L _ f
  rw [hq]
  have hm : incidenceMatrix (pivotBasis e w (finrank k W)) c ((normalized L (finrank k W)).map φ) 0 =
      (incidenceMatrix (pivotBasis e w (finrank k W)) c (normalized L (finrank k W)) 0).map φ := by
    have hz : (0 : Matrix J'' I'' T).map φ = 0 := by
      ext j i; exact map_zero φ
    exact ((incidenceMatrix_map (pivotBasis e w (finrank k W)) c φ (normalized L (finrank k W)) 0).trans
      (congrArg (fun B => incidenceMatrix (pivotBasis e w (finrank k W)) c ((normalized L (finrank k W)).map φ) B) hz)).symm
  rw [hm]
  refine (DeterminantalRank.ideal_le_ker_iff φ.toRingHom
    (incidenceMatrix (pivotBasis e w (finrank k W)) c (normalized L (finrank k W)) 0) p).symm.trans ?_
  have hr := schubertMinor_reference_ideal (pivotBasis e w (finrank k W)) c (SchubertPrefix.basis e a)
    (normalized L (finrank k W)) 0 0
    (scalarGraph_zero_reference c (SchubertPrefix.basis e a) (hc.trans (SchubertPrefix.leftSpace_basis e a).symm)) p
  exact Iff.of_eq (congrArg (fun J : Ideal T => J ≤ RingHom.ker φ.toRingHom)
    (hr.trans (incidence_block_ideal e T w L hup hd a (finrank k W) p)))

/-- Finite prefix-reference list, including both endpoint subspaces. -/
def prefixReferences : List (Submodule k V) := List.ofFn (fun a : Fin (n+1) => SchubertPrefix.space e a.val)

/-- The list reference is the coordinate prefix at its cutoff. -/
theorem prefixReferences_get (a : Fin (prefixReferences e).length) :
    (prefixReferences e).get a = SchubertPrefix.space e a.val := by
  exact List.get_ofFn (fun a : Fin (n+1) => SchubertPrefix.space e a.val) a

end LocalDensityMass.SchubertChartIndex

namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory
open SchubertChartIndex SchubertStageIncidence SubspaceGraphChart
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CharZero A]
  [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ) (m : ℕ)
  (hm : L.geometricDilatationStage_identityDefect D 0 ≤ m)
attribute [local instance] graphChartCentralQGroup graphChartCentralQAffine graphChartCentralQFT
variable (K : Type u) [Field K] [Algebra κ K] [IsAlgClosed K]
attribute [local instance] graphChartFieldQGroup graphChartFieldQAffine graphChartFieldQFT
variable {N : ℕ} (e : Basis (Fin N) K (L.quotientFieldBorelLineIndex D m hm K → K))
  (w : Equiv.Perm (Fin N))
  (s : List (Submodule K (L.quotientFieldBorelLineIndex D m hm K → K)))

/-- The OLD whole pivot quotient factors through the simultaneous rank receiver.
Every receiving Scheme is permitted. No radical, reducedness, rank or incidence certificate is supplied. -/
theorem quotientFieldSchubertQuotientFlag_prefix_lift
    (hs : s.Pairwise (· ≤ ·)) {X : Over (NaiveOrthogonal.Base (A := K))}
    (f : X ⟶ SchubertPivot.quotientObject K w) :
    ∃! z : X ⟶ L.quotientFieldFlagSchubertReceiver D m hm K s (prefixReferences e)
      (fun ia => finrank K (s.get ia.1) - SchubertPivot.rankCount w ia.2.val (finrank K (s.get ia.1)) + 1),
      z ≫ L.quotientFieldFlagSchubertInclusion D m hm K s (prefixReferences e)
        (fun ia => finrank K (s.get ia.1) - SchubertPivot.rankCount w ia.2.val (finrank K (s.get ia.1)) + 1) =
          f ≫ L.quotientFieldSchubertQuotientFlag D m hm K e w s hs := by
  let T := MvPolynomial (SchubertPivot.lowerIndex N) K
  let g : X ⟶ NaiveOrthogonal.affineTest (A := K) T := f ≫ SchubertPivot.quotientInclusion K w
  have hq : ∃! z : X ⟶ SchubertPivot.quotientObject K w, z ≫ SchubertPivot.quotientInclusion K w = g := by
    letI := SchubertPivot.quotientInclusion_closed K w
    letI : Mono (SchubertPivot.quotientInclusion K w) := Over.mono_of_mono_left _
    exact ⟨f,rfl,fun z hz => (cancel_mono (SchubertPivot.quotientInclusion K w)).mp hz⟩
  have hminor := (SchubertPivot.quotient_lift_iff K w X g).mp hq
  apply (L.quotientFieldFlagSchubert_lift_iff D m hm K s (prefixReferences e) _ X _).mpr
  intro ia
  let W := s.get ia.1
  let U := (prefixReferences e).get ia.2
  let p := finrank K W - SchubertPivot.rankCount w ia.2.val (finrank K W) + 1
  let d := L.quotientFieldSubspaceGraphBasis D m hm K W
  let c := L.quotientFieldSubspaceGraphBasis D m hm K U
  have hc : leftSpace c = SchubertPrefix.space e ia.2.val :=
    (adaptedBasis_leftSpace U).trans (prefixReferences_get e ia.2)
  have hW : finrank K W ≤ N := by
    have he := finrank_eq_card_basis e
    simpa only [he,Fintype.card_fin] using Submodule.finrank_le W
  let a : Fin (N+1) := ⟨ia.2.val,by simpa [prefixReferences] using ia.2.isLt⟩
  let b : Fin (N+1) := ⟨finrank K W,by omega⟩
  have hvan : DeterminantalRank.ideal (SchubertPivot.block (SchubertPivot.universalLower K N) w ia.2.val (finrank K W)) p ≤
      RingHom.ker (NaiveOrthogonal.affineOverHomEquiv T X g).toRingHom :=
    (DeterminantalRank.ideal_le_ker_iff _ _ _).mpr (hminor a b)
  have ht := (ownRank_prefix_lift_iff T e w W (SchubertPivot.universalLower K N)
    (SchubertPivot.universalLower_upper K N) (SchubertPivot.universalLower_diag K N)
    ia.2.val p c hc d X g).mpr hvan
  have he := L.quotientFieldSchubertMovingFlag_test D m hm K e T w (SchubertPivot.universalLower K N) s hs
    (SchubertPivot.universalLower_upper K N) (SchubertPivot.universalLower_diag K N) g ia.1
  have hh : (f ≫ L.quotientFieldSchubertQuotientFlag D m hm K e w s hs) ≫
      L.quotientFieldFiniteFlagProjection D m hm K s ia.1 =
      nativeQuotientFamilyClassifier d (nativeQuotientFamilyPullback d g (ownRankFamily e T w (SchubertPivot.universalLower K N) W)) := by
    exact (Category.assoc _ _ _).trans he
  rw [hh]
  exact ht

/-- Regular factor from the same old whole quotient into the whole rank receiver. -/
def quotientFieldSchubertQuotientToPrefix (hs : s.Pairwise (· ≤ ·)) :
    SchubertPivot.quotientObject K w ⟶ L.quotientFieldFlagSchubertReceiver D m hm K s (prefixReferences e)
      (fun ia => finrank K (s.get ia.1) - SchubertPivot.rankCount w ia.2.val (finrank K (s.get ia.1)) + 1) :=
  (L.quotientFieldSchubertQuotientFlag_prefix_lift D m hm K e w s hs (𝟙 _)).choose

/-- The factor retains the map into same Z. -/
theorem quotientFieldSchubertQuotientToPrefix_triangle (hs : s.Pairwise (· ≤ ·)) :
    L.quotientFieldSchubertQuotientToPrefix D m hm K e w s hs ≫
      L.quotientFieldFlagSchubertInclusion D m hm K s (prefixReferences e)
        (fun ia => finrank K (s.get ia.1) - SchubertPivot.rankCount w ia.2.val (finrank K (s.get ia.1)) + 1) =
          L.quotientFieldSchubertQuotientFlag D m hm K e w s hs := by
  simpa only [quotientFieldSchubertQuotientToPrefix,Category.id_comp] using
    (L.quotientFieldSchubertQuotientFlag_prefix_lift D m hm K e w s hs (𝟙 _)).choose_spec.1

/-- The inversion coordinates factor uniquely through that same whole receiver on every Scheme. -/
theorem quotientFieldSchubertInversionFlag_prefix_lift
    (hs : s.Pairwise (· ≤ ·)) {X : Over (NaiveOrthogonal.Base (A := K))}
    (f : X ⟶ AffineEtaleReduction.affine (A := K) (MvPolynomial (SchubertPivot.inversionIndex w) K)) :
    ∃! z : X ⟶ L.quotientFieldFlagSchubertReceiver D m hm K s (prefixReferences e)
      (fun ia => finrank K (s.get ia.1) - SchubertPivot.rankCount w ia.2.val (finrank K (s.get ia.1)) + 1),
      z ≫ L.quotientFieldFlagSchubertInclusion D m hm K s (prefixReferences e)
        (fun ia => finrank K (s.get ia.1) - SchubertPivot.rankCount w ia.2.val (finrank K (s.get ia.1)) + 1) =
          f ≫ L.quotientFieldSchubertInversionFlag D m hm K e w s hs := by
  have h := L.quotientFieldSchubertQuotientFlag_prefix_lift D m hm K e w s hs
    (f ≫ (SchubertPivot.quotientIso K w).inv)
  have he : (f ≫ (SchubertPivot.quotientIso K w).inv) ≫
      L.quotientFieldSchubertQuotientFlag D m hm K e w s hs =
        f ≫ L.quotientFieldSchubertInversionFlag D m hm K e w s hs :=
    (Category.assoc _ _ _).trans (congrArg (fun q => f ≫ q)
      (L.quotientFieldSchubertQuotientFlag_triangle D m hm K e w s hs))
  exact he ▸ h

/-- Same chosen Borel supplies the reference basis and profile order internally.
Its OLD whole quotient maps have whole rank-receiver factors, not inverse cell classifiers. -/
theorem quotientFieldBorelSchubertQuotient_prefix_lifts :
    ∃ N : ℕ, ∃ e : Basis (Fin N) K (L.quotientFieldBorelLineIndex D m hm K → K),
      (∀ a : Fin (N+1), SchubertPrefix.space e a.val ∈ L.quotientFieldBorelChevalleyFlag D m hm K) ∧
      ∃ hs : (L.quotientFieldBorelChevalleyFlag D m hm K).Pairwise (· ≤ ·),
        ∀ (w : Equiv.Perm (Fin N)) (X : Over (NaiveOrthogonal.Base (A := K)))
          (f : X ⟶ SchubertPivot.quotientObject K w),
          ∃! z : X ⟶ L.quotientFieldFlagSchubertReceiver D m hm K
            (L.quotientFieldBorelChevalleyFlag D m hm K) (prefixReferences e)
            (fun ia => finrank K ((L.quotientFieldBorelChevalleyFlag D m hm K).get ia.1) -
              SchubertPivot.rankCount w ia.2.val (finrank K ((L.quotientFieldBorelChevalleyFlag D m hm K).get ia.1)) + 1),
            z ≫ L.quotientFieldFlagSchubertInclusion D m hm K
              (L.quotientFieldBorelChevalleyFlag D m hm K) (prefixReferences e)
              (fun ia => finrank K ((L.quotientFieldBorelChevalleyFlag D m hm K).get ia.1) -
                SchubertPivot.rankCount w ia.2.val (finrank K ((L.quotientFieldBorelChevalleyFlag D m hm K).get ia.1)) + 1) =
                  f ≫ L.quotientFieldSchubertQuotientFlag D m hm K e w
                    (L.quotientFieldBorelChevalleyFlag D m hm K) hs := by
  obtain ⟨N,e,he⟩ := L.quotientFieldBorelSchubertPrefix_basis D m hm K
  have hs := L.quotientFieldCompleteFlag_ordered D m hm K _
    (CompleteFlagBasis.chain_of_character _ _ (L.quotientFieldBorelChevalleyFlag_chain D m hm K))
  exact ⟨N,e,he,hs,fun w X f => L.quotientFieldSchubertQuotientFlag_prefix_lift D m hm K e w _ hs f⟩

end LocalDensityMass.BasedLattice
