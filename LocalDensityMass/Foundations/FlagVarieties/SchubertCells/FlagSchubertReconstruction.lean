import LocalDensityMass.Foundations.FlagVarieties.SchubertCells.FlagSchubertRecovery

/-! Whole reconstruction from complete-profile receiving charts.
All coefficient algebras and Scheme tests retain their whole structure. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module TensorProduct
open MonoidalCategory CartesianMonoidalCategory
open scoped BigOperators TensorProduct
universe u
namespace LocalDensityMass.SchubertReconstruction
open SubspaceGraphChart SchubertNormalization
variable {R : Type u} [CommRing R] {I J : Type} [Fintype I] [Fintype J]
  [DecidableEq I] [DecidableEq J]

omit [DecidableEq J] in
/-- Inclusion between whole graphs in the same chart forces matrix equality. -/
theorem graph_eq_of_le (A B : Matrix J I R) (h : graph A ≤ graph B) : A = B := by
  ext j i
  have hz := h (show embedding A (Pi.single i 1) ∈ graph A from ⟨_,rfl⟩)
  have he := (mem_graph B _).mp hz j
  change A.mulVec (Pi.single i 1) j = B.mulVec (Pi.single i 1) j at he
  simpa only [Matrix.mulVec_single_one,Matrix.col_apply] using he

variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]
  (b : Basis (I ⊕ J) k V) (T : Type u) [CommRing T] [Algebra k T]

omit [DecidableEq J] in
/-- This whole same-chart rigidity holds in the tensor carrier. -/
theorem scalarGraph_eq_of_le (A B : Matrix J I T)
    (h : scalarGraph b T A ≤ scalarGraph b T B) : A = B := by
  apply graph_eq_of_le
  intro z hz
  have hx : (b.baseChange T).equivFun.symm z ∈ scalarGraph b T A := by
    change (b.baseChange T).equivFun ((b.baseChange T).equivFun.symm z) ∈ graph A
    simpa only [LinearEquiv.apply_symm_apply] using hz
  have hh := h hx
  change (b.baseChange T).equivFun ((b.baseChange T).equivFun.symm z) ∈ graph B at hh
  simpa only [LinearEquiv.apply_symm_apply] using hh

/-- Undoing the finite own-rank labels retains the same whole tensor submodule. -/
theorem scalarGraph_unrelabel {I' J' : Type} [Fintype I'] [Fintype J']
    [DecidableEq I'] [DecidableEq J'] (eI : I ≃ I') (eJ : J ≃ J') (C : Matrix J' I' T) :
    scalarGraph b T (C.submatrix eJ eI) =
      scalarGraph (SchubertChartIndex.relabelBasis b eI eJ) T C := by
  have he := SchubertChartIndex.scalarGraph_relabel b eI eJ T (C.submatrix eJ eI)
  have hm : (C.submatrix eJ eI).submatrix eJ.symm eI.symm = C := by ext i j; simp
  rw [hm] at he
  exact he.symm

variable {n l : ℕ} (e : Basis (Fin n) k V) (w : Equiv.Perm (Fin n))
  (r : Fin l → ℕ)
  (B : ∀ t : Fin l, Matrix (SchubertPrefix.suffix n (r t)) (SchubertPivot.column (n := n) (r t)) T)

/-- Positional incidence and rank order give whole incidence for numerical rank order.
Repeated ranks use same-chart rigidity, not reducedness or dimension detection. -/
theorem graph_rank_mono (hr : Monotone r)
    (hB : ∀ t u, t ≤ u → scalarGraph (pivotBasis e w (r t)) T (B t) ≤
      scalarGraph (pivotBasis e w (r u)) T (B u))
    (t u : Fin l) (h : r t ≤ r u) :
    scalarGraph (pivotBasis e w (r t)) T (B t) ≤ scalarGraph (pivotBasis e w (r u)) T (B u) := by
  by_cases htu : t ≤ u
  · exact hB t u htu
  · have hut : u ≤ t := le_of_not_ge htu
    have he : r t = r u := le_antisymm h (hr hut)
    have hh := hB u t hut
    have hf (a d : ℕ) (he : a = d)
        (C : Matrix (SchubertPrefix.suffix n a) (SchubertPivot.column (n := n) a) T)
        (D : Matrix (SchubertPrefix.suffix n d) (SchubertPivot.column (n := n) d) T)
        (h : scalarGraph (pivotBasis e w d) T D ≤ scalarGraph (pivotBasis e w a) T C) :
        scalarGraph (pivotBasis e w a) T C ≤ scalarGraph (pivotBasis e w d) T D := by
      subst d
      exact le_of_eq (congrArg (scalarGraph (pivotBasis e w a) T)
        (scalarGraph_eq_of_le (pivotBasis e w a) T _ _ h).symm)
    exact hf _ _ he _ _ hh

variable (c : Fin n → Fin l) (hc : ∀ j, r (c j) = j.val+1)

/-- Lower matrix recovered from the successor-rank stage columns. -/
def matrix : Matrix (Fin n) (Fin n) T := fun i j =>
  if h : j < i then B (c j) ⟨i,by have := hc j; change j.val < i.val at h; omega⟩ ⟨j,by have := hc j; omega⟩
  else if i=j then 1 else 0

/-- The recovered matrix supplies its structural upper-zero equations. -/
theorem matrix_upper (i j : Fin n) (h : i < j) : matrix T r B c hc i j = 0 := by
  simp [matrix,not_lt_of_ge (le_of_lt h),ne_of_lt h]

/-- The recovered matrix supplies its structural diagonal-one equations. -/
theorem matrix_diag (i : Fin n) : matrix T r B c hc i i = 1 := by simp [matrix]

/-- Literal raw column coordinates in ANY old receiving prefix basis. -/
theorem frame_single_repr (M : Matrix (Fin n) (Fin n) T) (a d : ℕ)
    (j : SchubertPivot.column (n := n) a)
    (x : SchubertPivot.column (n := n) d ⊕ SchubertPrefix.suffix n d) :
    ((pivotBasis e w d).baseChange T).equivFun
      (SchubertPrefix.frameMap e T w M a (Pi.single j 1)) x =
        M (SchubertPrefix.splitEquiv d x) j.val := by
  rw [pivotBasis_repr]
  change (e.baseChange T).equivFun
    ((e.baseChange T).equivFun.symm ((M.submatrix w.symm Subtype.val).mulVec (Pi.single j 1)))
      (w (SchubertPrefix.splitEquiv d x)) = _
  rw [LinearEquiv.apply_symm_apply,Matrix.mulVec_single_one]
  simp only [Matrix.col_apply,Matrix.submatrix_apply,Equiv.symm_apply_apply]

/-- Every recovered raw column lies in its successor-rank graph. -/
theorem column_mem (j : Fin n) (a : ℕ) (hj : j.val < a) :
    SchubertPrefix.frameMap e T w (matrix T r B c hc) a (Pi.single ⟨j,hj⟩ 1) ∈
      scalarGraph (pivotBasis e w (r (c j))) T (B (c j)) := by
  have hlast : j.val < r (c j) := by rw [hc]; omega
  have he : SchubertPrefix.frameMap e T w (matrix T r B c hc) a (Pi.single ⟨j,hj⟩ 1) =
      scalarEmbedding (pivotBasis e w (r (c j))) T (B (c j)) (Pi.single ⟨j,hlast⟩ 1) := by
    apply ((pivotBasis e w (r (c j))).baseChange T).equivFun.injective
    funext x
    rw [frame_single_repr T e w]
    change matrix T r B c hc (SchubertPrefix.splitEquiv (r (c j)) x) j =
      ((pivotBasis e w (r (c j))).baseChange T).equivFun
        (((pivotBasis e w (r (c j))).baseChange T).equivFun.symm
          (embedding (B (c j)) (Pi.single ⟨j,hlast⟩ 1))) x
    rw [LinearEquiv.apply_symm_apply]
    cases x with
    | inl i =>
      have hi : i.val ≤ j := by have := i.property; have := hc j; change i.val.val ≤ j.val; omega
      by_cases hij : i.val = j
      · have hh : i = ⟨j,hlast⟩ := Subtype.ext hij
        subst i
        simp [SchubertPrefix.splitEquiv,embedding,matrix]
      · have hlt : i.val < j := lt_of_le_of_ne hi hij
        simp [SchubertPrefix.splitEquiv,embedding,matrix_upper T r B c hc _ _ hlt,Subtype.ext_iff,hij]
    | inr i =>
      have hji : j < i.val := by have := i.property; have := hc j; change j.val < i.val.val; omega
      simp [SchubertPrefix.splitEquiv,embedding,matrix,dite_eq_left hji]
  rw [he,← scalarEmbedding_range]
  exact ⟨_,rfl⟩

/-- Whole incidence reconstructs every stage, not only the selected successors. -/
theorem normalized_matrix (hB : ∀ t u, r t ≤ r u → scalarGraph (pivotBasis e w (r t)) T (B t) ≤
      scalarGraph (pivotBasis e w (r u)) T (B u)) (t : Fin l) :
    normalized (matrix T r B c hc) (r t) = B t := by
  apply scalarGraph_eq_of_le (pivotBasis e w (r t)) T
  rw [← scalar_frame_range e T w _ (matrix_upper T r B c hc) (matrix_diag T r B c hc)]
  rintro z ⟨x,rfl⟩
  have htop : (⊤ : Submodule T (SchubertPivot.column (n := n) (r t) → T)) ≤
      (scalarGraph (pivotBasis e w (r t)) T (B t)).comap
        (SchubertPrefix.frameMap e T w (matrix T r B c hc) (r t)) := by
    rw [← (Pi.basisFun T (SchubertPivot.column (n := n) (r t))).span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    change (SchubertPrefix.frameMap e T w (matrix T r B c hc) (r t))
      ((Pi.basisFun T (SchubertPivot.column (n := n) (r t))) j) ∈
        scalarGraph (pivotBasis e w (r t)) T (B t)
    simpa only [Pi.basisFun_apply] using hB (c j.val) t (by rw [hc]; have := j.property; omega)
      (column_mem T e w r B c hc j.val (r t) j.property)
  exact htop trivial

/-- Whole normalization commutes with every ring map. The old determinant-one proof supplies the inverse. -/
theorem normalized_map {S : Type u} [CommRing S] (φ : T →+* S)
    (L : Matrix (Fin n) (Fin n) T)
    (hup : ∀ i j, i < j → L i j = 0) (hd : ∀ i, L i i = 1) (a : ℕ) :
    (normalized L a).map φ = normalized (L.map φ) a := by
  have hi : (leading (L.map φ) a)⁻¹ = ((leading L a)⁻¹).map φ := by
    apply Matrix.inv_eq_left_inv
    change ((leading L a)⁻¹).map φ * (leading L a).map φ = 1
    rw [← Matrix.map_mul,Matrix.nonsing_inv_mul _ (leading_unit L hup hd _)]
    simp
  change (tail L a * (leading L a)⁻¹).map φ = tail (L.map φ) a * (leading (L.map φ) a)⁻¹
  rw [Matrix.map_mul,hi]
  rfl

end LocalDensityMass.SchubertReconstruction

namespace LocalDensityMass.BasedLattice
attribute [local instance] Over.cartesianMonoidalCategory SubspaceGraphChart.basisGluedChartOver_open
open SchubertReconstruction SchubertChartIndex SchubertStageIncidence SchubertNormalization SubspaceGraphChart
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


/-- Receiving coefficients after undoing the own-rank finite labels. -/
def quotientFieldSchubertReceivingMatrix
    {X : Over (NaiveOrthogonal.Base (A := K))}
    (q : X ⟶ L.quotientFieldSchubertReceivingOpen D m hm K e w s) (t : Fin s.length) :
    Matrix (SchubertPrefix.suffix N (finrank K (s.get t)))
      (SchubertPivot.column (n := N) (finrank K (s.get t))) (NaiveOrthogonal.globalRing X) :=
  (coordinates (q ≫ L.quotientFieldSchubertReceivingChart D m hm K e w s t)).submatrix
    (suffixRankEquiv e (s.get t)) (columnRankEquiv e (s.get t))

/-- These receiving matrices retain the same whole tensor submodules. -/
theorem quotientFieldSchubertReceivingMatrix_graph
    {X : Over (NaiveOrthogonal.Base (A := K))}
    (q : X ⟶ L.quotientFieldSchubertReceivingOpen D m hm K e w s) (t : Fin s.length) :
    scalarGraph (pivotBasis e w (finrank K (s.get t))) (NaiveOrthogonal.globalRing X)
        (L.quotientFieldSchubertReceivingMatrix D m hm K e w s q t) =
      scalarGraph (ownRankBasis e w (s.get t)) (NaiveOrthogonal.globalRing X)
        (coordinates (q ≫ L.quotientFieldSchubertReceivingChart D m hm K e w s t)) :=
  scalarGraph_unrelabel _ _ _ _ _

/-- Every receiving flag supplies its whole positional incidences internally. -/
theorem quotientFieldSchubertReceivingMatrix_incidence
    {X : Over (NaiveOrthogonal.Base (A := K))}
    (q : X ⟶ L.quotientFieldSchubertReceivingOpen D m hm K e w s)
    (t u : Fin s.length) (htu : t ≤ u) :
    scalarGraph (pivotBasis e w (finrank K (s.get t))) (NaiveOrthogonal.globalRing X)
        (L.quotientFieldSchubertReceivingMatrix D m hm K e w s q t) ≤
      scalarGraph (pivotBasis e w (finrank K (s.get u))) (NaiveOrthogonal.globalRing X)
        (L.quotientFieldSchubertReceivingMatrix D m hm K e w s q u) := by
  let ij : L.quotientFieldFiniteFlagPair D m hm K s := ⟨(t,u),htu⟩
  let x := q ≫ L.quotientFieldSchubertReceivingInclusion D m hm K e w s
  let z := x ≫ L.quotientFieldFiniteFlagToPair D m hm K s ij
  let b := ownRankBasis e w (s.get t)
  let c := ownRankBasis e w (s.get u)
  let p := lift (q ≫ L.quotientFieldSchubertReceivingChart D m hm K e w s t)
    (q ≫ L.quotientFieldSchubertReceivingChart D m hm K e w s u)
  have ht : (q ≫ L.quotientFieldSchubertReceivingChart D m hm K e w s t) ≫
      basisGluedChartOver b = x ≫ L.quotientFieldFiniteFlagProjection D m hm K s t := by
    dsimp only [x,b]
    rw [Category.assoc,L.quotientFieldSchubertReceivingChart_triangle,Category.assoc]
  have hu : (q ≫ L.quotientFieldSchubertReceivingChart D m hm K e w s u) ≫
      basisGluedChartOver c = x ≫ L.quotientFieldFiniteFlagProjection D m hm K s u := by
    dsimp only [x,c]
    rw [Category.assoc,L.quotientFieldSchubertReceivingChart_triangle,Category.assoc]
  have hz : z ≫ incidenceGluedInclusionOver = p ≫ incidenceChartMap (b,c) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc,incidenceChartMap,tensorHom_fst,p,lift_fst_assoc]
      have he := congrArg (fun f => x ≫ f)
        (L.quotientFieldFiniteFlagToPair_components D m hm K s ij).1
      simpa only [Category.assoc,z,ij,quotientFieldFiniteFlagPairInclusion,
        quotientFieldGlobalIncidenceInclusion] using he.trans ht.symm
    · simp only [Category.assoc,incidenceChartMap,tensorHom_snd,p,lift_snd_assoc]
      have he := congrArg (fun f => x ≫ f)
        (L.quotientFieldFiniteFlagToPair_components D m hm K s ij).2
      simpa only [Category.assoc,z,ij,quotientFieldFiniteFlagPairInclusion,
        quotientFieldGlobalIncidenceInclusion] using he.trans hu.symm
  have : Mono (incidenceGluedInclusionOver (k := K) (V := L.quotientFieldBorelLineIndex D m hm K → K)
      (I := Fin (finrank K (s.get t))) (J := Fin (finrank K (complement (s.get t))))
      (I' := Fin (finrank K (s.get u))) (J' := Fin (finrank K (complement (s.get u))))) :=
    incidenceGluedInclusionOver_mono
  have hgraphs := (incidenceGlued_lift_iff (b,c) X p).mp
    ⟨z,hz,fun a ha => (cancel_mono incidenceGluedInclusionOver).mp (ha.trans hz.symm)⟩
  rw [L.quotientFieldSchubertReceivingMatrix_graph,L.quotientFieldSchubertReceivingMatrix_graph]
  simpa only [p,lift_fst,lift_snd,b,c] using hgraphs

/-- Whole incidence follows numerical rank order, including repeated ranks. -/
theorem quotientFieldSchubertReceivingMatrix_rank_incidence
    (hs : s.Pairwise (· ≤ ·)) {X : Over (NaiveOrthogonal.Base (A := K))}
    (q : X ⟶ L.quotientFieldSchubertReceivingOpen D m hm K e w s)
    (t u : Fin s.length) (h : finrank K (s.get t) ≤ finrank K (s.get u)) :
    scalarGraph (pivotBasis e w (finrank K (s.get t))) (NaiveOrthogonal.globalRing X)
        (L.quotientFieldSchubertReceivingMatrix D m hm K e w s q t) ≤
      scalarGraph (pivotBasis e w (finrank K (s.get u))) (NaiveOrthogonal.globalRing X)
        (L.quotientFieldSchubertReceivingMatrix D m hm K e w s q u) := by
  apply graph_rank_mono (NaiveOrthogonal.globalRing X) e w
    (fun t => finrank K (s.get t)) (L.quotientFieldSchubertReceivingMatrix D m hm K e w s q)
    (fun t u htu => Submodule.finrank_mono (hs.rel_get_of_le htu))
    (fun t u htu => L.quotientFieldSchubertReceivingMatrix_incidence D m hm K e w s q t u htu) t u h

variable (hs : s.Pairwise (· ≤ ·))
  (hc : ∀ j : Fin N, ∃ t : Fin s.length, finrank K (s.get t) = j.val+1)

include hs in
/-- Recovery reconstructs every old normalized receiving stage over its whole section ring. -/
theorem quotientFieldSchubertReceivingMatrix_normalized
    {X : Over (NaiveOrthogonal.Base (A := K))}
    (q : X ⟶ L.quotientFieldSchubertReceivingOpen D m hm K e w s) (t : Fin s.length) :
    (normalized (SchubertPivot.universalLower K N) (finrank K (s.get t))).map
        (NaiveOrthogonal.affineOverHomEquiv (MvPolynomial (SchubertPivot.lowerIndex N) K) X
          (q ≫ L.quotientFieldSchubertRecovery D m hm K e w s hc)).toRingHom =
      L.quotientFieldSchubertReceivingMatrix D m hm K e w s q t := by
  let φ := NaiveOrthogonal.affineOverHomEquiv (MvPolynomial (SchubertPivot.lowerIndex N) K) X
    (q ≫ L.quotientFieldSchubertRecovery D m hm K e w s hc)
  let r := fun t : Fin s.length => finrank K (s.get t)
  let B := L.quotientFieldSchubertReceivingMatrix D m hm K e w s q
  let c := fun j : Fin N => (hc j).choose
  have hc' : ∀ j, r (c j) = j.val+1 := fun j => (hc j).choose_spec
  have hM : (SchubertPivot.universalLower K N).map φ.toRingHom =
      SchubertReconstruction.matrix (NaiveOrthogonal.globalRing X) r B c hc' := by
    ext i j
    by_cases hij : j < i
    · change φ (SchubertPivot.universalLower K N i j) = _
      calc
        _ = φ (MvPolynomial.X ⟨(i,j),hij⟩) := by simp only [SchubertPivot.universalLower,dite_eq_left hij]
        _ = L.quotientFieldSchubertRecoverCoordinate D m hm K e w s hc q ⟨(i,j),hij⟩ :=
          L.quotientFieldSchubertRecovery_variable D m hm K e w s hc q _
        _ = _ := by
          simp only [SchubertReconstruction.matrix,dite_eq_left hij]
          rfl
    · by_cases he : i=j
      · subst j; simp [SchubertPivot.universalLower,SchubertReconstruction.matrix]
      · simp [SchubertPivot.universalLower,SchubertReconstruction.matrix,hij,he]
  calc
    _ = normalized ((SchubertPivot.universalLower K N).map φ.toRingHom) (r t) :=
      normalized_map _ φ.toRingHom _ (SchubertPivot.universalLower_upper K N)
        (SchubertPivot.universalLower_diag K N) _
    _ = B t := by
      rw [hM]
      exact normalized_matrix (NaiveOrthogonal.globalRing X) e w r B c hc'
        (fun a b h => L.quotientFieldSchubertReceivingMatrix_rank_incidence D m hm K e w s hs q a b h) t

include hs in
/-- The regular recovery reconstructs EACH own-rank chart classifier on every Scheme. -/
theorem quotientFieldSchubertReceivingChart_reconstructed
    {X : Over (NaiveOrthogonal.Base (A := K))}
    (q : X ⟶ L.quotientFieldSchubertReceivingOpen D m hm K e w s) (t : Fin s.length) :
    (q ≫ L.quotientFieldSchubertRecovery D m hm K e w s hc) ≫
        ownRankPoint (MvPolynomial (SchubertPivot.lowerIndex N) K) e (s.get t) (SchubertPivot.universalLower K N) =
      q ≫ L.quotientFieldSchubertReceivingChart D m hm K e w s t := by
  apply SubspaceGraphChart.hom_ext
  unfold ownRankPoint
  rw [← relabelPoint_test,relabelPoint_coordinates,affinePoint_coordinates_test]
  have hM := L.quotientFieldSchubertReceivingMatrix_normalized D m hm K e w s hs hc q t
  have he := congrArg (fun C => C.submatrix (suffixRankEquiv e (s.get t)).symm
    (columnRankEquiv e (s.get t)).symm) hM
  exact he.trans (by ext i j; simp only [quotientFieldSchubertReceivingMatrix,
    Matrix.submatrix_apply,Equiv.apply_symm_apply])

/-- The OPPOSITE regular inverse equation holds on every Scheme test, including nonreduced and empty tests. -/
theorem quotientFieldSchubertRecovery_right_test
    {X : Over (NaiveOrthogonal.Base (A := K))}
    (q : X ⟶ L.quotientFieldSchubertReceivingOpen D m hm K e w s) :
    (q ≫ L.quotientFieldSchubertRecovery D m hm K e w s hc) ≫
        L.quotientFieldSchubertMovingToReceiving D m hm K e w s
          (MvPolynomial (SchubertPivot.lowerIndex N) K) (SchubertPivot.universalLower K N) hs
          (SchubertPivot.universalLower_upper K N) (SchubertPivot.universalLower_diag K N) = q := by
  have := L.quotientFieldSchubertReceivingInclusion_mono D m hm K e w s
  apply (cancel_mono (L.quotientFieldSchubertReceivingInclusion D m hm K e w s)).mp
  apply L.quotientFieldFiniteFlag_hom_ext D m hm K s X
  intro t
  have he := L.quotientFieldSchubertReceivingChart_reconstructed D m hm K e w s hs hc q t
  calc
    _ = ((q ≫ L.quotientFieldSchubertRecovery D m hm K e w s hc) ≫
        ownRankPoint (MvPolynomial (SchubertPivot.lowerIndex N) K) e (s.get t) (SchubertPivot.universalLower K N)) ≫
          basisGluedChartOver (ownRankBasis e w (s.get t)) := by
      have hp := congrArg (fun f => f ≫ L.quotientFieldFiniteFlagProjection D m hm K s t)
        (L.quotientFieldSchubertMovingToReceiving_triangle D m hm K e w s
          (MvPolynomial (SchubertPivot.lowerIndex N) K) (SchubertPivot.universalLower K N) hs
          (SchubertPivot.universalLower_upper K N) (SchubertPivot.universalLower_diag K N))
      have hg := L.quotientFieldSchubertMovingFlag_projection D m hm K e
        (MvPolynomial (SchubertPivot.lowerIndex N) K) w (SchubertPivot.universalLower K N) s hs
        (SchubertPivot.universalLower_upper K N) (SchubertPivot.universalLower_diag K N) t
      have hh := ownRankFamily_classifier (MvPolynomial (SchubertPivot.lowerIndex N) K) e w (s.get t)
        (SchubertPivot.universalLower K N) (L.quotientFieldSubspaceGraphBasis D m hm K (s.get t))
      simpa only [Category.assoc] using congrArg
        (fun f => (q ≫ L.quotientFieldSchubertRecovery D m hm K e w s hc) ≫ f)
        (hp.trans (hg.trans hh))
    _ = (q ≫ L.quotientFieldSchubertReceivingChart D m hm K e w s t) ≫
        basisGluedChartOver (ownRankBasis e w (s.get t)) := congrArg (fun f => f ≫ _) he
    _ = _ := by rw [Category.assoc,L.quotientFieldSchubertReceivingChart_triangle,Category.assoc]

/-- The same receiving open has both regular inverse maps. -/
def quotientFieldSchubertReceivingIso :
    NaiveOrthogonal.affineTest (A := K) (MvPolynomial (SchubertPivot.lowerIndex N) K) ≅
      L.quotientFieldSchubertReceivingOpen D m hm K e w s where
  hom := L.quotientFieldSchubertMovingToReceiving D m hm K e w s
    (MvPolynomial (SchubertPivot.lowerIndex N) K) (SchubertPivot.universalLower K N) hs
    (SchubertPivot.universalLower_upper K N) (SchubertPivot.universalLower_diag K N)
  inv := L.quotientFieldSchubertRecovery D m hm K e w s hc
  hom_inv_id := L.quotientFieldSchubertRecovery_left D m hm K e w s hs hc
  inv_hom_id := by
    simpa only [Category.id_comp] using L.quotientFieldSchubertRecovery_right_test D m hm K e w s hs hc (𝟙 _)

/-- Both inclusion triangles retain the same receiving-open Iso. -/
theorem quotientFieldSchubertReceivingIso_triangles :
    (L.quotientFieldSchubertReceivingIso D m hm K e w s hs hc).hom ≫
        L.quotientFieldSchubertReceivingInclusion D m hm K e w s =
      L.quotientFieldSchubertMovingFlag D m hm K e
        (MvPolynomial (SchubertPivot.lowerIndex N) K) w (SchubertPivot.universalLower K N) s hs
        (SchubertPivot.universalLower_upper K N) (SchubertPivot.universalLower_diag K N) ∧
    (L.quotientFieldSchubertReceivingIso D m hm K e w s hs hc).inv ≫
      L.quotientFieldSchubertMovingFlag D m hm K e
        (MvPolynomial (SchubertPivot.lowerIndex N) K) w (SchubertPivot.universalLower K N) s hs
        (SchubertPivot.universalLower_upper K N) (SchubertPivot.universalLower_diag K N) =
      L.quotientFieldSchubertReceivingInclusion D m hm K e w s := by
  have he := L.quotientFieldSchubertMovingToReceiving_triangle D m hm K e w s
    (MvPolynomial (SchubertPivot.lowerIndex N) K) (SchubertPivot.universalLower K N) hs
    (SchubertPivot.universalLower_upper K N) (SchubertPivot.universalLower_diag K N)
  constructor
  · exact he
  · rw [← he,← Category.assoc]
    change (L.quotientFieldSchubertReceivingIso D m hm K e w s hs hc).inv ≫
      (L.quotientFieldSchubertReceivingIso D m hm K e w s hs hc).hom ≫ _ = _
    rw [Iso.inv_hom_id_assoc]

include hs hc in
/-- The receiving open in same Z is now natively affine. -/
theorem quotientFieldSchubertReceivingOpen_affine :
    IsAffine (L.quotientFieldSchubertReceivingOpen D m hm K e w s).left := by
  let i : (L.quotientFieldSchubertReceivingOpen D m hm K e w s).left ≅
      Spec (CommRingCat.of (MvPolynomial (SchubertPivot.lowerIndex N) K)) :=
    ((Over.forget _).mapIso (L.quotientFieldSchubertReceivingIso D m hm K e w s hs hc)).symm
  exact IsAffine.of_isIso i.hom

include hc in
/-- The universal lower flag map into same Z is an open immersion. -/
theorem quotientFieldSchubertUniversalFlag_open :
    IsOpenImmersion (L.quotientFieldSchubertMovingFlag D m hm K e
      (MvPolynomial (SchubertPivot.lowerIndex N) K) w (SchubertPivot.universalLower K N) s hs
      (SchubertPivot.universalLower_upper K N) (SchubertPivot.universalLower_diag K N)).left := by
  have he := congrArg (fun f => f.left)
    (L.quotientFieldSchubertReceivingIso_triangles D m hm K e w s hs hc).1
  rw [← he]
  change IsOpenImmersion
    ((L.quotientFieldSchubertReceivingIso D m hm K e w s hs hc).hom.left ≫
      (L.quotientFieldSchubertReceivingInclusion D m hm K e w s).left)
  have := L.quotientFieldSchubertReceivingInclusion_open D m hm K e w s
  infer_instance

/-- Same chosen Borel supplies all completeness data for the affine receiving open internally.
This is not yet the Schubert rank-receiver restriction or its inversion-coordinate cell. -/
theorem quotientFieldBorelSchubertReceivingAffine :
    ∃ N : ℕ, ∃ e : Basis (Fin N) K (L.quotientFieldBorelLineIndex D m hm K → K),
      (∀ a : Fin (N+1), SchubertPrefix.space e a.val ∈ L.quotientFieldBorelChevalleyFlag D m hm K) ∧
      ∃ hs : (L.quotientFieldBorelChevalleyFlag D m hm K).Pairwise (· ≤ ·),
      ∃ hc : ∀ j : Fin N, ∃ t : Fin (L.quotientFieldBorelChevalleyFlag D m hm K).length,
          finrank K ((L.quotientFieldBorelChevalleyFlag D m hm K).get t) = j.val+1,
      ∀ w : Equiv.Perm (Fin N),
        IsAffine (L.quotientFieldSchubertReceivingOpen D m hm K e w
          (L.quotientFieldBorelChevalleyFlag D m hm K)).left ∧
        IsOpenImmersion (L.quotientFieldSchubertMovingFlag D m hm K e
          (MvPolynomial (SchubertPivot.lowerIndex N) K) w (SchubertPivot.universalLower K N)
          (L.quotientFieldBorelChevalleyFlag D m hm K) hs
          (SchubertPivot.universalLower_upper K N) (SchubertPivot.universalLower_diag K N)).left ∧
        (L.quotientFieldSchubertReceivingIso D m hm K e w
          (L.quotientFieldBorelChevalleyFlag D m hm K) hs hc).inv ≫
          L.quotientFieldSchubertMovingFlag D m hm K e
            (MvPolynomial (SchubertPivot.lowerIndex N) K) w (SchubertPivot.universalLower K N)
            (L.quotientFieldBorelChevalleyFlag D m hm K) hs
            (SchubertPivot.universalLower_upper K N) (SchubertPivot.universalLower_diag K N) =
          L.quotientFieldSchubertReceivingInclusion D m hm K e w
            (L.quotientFieldBorelChevalleyFlag D m hm K) := by
  obtain ⟨N,e,he,hs,hc,_⟩ := L.quotientFieldBorelSchubertRecovery D m hm K
  exact ⟨N,e,he,hs,hc,fun w =>
    ⟨L.quotientFieldSchubertReceivingOpen_affine D m hm K e w _ hs hc,
     L.quotientFieldSchubertUniversalFlag_open D m hm K e w _ hs hc,
     (L.quotientFieldSchubertReceivingIso_triangles D m hm K e w _ hs hc).2⟩⟩

end LocalDensityMass.BasedLattice
