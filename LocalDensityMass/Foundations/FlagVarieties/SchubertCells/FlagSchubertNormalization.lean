import LocalDensityMass.Foundations.FlagVarieties.SchubertCells.FlagSchubertPrefix

/-! Lower-triangular pivot normalization in the same tensor carrier.
No flag-cell open or fixed point is asserted. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module TensorProduct
open scoped BigOperators TensorProduct
universe u
namespace LocalDensityMass.SchubertNormalization
variable {R : Type u} [CommRing R] {n : ℕ}

/-- The leading square of the column frame. -/
def leading (L : Matrix (Fin n) (Fin n) R) (b : ℕ) :
    Matrix (SchubertPivot.column (n := n) b) (SchubertPivot.column (n := n) b) R :=
  L.submatrix Subtype.val Subtype.val

/-- The complementary rows of the same column frame. -/
def tail (L : Matrix (Fin n) (Fin n) R) (b : ℕ) :
    Matrix (SchubertPrefix.suffix n b) (SchubertPivot.column (n := n) b) R :=
  L.submatrix Subtype.val Subtype.val

/-- The graph coefficients use the inverse leading square. -/
def normalized (L : Matrix (Fin n) (Fin n) R) (b : ℕ) :=
  tail L b * (leading L b)⁻¹

/-- Every leading pivot determinant is ONE, including empty blocks and zero rings. -/
theorem leading_det (L : Matrix (Fin n) (Fin n) R)
    (hup : ∀ i j, i < j → L i j = 0) (hd : ∀ i, L i i = 1) (b : ℕ) :
    (leading L b).det = 1 := by
  have ht : (leading L b).IsLowerTriangular := by
    intro i j h
    exact hup i.val j.val h
  rw [Matrix.det_of_isLowerTriangular _ ht]
  simp [leading,hd]

/-- Whole pivot invertibility is proved internally from the structural equations. -/
theorem leading_unit (L : Matrix (Fin n) (Fin n) R)
    (hup : ∀ i j, i < j → L i j = 0) (hd : ∀ i, L i i = 1) (b : ℕ) :
    IsUnit (leading L b).det := by rw [leading_det L hup hd]; exact isUnit_one

/-- The same column frame equals the normalized graph frame times its leading square. -/
theorem frame_factor (L : Matrix (Fin n) (Fin n) R)
    (hup : ∀ i j, i < j → L i j = 0) (hd : ∀ i, L i i = 1) (b : ℕ) :
    L.submatrix (SchubertPrefix.splitEquiv b) Subtype.val =
      SubspaceGraphChart.frame (normalized L b) * leading L b := by
  ext i j
  cases i with
  | inl i =>
    change leading L b i j = ((1 : Matrix (SchubertPivot.column (n := n) b) (SchubertPivot.column (n := n) b) R) * leading L b) i j
    rw [Matrix.one_mul]
  | inr i =>
    change tail L b i j = ((tail L b * (leading L b)⁻¹) * leading L b) i j
    rw [Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (leading_unit L hup hd b),Matrix.mul_one]

/-- The source-coordinate Iso has the leading matrix and its inverse. -/
def leadingEquiv (L : Matrix (Fin n) (Fin n) R)
    (hup : ∀ i j, i < j → L i j = 0) (hd : ∀ i, L i i = 1) (b : ℕ) :
    (SchubertPivot.column (n := n) b → R) ≃ₗ[R] (SchubertPivot.column (n := n) b → R) where
  toLinearMap := (leading L b).mulVecLin
  invFun := (leading L b)⁻¹.mulVec
  left_inv x := by
    change (leading L b)⁻¹.mulVec ((leading L b).mulVec x) = x
    rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ (leading_unit L hup hd b),Matrix.one_mulVec]
  right_inv x := by
    change (leading L b).mulVec ((leading L b)⁻¹.mulVec x) = x
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (leading_unit L hup hd b),Matrix.one_mulVec]

variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]
  (e : Basis (Fin n) k V) (T : Type u) [CommRing T] [Algebra k T]

/-- The same carrier basis, permuted by the pivot label. -/
def pivotBasis (w : Equiv.Perm (Fin n)) (b : ℕ) :=
  SchubertPrefix.basis (e.reindex w.symm) b

/-- The scalar coordinates after the permutation and prefix split. -/
theorem pivotBasis_repr (w : Equiv.Perm (Fin n)) (b : ℕ) (z : T ⊗[k] V)
    (i : SchubertPivot.column (n := n) b ⊕ SchubertPrefix.suffix n b) :
    ((pivotBasis e w b).baseChange T).equivFun z i =
      (e.baseChange T).equivFun z (w (SchubertPrefix.splitEquiv b i)) := by
  change ((pivotBasis e w b).baseChange T).repr z i = _
  rw [pivotBasis,SchubertPrefix.basis_scalar_repr]
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,Finsupp.add_apply,Basis.equivFun_apply,hx,hy,Pi.add_apply]
  | tmul c v => simp [Basis.baseChange_repr_tmul]

/-- Exact source-frame triangle for the columns, in the same tensor carrier. -/
theorem scalar_frame_factor (w : Equiv.Perm (Fin n)) (L : Matrix (Fin n) (Fin n) T)
    (hup : ∀ i j, i < j → L i j = 0) (hd : ∀ i, L i i = 1) (b : ℕ) :
    (SubspaceGraphChart.scalarEmbedding (pivotBasis e w b) T (normalized L b)).comp
      (leading L b).mulVecLin = SchubertPrefix.frameMap e T w L b := by
  apply LinearMap.ext
  intro x
  apply ((pivotBasis e w b).baseChange T).equivFun.injective
  funext i
  have he := congrArg (fun M => M.mulVec x i) (frame_factor L hup hd b)
  rw [← Matrix.mulVec_mulVec,SubspaceGraphChart.frame_mulVec] at he
  change ((pivotBasis e w b).baseChange T).equivFun
    (((pivotBasis e w b).baseChange T).equivFun.symm
      (SubspaceGraphChart.embedding (normalized L b) ((leading L b).mulVec x))) i = _
  rw [LinearEquiv.apply_symm_apply,pivotBasis_repr]
  change _ = (e.baseChange T).equivFun
    ((e.baseChange T).equivFun.symm ((L.submatrix w.symm Subtype.val).mulVec x))
      (w (SchubertPrefix.splitEquiv b i))
  rw [LinearEquiv.apply_symm_apply]
  simpa [Matrix.mulVec,dotProduct] using he.symm

/-- The moving columns are injective. No field or reducedness premise on T is used. -/
theorem scalar_frame_injective (w : Equiv.Perm (Fin n)) (L : Matrix (Fin n) (Fin n) T)
    (hup : ∀ i j, i < j → L i j = 0) (hd : ∀ i, L i i = 1) (b : ℕ) :
    Function.Injective (SchubertPrefix.frameMap e T w L b) := by
  rw [← scalar_frame_factor e T w L hup hd b]
  have hi : Function.Injective (SubspaceGraphChart.scalarEmbedding (pivotBasis e w b) T (normalized L b)) := by
    apply Function.LeftInverse.injective (g := SubspaceGraphChart.scalarRetraction (pivotBasis e w b) T)
    intro x
    exact congrArg (fun f => f x) (SubspaceGraphChart.scalarEmbedding_retraction (pivotBasis e w b) T _)
  exact hi.comp (leadingEquiv L hup hd b).injective

/-- Equality of whole column range and the normalized old graph. -/
theorem scalar_frame_range (w : Equiv.Perm (Fin n)) (L : Matrix (Fin n) (Fin n) T)
    (hup : ∀ i j, i < j → L i j = 0) (hd : ∀ i, L i i = 1) (b : ℕ) :
    LinearMap.range (SchubertPrefix.frameMap e T w L b) =
      SubspaceGraphChart.scalarGraph (pivotBasis e w b) T (normalized L b) := by
  rw [← scalar_frame_factor e T w L hup hd b,← SubspaceGraphChart.scalarEmbedding_range]
  ext z
  constructor
  · rintro ⟨x,rfl⟩; exact ⟨(leading L b).mulVec x,rfl⟩
  · rintro ⟨x,rfl⟩
    refine ⟨(leadingEquiv L hup hd b).symm x,?_⟩
    exact congrArg (SubspaceGraphChart.scalarEmbedding (pivotBasis e w b) T (normalized L b))
      ((leadingEquiv L hup hd b).apply_symm_apply x)

open SubspaceGraphChart

/-- The sheaf inclusion induced by the unnormalized column map. -/
def sheafInclusion (w : Equiv.Perm (Fin n)) (L : Matrix (Fin n) (Fin n) T) (b : ℕ) :
    graphSheaf (I := SchubertPivot.column (n := n) b) T ⟶ carrierSheaf (k := k) (V := V) T :=
  (tilde.functor (CommRingCat.of T)).map (ModuleCat.ofHom (SchubertPrefix.frameMap e T w L b))

/-- The Iso is induced by the leading square and its inverse. -/
def sheafSourceIso (L : Matrix (Fin n) (Fin n) T)
    (hup : ∀ i j, i < j → L i j = 0) (hd : ∀ i, L i i = 1) (b : ℕ) :
    graphSheaf (I := SchubertPivot.column (n := n) b) T ≅
      graphSheaf (I := SchubertPivot.column (n := n) b) T :=
  (tilde.functor (CommRingCat.of T)).mapIso (leadingEquiv L hup hd b).toModuleIso

/-- The whole inclusion triangle, before taking any points. -/
theorem sheafSourceIso_triangle (w : Equiv.Perm (Fin n)) (L : Matrix (Fin n) (Fin n) T)
    (hup : ∀ i j, i < j → L i j = 0) (hd : ∀ i, L i i = 1) (b : ℕ) :
    (sheafSourceIso T L hup hd b).hom ≫ graphSheafInclusion (pivotBasis e w b) T (normalized L b) =
      sheafInclusion e T w L b := by
  have he : ModuleCat.ofHom (leading L b).mulVecLin ≫
      ModuleCat.ofHom (scalarEmbedding (pivotBasis e w b) T (normalized L b)) =
      ModuleCat.ofHom (SchubertPrefix.frameMap e T w L b) := by
    apply ModuleCat.hom_ext
    exact scalar_frame_factor e T w L hup hd b
  change (tilde.functor (CommRingCat.of T)).map (ModuleCat.ofHom (leading L b).mulVecLin) ≫
    (tilde.functor (CommRingCat.of T)).map
      (ModuleCat.ofHom (scalarEmbedding (pivotBasis e w b) T (normalized L b))) = _
  exact ((tilde.functor (CommRingCat.of T)).map_comp _ _).symm.trans
    (congrArg (fun f => (tilde.functor (CommRingCat.of T)).map f) he)

/-- Its inverse retains the same unnormalized inclusion. -/
theorem sheafSourceIso_inverse_triangle (w : Equiv.Perm (Fin n)) (L : Matrix (Fin n) (Fin n) T)
    (hup : ∀ i j, i < j → L i j = 0) (hd : ∀ i, L i i = 1) (b : ℕ) :
    (sheafSourceIso T L hup hd b).inv ≫ sheafInclusion e T w L b =
      graphSheafInclusion (pivotBasis e w b) T (normalized L b) := by
  rw [← sheafSourceIso_triangle e T w L hup hd b,Iso.inv_hom_id_assoc]

/-- The old source pivot is the Iso already constructed internally. -/
theorem sheaf_pivot (w : Equiv.Perm (Fin n)) (L : Matrix (Fin n) (Fin n) T)
    (hup : ∀ i j, i < j → L i j = 0) (hd : ∀ i, L i i = 1) (b : ℕ) :
    sheafInclusion e T w L b ≫ graphSheafRetraction (pivotBasis e w b) T =
      (sheafSourceIso T L hup hd b).hom := by
  rw [← sheafSourceIso_triangle e T w L hup hd b,Category.assoc,
    graphSheaf_retraction,Category.comp_id]

/-- The inclusion is Mono, without a supplied source-geometry certificate. -/
theorem sheaf_mono (w : Equiv.Perm (Fin n)) (L : Matrix (Fin n) (Fin n) T)
    (hup : ∀ i j, i < j → L i j = 0) (hd : ∀ i, L i i = 1) (b : ℕ) :
    Mono (sheafInclusion e T w L b) := by
  letI : IsIso (sheafInclusion e T w L b ≫ graphSheafRetraction (pivotBasis e w b) T) := by
    rw [sheaf_pivot e T w L hup hd b]; infer_instance
  exact mono_of_mono (sheafInclusion e T w L b) (graphSheafRetraction (pivotBasis e w b) T)

/-- The same columns are killed by the normalized quotient. -/
theorem sheaf_zero (w : Equiv.Perm (Fin n)) (L : Matrix (Fin n) (Fin n) T)
    (hup : ∀ i j, i < j → L i j = 0) (hd : ∀ i, L i i = 1) (b : ℕ) :
    sheafInclusion e T w L b ≫ graphSheafProjection (pivotBasis e w b) T (normalized L b) = 0 := by
  rw [← sheafSourceIso_triangle e T w L hup hd b,Category.assoc,graphSheaf_zero,comp_zero]

/-- The unnormalized source is the whole kernel, not a reduced replacement. -/
def sheafKernel (w : Equiv.Perm (Fin n)) (L : Matrix (Fin n) (Fin n) T)
    (hup : ∀ i j, i < j → L i j = 0) (hd : ∀ i, L i i = 1) (b : ℕ) :
    IsLimit (KernelFork.ofι (sheafInclusion e T w L b) (sheaf_zero e T w L hup hd b)) := by
  apply wholeSplitKernel_isLimit (sheafInclusion e T w L b)
    (graphSheafRetraction (pivotBasis e w b) T ≫ (sheafSourceIso T L hup hd b).inv)
    (graphSheafProjection (pivotBasis e w b) T (normalized L b))
    (graphSheafSection (pivotBasis e w b) T)
  · rw [← Category.assoc,sheaf_pivot e T w L hup hd b,Iso.hom_inv_id]
  · rw [Category.assoc,sheafSourceIso_inverse_triangle e T w L hup hd b,graphSheaf_split]

/-- The normalized quotient is a cokernel of the unnormalized inclusion. -/
def sheafCokernel (w : Equiv.Perm (Fin n)) (L : Matrix (Fin n) (Fin n) T)
    (hup : ∀ i j, i < j → L i j = 0) (hd : ∀ i, L i i = 1) (b : ℕ) :
    IsColimit (CokernelCofork.ofπ (graphSheafProjection (pivotBasis e w b) T (normalized L b))
      (sheaf_zero e T w L hup hd b)) := by
  letI : Epi (graphSheafProjection (pivotBasis e w b) T (normalized L b)) :=
    epi_of_epi_fac (graphSheaf_section (pivotBasis e w b) T (normalized L b))
  exact Abelian.epiIsCokernelOfKernel _ (sheafKernel e T w L hup hd b)

/-- Every module-sheaf test has the exact unique whole factor criterion. -/
theorem sheaf_factor_iff (w : Equiv.Perm (Fin n)) (L : Matrix (Fin n) (Fin n) T)
    (hup : ∀ i j, i < j → L i j = 0) (hd : ∀ i, L i i = 1) (b : ℕ)
    (M : (Spec (CommRingCat.of T)).Modules) (f : M ⟶ carrierSheaf (k := k) (V := V) T) :
    (∃! g : M ⟶ graphSheaf (I := SchubertPivot.column (n := n) b) T,
      g ≫ sheafInclusion e T w L b = f) ↔
      f ≫ graphSheafProjection (pivotBasis e w b) T (normalized L b) = 0 :=
  wholeKernel_factor_iff _ _ (sheaf_zero e T w L hup hd b)
    (sheafKernel e T w L hup hd b) f

/-- The whole triangle survives every Scheme pullback. -/
theorem sheafSourceIso_pullback_triangle (w : Equiv.Perm (Fin n)) (L : Matrix (Fin n) (Fin n) T)
    (hup : ∀ i j, i < j → L i j = 0) (hd : ∀ i, L i i = 1) (b : ℕ)
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of T)) :
    ((Scheme.Modules.pullback f).mapIso (sheafSourceIso T L hup hd b)).hom ≫
      (Scheme.Modules.pullback f).map (graphSheafInclusion (pivotBasis e w b) T (normalized L b)) =
      (Scheme.Modules.pullback f).map (sheafInclusion e T w L b) :=
  ((Scheme.Modules.pullback f).map_comp _ _).symm.trans
    (congrArg (Scheme.Modules.pullback f).map (sheafSourceIso_triangle e T w L hup hd b))

/-- A regular point of the OLD graph chart, with the canonical Spec/Gamma normalization. -/
def affinePoint (L : Matrix (Fin n) (Fin n) T) (b : ℕ) :
    NaiveOrthogonal.affineTest (A := k) T ⟶
      object k (SchubertPivot.column (n := n) b) (SchubertPrefix.suffix n b) :=
  point _ ((normalized L b).map (NaiveOrthogonal.affineGlobalEquiv (A := k) T).symm)

/-- Its coordinates recover the old normalized matrix over T. -/
theorem affinePoint_coordinates (L : Matrix (Fin n) (Fin n) T) (b : ℕ) :
    (coordinates (affinePoint (k := k) T L b)).map
      (NaiveOrthogonal.affineGlobalEquiv (A := k) T) = normalized L b := by
  rw [affinePoint,point_coordinates]
  ext i j
  exact (NaiveOrthogonal.affineGlobalEquiv (A := k) T).apply_symm_apply _

/-- The affine universal presentation retains the unnormalized inclusion. -/
theorem affinePoint_presented (w : Equiv.Perm (Fin n)) (L : Matrix (Fin n) (Fin n) T)
    (hup : ∀ i j, i < j → L i j = 0) (hd : ∀ i, L i i = 1) (b : ℕ) :
    AffineUniversalPresentation T (pivotBasis e w b)
      (graphSheaf (I := SchubertPivot.column (n := n) b) T) (sheafInclusion e T w L b)
      (affinePoint (k := k) T L b) := by
  apply (affineUniversalPresentation_iff_graph (pivotBasis e w b)
    (graphSheaf (I := SchubertPivot.column (n := n) b) T) (sheafInclusion e T w L b)
    (affinePoint (k := k) T L b)).mpr
  refine ⟨sheafSourceIso T L hup hd b,?_⟩
  have hc : (coordinates (affinePoint (k := k) T L b)).map
      (NaiveOrthogonal.affineGlobalEquiv (A := k) T) = normalized L b :=
    affinePoint_coordinates T L b
  rw [hc]
  exact sheafSourceIso_triangle e T w L hup hd b

/-- A framed quotient family on the same base, not a supplied family certificate. -/
def nativeFamily (w : Equiv.Perm (Fin n)) (L : Matrix (Fin n) (Fin n) T) (b : ℕ) :
    FramedQuotientFamily (V := V) (SchubertPrefix.suffix n b)
      (NaiveOrthogonal.affineTest (A := k) T) :=
  nativeUniversalQuotientFamily (affinePoint (k := k) T L b ≫ basisGluedChartOver (pivotBasis e w b))

/-- The derived classifier is the OLD regular graph-chart composite. -/
theorem nativeFamily_classifier (w : Equiv.Perm (Fin n)) (L : Matrix (Fin n) (Fin n) T) (b : ℕ) :
    nativeQuotientFamilyClassifier (pivotBasis e w b) (nativeFamily e T w L b) =
      affinePoint (k := k) T L b ≫ basisGluedChartOver (pivotBasis e w b) :=
  nativeQuotientFamilyClassifier_universal _ _

/-- ANY Scheme test receives the family and exact composite classifier. -/
theorem nativeFamily_classifier_test (w : Equiv.Perm (Fin n)) (L : Matrix (Fin n) (Fin n) T) (b : ℕ)
    {X : Over (NaiveOrthogonal.Base (A := k))}
    (f : X ⟶ NaiveOrthogonal.affineTest (A := k) T) :
    nativeQuotientFamilyClassifier (pivotBasis e w b)
      (nativeQuotientFamilyPullback (pivotBasis e w b) f (nativeFamily e T w L b)) =
      f ≫ affinePoint (k := k) T L b ≫ basisGluedChartOver (pivotBasis e w b) := by
  rw [nativeQuotientFamilyClassifier_pullback,nativeFamily_classifier]

/-- The affine presentation survives every affine receiving test. -/
theorem affinePoint_presented_test (w : Equiv.Perm (Fin n)) (L : Matrix (Fin n) (Fin n) T)
    (hup : ∀ i j, i < j → L i j = 0) (hd : ∀ i, L i i = 1) (b : ℕ)
    {S : Type u} [CommRing S] [Algebra k S]
    (f : NaiveOrthogonal.affineTest (A := k) S ⟶ NaiveOrthogonal.affineTest (A := k) T) :
    AffineUniversalPresentation S (pivotBasis e w b)
      ((Scheme.Modules.pullback f.left).obj (graphSheaf (I := SchubertPivot.column (n := n) b) T))
      (affineFamilyTestInclusion f _ (sheafInclusion e T w L b)) (f ≫ affinePoint (k := k) T L b) :=
  affineUniversalPresentation_test _ _ _ _ (affinePoint_presented e T w L hup hd b) f

/-- The prefix incidence matrix and the unnormalized quotient operator have exact right factors. -/
theorem incidence_frame_factor (w : Equiv.Perm (Fin n)) (L : Matrix (Fin n) (Fin n) T)
    (hup : ∀ i j, i < j → L i j = 0) (hd : ∀ i, L i i = 1) (a b : ℕ) :
    LinearMap.toMatrix' ((scalarQuotient (SchubertPrefix.basis e a) T 0).comp
      (SchubertPrefix.frameMap e T w L b)) =
      incidenceMatrix (pivotBasis e w b) (SchubertPrefix.basis e a) (normalized L b) 0 * leading L b := by
  have he : ((scalarQuotient (SchubertPrefix.basis e a) T 0).comp
      (scalarEmbedding (pivotBasis e w b) T (normalized L b))).comp (leading L b).mulVecLin =
      (scalarQuotient (SchubertPrefix.basis e a) T 0).comp (SchubertPrefix.frameMap e T w L b) := by
    rw [LinearMap.comp_assoc,scalar_frame_factor e T w L hup hd b]
  have hm := congrArg LinearMap.toMatrix' he
  rw [LinearMap.toMatrix'_comp] at hm
  have hp : LinearMap.toMatrix' (leading L b).mulVecLin = leading L b :=
    LinearMap.toMatrix'_toLin' (leading L b)
  rw [hp] at hm
  rw [incidenceMatrix_eq_toMatrix]
  exact hm.symm

/-- Whole rank ideals of the normalized graph are the OLD pivot-block ideals. -/
theorem incidence_block_ideal (w : Equiv.Perm (Fin n)) (L : Matrix (Fin n) (Fin n) T)
    (hup : ∀ i j, i < j → L i j = 0) (hd : ∀ i, L i i = 1) (a b p : ℕ) :
    DeterminantalRank.ideal
      (incidenceMatrix (pivotBasis e w b) (SchubertPrefix.basis e a) (normalized L b) 0) p =
      DeterminantalRank.ideal (SchubertPivot.block L w a b) p := by
  let A := incidenceMatrix (pivotBasis e w b) (SchubertPrefix.basis e a) (normalized L b) 0
  let B := LinearMap.toMatrix' ((scalarQuotient (SchubertPrefix.basis e a) T 0).comp
    (SchubertPrefix.frameMap e T w L b))
  have hb : B = A * leading L b := incidence_frame_factor e T w L hup hd a b
  have ha : A = B * (leading L b)⁻¹ := by
    rw [hb,Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (leading_unit L hup hd b),Matrix.mul_one]
  exact (DeterminantalRank.ideal_eq_of_factors A B _ _ ha hb p).trans
    (SchubertPrefix.quotient_frame_ideal e T w L a b p)

/-- Exact finite whole rank-table ideal on the normalized old graph charts. -/
theorem incidence_rank_ideal (w : Equiv.Perm (Fin n)) (L : Matrix (Fin n) (Fin n) T)
    (hup : ∀ i j, i < j → L i j = 0) (hd : ∀ i, L i i = 1) :
    (⨆ (a : Fin (n+1)) (b : Fin (n+1)), DeterminantalRank.ideal
      (incidenceMatrix (pivotBasis e w b.val) (SchubertPrefix.basis e a.val) (normalized L b.val) 0)
      (b.val-SchubertPivot.rankCount w a.val b.val+1)) = SchubertPivot.ideal L w := by
  simp only [incidence_block_ideal e T w L hup hd,SchubertPivot.ideal_rank_formula]

/-- The UNIVERSAL polynomial family supplies every lower-triangular/diagonal premise internally. -/
theorem universalPoint_presented (w : Equiv.Perm (Fin n)) (b : ℕ) :
    AffineUniversalPresentation (MvPolynomial (SchubertPivot.lowerIndex n) k) (pivotBasis e w b)
      (graphSheaf (I := SchubertPivot.column (n := n) b) (MvPolynomial (SchubertPivot.lowerIndex n) k))
      (sheafInclusion e (MvPolynomial (SchubertPivot.lowerIndex n) k) w (SchubertPivot.universalLower k n) b)
      (affinePoint (k := k) (MvPolynomial (SchubertPivot.lowerIndex n) k) (SchubertPivot.universalLower k n) b) :=
  affinePoint_presented e _ w _ (SchubertPivot.universalLower_upper k n) (SchubertPivot.universalLower_diag k n) b
end LocalDensityMass.SchubertNormalization
