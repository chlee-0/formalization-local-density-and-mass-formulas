import LocalDensityMass.Foundations.FlagVarieties.SubspaceGraphAtlasTriple
import Mathlib.Data.Fintype.Sum
import LocalDensityMass.Foundations.AffineGeometry.Morphisms.OpenAtlasCartesian
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType

/-! Finite coordinate-minor opens from a left-inverse frame.
All identities use entire affine schemes and arbitrary commutative rings. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module
open scoped BigOperators TensorProduct
universe u
namespace LocalDensityMass.SubspaceGraphChart
variable {R : Type u} [CommRing R] {I J N : Type}
  [Fintype I] [Fintype J] [Fintype N] [DecidableEq I] [DecidableEq J] [DecidableEq N]

/-- The literal rectangular determinant expansion, indexed by ALL row choices. -/
theorem det_rectangular_expansion (P : Matrix I N R) (B : Matrix N I R) :
    (P * B).det = ∑ f : I → N, (∏ i, P i (f i)) * (B.submatrix f id).det := by
  let d : MultilinearMap (RingHom.id R) (fun _ : I => I → R) R := Matrix.detRowAlternating.toMultilinearMap
  have he : P * B = fun i => ∑ t, P i t • B t := by
    ext i j
    simp only [Matrix.mul_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [he]
  change d (fun i => ∑ t, P i t • B t) = _
  rw [d.map_sum]
  apply Finset.sum_congr rfl
  intro f _
  exact d.map_smul_univ (fun i => P i (f i)) (fun i => B (f i))

/-- Every row injection extends to a permutation of the same two-block index. -/
theorem exists_permutation_extending (f : I → I ⊕ J) (hf : Function.Injective f) :
    ∃ σ : Equiv.Perm (I ⊕ J), ∀ i, σ (Sum.inl i) = f i := by
  classical
  let F : I ⊕ J → I ⊕ J := Sum.elim f Sum.inr
  have hs : Set.InjOn F (Set.range (Sum.inl : I → I ⊕ J)) := by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ h
    exact congrArg Sum.inl (hf h)
  obtain ⟨g,hg⟩ := Set.MapsTo.exists_equiv_extend_of_card_eq
    (α := I ⊕ J) (t := (Finset.univ : Finset (I ⊕ J))) (by simp)
    (s := Set.range (Sum.inl : I → I ⊕ J)) (f := F) (fun _ _ => Finset.mem_univ _) hs
  let σ : Equiv.Perm (I ⊕ J) :=
    { toFun := fun x => (g x).val
      invFun := fun x => g.symm ⟨x,Finset.mem_univ x⟩
      left_inv := fun x => g.symm_apply_apply x
      right_inv := fun x => congrArg Subtype.val (g.apply_symm_apply ⟨x,Finset.mem_univ x⟩) }
  exact ⟨σ,fun i => hg (Sum.inl i) ⟨i,rfl⟩⟩

/-- Literal top-row minor for each finite coordinate permutation. -/
def permutationMinor (B : Matrix (I ⊕ J) I R) (σ : Equiv.Perm (I ⊕ J)) : R :=
  (B.submatrix (fun i => σ (Sum.inl i)) id).det

def permutationMinorIdeal (B : Matrix (I ⊕ J) I R) : Ideal R :=
  Ideal.span (Set.range (permutationMinor B))

/-- Every row-choice determinant belongs to the finite permutation-minor ideal. -/
theorem rowMinor_mem (B : Matrix (I ⊕ J) I R) (f : I → I ⊕ J) :
    (B.submatrix f id).det ∈ permutationMinorIdeal B := by
  classical
  by_cases hf : Function.Injective f
  · obtain ⟨σ,hσ⟩ := exists_permutation_extending f hf
    have he : (fun i => σ (Sum.inl i)) = f := funext hσ
    rw [← he]
    exact Ideal.subset_span ⟨σ,rfl⟩
  · have hr : ∃ i j, i ≠ j ∧ f i = f j := by
      by_contra hn
      apply hf
      intro i j he
      by_contra hij
      exact hn ⟨i,j,hij,he⟩
    obtain ⟨i,j,hij,he⟩ := hr
    have hz : (B.submatrix f id).det = 0 :=
      Matrix.det_zero_of_row_eq hij (by funext t; exact congrArg (fun x => B x t) he)
    rw [hz]
    exact Ideal.zero_mem _

/-- A left inverse gives unit ideal of finite coordinate minors. -/
theorem permutationMinorIdeal_eq_top (P : Matrix I (I ⊕ J) R) (B : Matrix (I ⊕ J) I R)
    (hPB : P * B = 1) : permutationMinorIdeal B = ⊤ := by
  apply (Ideal.eq_top_iff_one _).mpr
  have he := det_rectangular_expansion P B
  rw [hPB,Matrix.det_one] at he
  rw [he]
  apply Ideal.sum_mem
  intro f _
  exact Ideal.mul_mem_left _ _ (rowMinor_mem B f)

/-- Every prime misses one of these finitely indexed minors. -/
theorem exists_permutationMinor_not_mem (P : Matrix I (I ⊕ J) R) (B : Matrix (I ⊕ J) I R)
    (hPB : P * B = 1) (x : PrimeSpectrum R) :
    ∃ σ : Equiv.Perm (I ⊕ J), permutationMinor B σ ∉ x.asIdeal := by
  by_contra hn
  push_neg at hn
  have hi : permutationMinorIdeal B ≤ x.asIdeal := Ideal.span_le.mpr (by rintro _ ⟨σ,rfl⟩; exact hn σ)
  rw [permutationMinorIdeal_eq_top P B hPB] at hi
  exact x.isPrime.ne_top (top_le_iff.mp hi)

/-- The projection onto the left coordinate block. -/
def topProjection : Matrix I (I ⊕ J) R := (1 : Matrix (I ⊕ J) (I ⊕ J) R).submatrix Sum.inl id

theorem topProjection_mul (B : Matrix (I ⊕ J) I R) :
    topProjection * B = B.submatrix Sum.inl id := by
  ext i j
  change ((1 : Matrix (I ⊕ J) (I ⊕ J) R) * B) (Sum.inl i) j = _
  rw [Matrix.one_mul]
  rfl

/-- Old inverse array constructs a left inverse for the entire moving graph frame. -/
theorem movingFrame_left_inverse (M N : Matrix (I ⊕ J) (I ⊕ J) R)
    (hNM : N * M = 1) (A : Matrix J I R) :
    ((topProjection (R := R) (I := I) (J := J)) * N) * (M * frame A) = (1 : Matrix I I R) := by
  rw [Matrix.mul_assoc,← Matrix.mul_assoc N M,hNM,Matrix.one_mul,topProjection_mul]
  rfl

/-- Row permutation of the same operator array, not new representation data. -/
def permutedMatrix (σ : Equiv.Perm (I ⊕ J)) (M : Matrix (I ⊕ J) (I ⊕ J) R) :=
  M.submatrix σ id

/-- The coordinate pivot is exactly the selected frame minor. -/
theorem permutedPivot_det (M : Matrix (I ⊕ J) (I ⊕ J) R) (A : Matrix J I R)
    (σ : Equiv.Perm (I ⊕ J)) :
    (pivot (permutedMatrix σ M) A).det = permutationMinor (M * frame A) σ := rfl

/-- Unit ideal for the finite pivot determinants of a genuinely invertible operator. -/
theorem permutedPivotIdeal_eq_top (M N : Matrix (I ⊕ J) (I ⊕ J) R)
    (hNM : N * M = 1) (A : Matrix J I R) :
    Ideal.span (Set.range (fun σ : Equiv.Perm (I ⊕ J) => (pivot (permutedMatrix σ M) A).det)) = ⊤ :=
by
  simp only [permutedPivot_det]
  exact permutationMinorIdeal_eq_top _ _ (movingFrame_left_inverse M N hNM A)

variable {k : Type u} [Field k] [Algebra k R]

/-- The finite family of pivot opens covers the entire affine base. -/
theorem permutedPivotInclusion_cover (M N : Matrix (I ⊕ J) (I ⊕ J) R)
    (hNM : N * M = 1) (A : Matrix J I R)
    (x : (AffineEtaleReduction.affine (A := k) R).left) :
    ∃ (σ : Equiv.Perm (I ⊕ J)) (y : (pivotObject (k := k) (permutedMatrix σ M) A).left),
      (pivotInclusion (k := k) (permutedMatrix σ M) A).left y = x := by
  obtain ⟨σ,hσ⟩ := exists_permutationMinor_not_mem _ _ (movingFrame_left_inverse M N hNM A) x
  have hx : x ∈ (PrimeSpectrum.basicOpen (pivot (permutedMatrix σ M) A).det : Set (PrimeSpectrum R)) := hσ
  rw [← RepresentationProjectiveCharts.localizationInclusion_range (k := k)] at hx
  exact ⟨σ,hx⟩

variable {V : Type u} [AddCommGroup V] [Module k V]

/-- The constant coordinate-permuted basis of the same carrier. -/
def permutationBasis (b : Basis (I ⊕ J) k V) (σ : Equiv.Perm (I ⊕ J)) := b.reindex σ.symm

/-- The new receiving coordinates are literally rows of the OLD basis matrix. -/
theorem basisMatrix_permutation (b c : Basis (I ⊕ J) k V) (σ : Equiv.Perm (I ⊕ J)) :
    basisMatrix c (permutationBasis b σ) = permutedMatrix σ (basisMatrix c b) := by
  ext i j
  simp only [basisMatrix,permutationBasis,permutedMatrix,LinearMap.toMatrix_apply,
    Basis.repr_reindex_apply,Equiv.symm_symm,Matrix.submatrix_apply,id_eq]

/-- Finite coordinate overlaps cover every old basis chart. -/
theorem permutationOverlap_cover (b c : Basis (I ⊕ J) k V) (x : (object k I J).left) :
    ∃ (σ : Equiv.Perm (I ⊕ J))
      (y : (overlapObject (basisMatrix c (permutationBasis b σ))).left),
      (overlapInclusion (basisMatrix c (permutationBasis b σ))).left y = x := by
  let R₀ := MvPolynomial (J × I) k
  have hi : constantMatrix (basisMatrix b c) * constantMatrix (basisMatrix c b) = 1 :=
    constant_inverse _ _ (basisMatrix_inverse c b) R₀
  obtain ⟨σ,y,hy⟩ := permutedPivotInclusion_cover (k := k)
    (constantMatrix (basisMatrix c b)) (constantMatrix (basisMatrix b c)) hi universal x
  have hm : permutedMatrix σ (constantMatrix (basisMatrix c b)) =
      constantMatrix (basisMatrix c (permutationBasis b σ)) := by
    rw [basisMatrix_permutation]
    rfl
  have hs : ∃ z : (pivotObject (k := k) (permutedMatrix σ (constantMatrix (basisMatrix c b)))
      universal).left, (pivotInclusion (k := k) (permutedMatrix σ (constantMatrix (basisMatrix c b)))
        universal).left z = x := ⟨y,hy⟩
  refine ⟨σ,?_⟩
  rw [hm] at hs
  exact hs

/-- Finitely many coordinate-permuted charts cover the entire existing glued scheme. -/
theorem permutationGluedChart_cover (b : Basis (I ⊕ J) k V)
    (x : basisGlued (k := k) (I := I) (J := J) (V := V)) :
    ∃ (σ : Equiv.Perm (I ⊕ J)) (y : (object k I J).left),
      basisGluedChart (permutationBasis b σ) y = x := by
  obtain ⟨c,z,hz⟩ := basisGluedChart_jointly_surjective x
  obtain ⟨σ,y,hy⟩ := permutationOverlap_cover b c z
  refine ⟨σ,(overlapSender (basisMatrix c (permutationBasis b σ))).left y,?_⟩
  have he := congrArg (fun f => f.left) (basisGluedChartOver_isPullback c (permutationBasis b σ)).w
  change (overlapInclusion (basisMatrix c (permutationBasis b σ))).left ≫ basisGluedChart c =
    (overlapSender (basisMatrix c (permutationBasis b σ))).left ≫ basisGluedChart (permutationBasis b σ) at he
  change ((overlapSender (basisMatrix c (permutationBasis b σ))).left ≫
    basisGluedChart (permutationBasis b σ)) y = x
  rw [← he]
  change basisGluedChart c ((overlapInclusion (basisMatrix c (permutationBasis b σ))).left y) = x
  rw [hy]
  exact hz

/-- Row permutation commutes with every scalar ring map. -/
theorem permutedMatrix_map {S : Type u} [CommRing S] (f : R → S)
    (σ : Equiv.Perm (I ⊕ J)) (M : Matrix (I ⊕ J) (I ⊕ J) R) :
    (permutedMatrix σ M).map f = permutedMatrix σ (M.map f) := rfl

/-- Both scalar bases retain the operator's entire graph vectors. -/
theorem scalar_transform_vector_between (b c : Basis (I ⊕ J) k V)
    (T : Type u) [CommRing T] [Algebra k T]
    (f : Module.End T (T ⊗[k] V)) (A : Matrix J I T)
    (h : IsUnit (pivot (LinearMap.toMatrix (b.baseChange T) (c.baseChange T) f) A).det)
    (x : I → T) :
    f (scalarEmbedding b T A x) = scalarEmbedding c T
      (transform (LinearMap.toMatrix (b.baseChange T) (c.baseChange T) f) A)
      ((pivot (LinearMap.toMatrix (b.baseChange T) (c.baseChange T) f) A).mulVec x) := by
  apply (c.baseChange T).equivFun.injective
  have hm := LinearMap.toMatrix_mulVec_repr (b.baseChange T) (c.baseChange T) f
    (scalarEmbedding b T A x)
  change (LinearMap.toMatrix (b.baseChange T) (c.baseChange T) f).mulVec
    ((b.baseChange T).equivFun ((b.baseChange T).equivFun.symm (embedding A x))) = _ at hm
  rw [LinearEquiv.apply_symm_apply] at hm
  change _ = (c.baseChange T).equivFun ((c.baseChange T).equivFun.symm _)
  rw [LinearEquiv.apply_symm_apply]
  simpa only [Basis.equivFun_apply] using hm.symm.trans (transform_vector _ A h x)

/-- Entire scalar graph image between two bases, without local image sections. -/
theorem scalar_transform_graph_between (b c : Basis (I ⊕ J) k V)
    (T : Type u) [CommRing T] [Algebra k T]
    (f : Module.End T (T ⊗[k] V)) (A : Matrix J I T)
    (h : IsUnit (pivot (LinearMap.toMatrix (b.baseChange T) (c.baseChange T) f) A).det) :
    (scalarGraph b T A).map f = scalarGraph c T
      (transform (LinearMap.toMatrix (b.baseChange T) (c.baseChange T) f) A) := by
  let M := LinearMap.toMatrix (b.baseChange T) (c.baseChange T) f
  apply le_antisymm
  · rintro z ⟨y,hy,rfl⟩
    rw [← scalarEmbedding_range] at hy
    obtain ⟨x,rfl⟩ := hy
    rw [scalar_transform_vector_between b c T f A h]
    rw [← scalarEmbedding_range]
    exact ⟨_,rfl⟩
  · intro z hz
    rw [← scalarEmbedding_range] at hz
    obtain ⟨x,rfl⟩ := hz
    refine ⟨scalarEmbedding b T A ((pivot M A)⁻¹.mulVec x),?_,?_⟩
    · rw [← scalarEmbedding_range]; exact ⟨_,rfl⟩
    · rw [scalar_transform_vector_between b c T f A h,Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ h,Matrix.one_mulVec]

/-- The receiving basis permutation gives EXACTLY the permuted rows. -/
theorem toMatrix_permutation (b : Basis (I ⊕ J) k V) (σ : Equiv.Perm (I ⊕ J))
    (T : Type u) [CommRing T] [Algebra k T] (f : Module.End T (T ⊗[k] V)) :
    LinearMap.toMatrix (b.baseChange T) ((permutationBasis b σ).baseChange T) f =
      permutedMatrix σ (LinearMap.toMatrix (b.baseChange T) (b.baseChange T) f) := by
  have he : (permutationBasis b σ).baseChange T = (b.baseChange T).reindex σ.symm := by
    ext i
    simp only [permutationBasis,Basis.baseChange_apply,Basis.reindex_apply,Equiv.symm_symm]
  rw [he]
  ext i j
  simp only [LinearMap.toMatrix_apply,Basis.repr_reindex_apply,Equiv.symm_symm,
    permutedMatrix,Matrix.submatrix_apply,id_eq]

/-- A finite affine cover by constant coordinate-permuted charts. -/
def permutationAffineCover (b : Basis (I ⊕ J) k V) :
    (basisGlued (k := k) (I := I) (J := J) (V := V)).OpenCover := by
  letI : ∀ σ : Equiv.Perm (I ⊕ J), IsOpenImmersion (basisGluedChart (permutationBasis b σ)) :=
    fun σ => basisGluedChart_open _
  exact OpenAtlasCartesian.chartCover (fun _ : Equiv.Perm (I ⊕ J) => (object k I J).left)
    (fun σ => basisGluedChart (permutationBasis b σ)) (permutationGluedChart_cover b)

/-- Finite-type geometry of the same glued scheme from its finite chart atlas. -/
theorem basisGluedBase_locallyFiniteType (b : Basis (I ⊕ J) k V) :
    LocallyOfFiniteType (basisGluedBase (k := k) (I := I) (J := J) (V := V)) := by
  let U := permutationAffineCover b
  haveI : ∀ i : U.I₀, IsAffine (U.X i) := fun _ => inferInstanceAs
    (IsAffine (Spec (CommRingCat.of (MvPolynomial (J × I) k))))
  apply HasRingHomProperty.of_source_openCover (P := @LocallyOfFiniteType) U
  intro i
  apply (HasRingHomProperty.iff_of_isAffine (P := @LocallyOfFiniteType)).mp
  change LocallyOfFiniteType (basisGluedChart (permutationBasis b (show Equiv.Perm (I ⊕ J) from i)) ≫
    basisGluedBase)
  rw [basisGluedChart_base]
  apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
  exact RingHom.finiteType_algebraMap.mpr inferInstance

/-- Compactness follows from the finite affine cover, not from projectivity. -/
theorem basisGlued_compact (b : Basis (I ⊕ J) k V) :
    CompactSpace (basisGlued (k := k) (I := I) (J := J) (V := V)) := by
  let U := permutationAffineCover b
  haveI : Finite U.I₀ := inferInstanceAs (Finite (Equiv.Perm (I ⊕ J)))
  haveI : ∀ i : U.I₀, CompactSpace (U.X i) := fun _ => inferInstanceAs
    (CompactSpace (Spec (CommRingCat.of (MvPolynomial (J × I) k))))
  exact U.compactSpace

theorem basisGluedBase_quasiCompact (b : Basis (I ⊕ J) k V) :
    QuasiCompact (basisGluedBase (k := k) (I := I) (J := J) (V := V)) := by
  letI := basisGlued_compact b
  exact quasiCompact_of_compactSpace _

/-- Every Scheme base change retains the finite-type geometry. -/
theorem basisGluedBaseChange_locallyFiniteType (b : Basis (I ⊕ J) k V)
    {T : Scheme.{u}} (t : T ⟶ NaiveOrthogonal.Base (A := k)) :
    LocallyOfFiniteType (pullback.snd (basisGluedBase (k := k) (I := I) (J := J) (V := V)) t) := by
  letI := basisGluedBase_locallyFiniteType b
  infer_instance

theorem basisGluedBaseChange_quasiCompact (b : Basis (I ⊕ J) k V)
    {T : Scheme.{u}} (t : T ⟶ NaiveOrthogonal.Base (A := k)) :
    QuasiCompact (pullback.snd (basisGluedBase (k := k) (I := I) (J := J) (V := V)) t) := by
  letI := basisGluedBase_quasiCompact b
  infer_instance

end LocalDensityMass.SubspaceGraphChart
