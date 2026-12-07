import LocalDensityMass.Foundations.FlagVarieties.SubspaceGraphChart
import LocalDensityMass.Foundations.AffineGeometry.Coordinates.ProjectiveChartOpen

/-! Graph transforms on the pivot determinant open. All matrices
and whole submodules use arbitrary commutative scalar rings. The localization
is ordinary principal localization. No Proj or flag gluing is inferred. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Module TensorProduct
open scoped BigOperators TensorProduct
universe u
namespace LocalDensityMass.SubspaceGraphChart
variable {R : Type u} {I J : Type} [CommRing R] [Fintype I] [Fintype J]
  [DecidableEq I] [DecidableEq J]

/-- The literal matrix whose columns generate the entire graph. -/
def frame (A : Matrix J I R) : Matrix (I ⊕ J) I R := Sum.elim (1 : Matrix I I R) A

theorem frame_mulVec (A : Matrix J I R) (x : I → R) :
    (frame A).mulVec x = embedding A x := by
  funext t
  cases t with
  | inl i =>
    change (1 : Matrix I I R).mulVec x i = x i
    exact congrFun (Matrix.one_mulVec x) i
  | inr j => rfl

/-- Top and bottom blocks of the transformed graph frame. -/
def pivot (M : Matrix (I ⊕ J) (I ⊕ J) R) (A : Matrix J I R) : Matrix I I R :=
  (M * frame A).submatrix Sum.inl id

def lower (M : Matrix (I ⊕ J) (I ⊕ J) R) (A : Matrix J I R) : Matrix J I R :=
  (M * frame A).submatrix Sum.inr id

def transform (M : Matrix (I ⊕ J) (I ⊕ J) R) (A : Matrix J I R) : Matrix J I R :=
  lower M A * (pivot M A)⁻¹

/-- Both full column blocks, without pointwise rank or reducedness assumptions. -/
theorem frame_transform (M : Matrix (I ⊕ J) (I ⊕ J) R) (A : Matrix J I R)
    (h : IsUnit (pivot M A).det) :
    M * frame A * (pivot M A)⁻¹ = frame (transform M A) := by
  ext t i
  cases t with
  | inl j =>
    have he := congrArg (fun Q : Matrix I I R => Q j i) (Matrix.mul_nonsing_inv _ h)
    exact he
  | inr j => rfl

/-- Exact forward image of every graph vector. -/
theorem transform_vector (M : Matrix (I ⊕ J) (I ⊕ J) R) (A : Matrix J I R)
    (h : IsUnit (pivot M A).det) (x : I → R) :
    M.mulVec (embedding A x) = embedding (transform M A) ((pivot M A).mulVec x) := by
  have he := frame_transform M A h
  have hf : M * frame A = frame (transform M A) * pivot M A := by
    rw [← he,Matrix.mul_assoc,Matrix.nonsing_inv_mul _ h,Matrix.mul_one]
  have hz := congrArg (fun Q : Matrix (I ⊕ J) I R => Q.mulVec x) hf
  simpa only [← Matrix.mulVec_mulVec,frame_mulVec] using hz

/-- Equality of entire represented submodules. No local or field-point lifts. -/
theorem transform_graph (M : Matrix (I ⊕ J) (I ⊕ J) R) (A : Matrix J I R)
    (h : IsUnit (pivot M A).det) :
    (graph A).map M.mulVecLin = graph (transform M A) := by
  apply le_antisymm
  · rintro z ⟨y,⟨x,rfl⟩,rfl⟩
    exact ⟨_,(transform_vector M A h x).symm⟩
  · rintro z ⟨x,rfl⟩
    refine ⟨embedding A ((pivot M A)⁻¹.mulVec x),⟨_,rfl⟩,?_⟩
    rw [show M.mulVecLin _ = M.mulVec _ from rfl,transform_vector M A h]
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ h,Matrix.one_mulVec]

/-- The OLD inverse array gives the inverse frame, not an image section. -/
theorem inverse_frame (M N : Matrix (I ⊕ J) (I ⊕ J) R) (hNM : N * M = 1)
    (A : Matrix J I R) (h : IsUnit (pivot M A).det) :
    N * frame (transform M A) = frame A * (pivot M A)⁻¹ := by
  rw [← frame_transform M A h,← Matrix.mul_assoc,← Matrix.mul_assoc,hNM,Matrix.one_mul]

theorem inverse_pivot (M N : Matrix (I ⊕ J) (I ⊕ J) R) (hNM : N * M = 1)
    (A : Matrix J I R) (h : IsUnit (pivot M A).det) :
    pivot N (transform M A) = (pivot M A)⁻¹ := by
  have he := congrArg (fun Q : Matrix (I ⊕ J) I R => Q.submatrix Sum.inl id)
    (inverse_frame M N hNM A h)
  calc
    _ = (frame A * (pivot M A)⁻¹).submatrix Sum.inl id := he
    _ = _ := by
      ext i j
      change ((1 : Matrix I I R) * (pivot M A)⁻¹) i j = _
      rw [Matrix.one_mul]

theorem inverse_pivot_unit (M N : Matrix (I ⊕ J) (I ⊕ J) R) (hNM : N * M = 1)
    (A : Matrix J I R) (h : IsUnit (pivot M A).det) :
    IsUnit (pivot N (transform M A)).det := by
  rw [inverse_pivot M N hNM A h]
  exact Matrix.isUnit_nonsing_inv_det _ h

/-- Applying the inverse array recovers the matrix. -/
theorem inverse_transform (M N : Matrix (I ⊕ J) (I ⊕ J) R) (hNM : N * M = 1)
    (A : Matrix J I R) (h : IsUnit (pivot M A).det) :
    transform N (transform M A) = A := by
  have he := congrArg (fun Q : Matrix (I ⊕ J) I R => Q.submatrix Sum.inr id)
    (inverse_frame M N hNM A h)
  have hl : lower N (transform M A) = A * (pivot M A)⁻¹ := by
    exact he
  rw [transform,hl,inverse_pivot M N hNM A h,Matrix.nonsing_inv_nonsing_inv _ h,
    Matrix.mul_assoc,Matrix.nonsing_inv_mul _ h,Matrix.mul_one]

/-- Ring-map compatibility uses the invertible pivot, even over nonreduced rings. -/
theorem pivot_map {S : Type u} [CommRing S] (f : R →+* S)
    (M : Matrix (I ⊕ J) (I ⊕ J) R) (A : Matrix J I R) :
    pivot (M.map f) (A.map f) = (pivot M A).map f := by
  ext i j
  change ∑ t, f (M (Sum.inl i) t) * frame (A.map f) t j = f (∑ t, M (Sum.inl i) t * frame A t j)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro t _
  cases t with
  | inl t =>
    change f (M (Sum.inl i) (Sum.inl t)) * (1 : Matrix I I S) t j =
      f (M (Sum.inl i) (Sum.inl t) * (1 : Matrix I I R) t j)
    by_cases ht : t = j <;> simp [ht,Matrix.one_apply]
  | inr t =>
    change f (M (Sum.inl i) (Sum.inr t)) * f (A t j) = f (M (Sum.inl i) (Sum.inr t) * A t j)
    exact (map_mul f _ _).symm

theorem lower_map {S : Type u} [CommRing S] (f : R →+* S)
    (M : Matrix (I ⊕ J) (I ⊕ J) R) (A : Matrix J I R) :
    lower (M.map f) (A.map f) = (lower M A).map f := by
  ext i j
  change ∑ t, f (M (Sum.inr i) t) * frame (A.map f) t j = f (∑ t, M (Sum.inr i) t * frame A t j)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro t _
  cases t with
  | inl t =>
    change f (M (Sum.inr i) (Sum.inl t)) * (1 : Matrix I I S) t j =
      f (M (Sum.inr i) (Sum.inl t) * (1 : Matrix I I R) t j)
    by_cases ht : t = j <;> simp [ht,Matrix.one_apply]
  | inr t =>
    change f (M (Sum.inr i) (Sum.inr t)) * f (A t j) = f (M (Sum.inr i) (Sum.inr t) * A t j)
    exact (map_mul f _ _).symm

theorem transform_map {S : Type u} [CommRing S] (f : R →+* S)
    (M : Matrix (I ⊕ J) (I ⊕ J) R) (A : Matrix J I R)
    (h : IsUnit (pivot M A).det) :
    transform (M.map f) (A.map f) = (transform M A).map f := by
  have he : ((pivot M A).map f)⁻¹ = ((pivot M A)⁻¹).map f := by
    apply Matrix.inv_eq_left_inv
    rw [← RingHom.mapMatrix_apply,← RingHom.mapMatrix_apply,← map_mul,
      Matrix.nonsing_inv_mul _ h,map_one]
  rw [transform,pivot_map,lower_map,he]
  ext j i
  simp [transform,Matrix.mul_apply,Matrix.map_apply,map_sum,map_mul]


variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]
  (b : Basis (I ⊕ J) k V) (T : Type u) [CommRing T] [Algebra k T]

/-- Transport the exact vector identity through the same scalar basis. -/
theorem scalar_transform_vector (f : Module.End T (T ⊗[k] V)) (A : Matrix J I T)
    (h : IsUnit (pivot (LinearMap.toMatrix (b.baseChange T) (b.baseChange T) f) A).det)
    (x : I → T) :
    f (scalarEmbedding b T A x) = scalarEmbedding b T
      (transform (LinearMap.toMatrix (b.baseChange T) (b.baseChange T) f) A)
      ((pivot (LinearMap.toMatrix (b.baseChange T) (b.baseChange T) f) A).mulVec x) := by
  apply (b.baseChange T).equivFun.injective
  have hm := LinearMap.toMatrix_mulVec_repr (b.baseChange T) (b.baseChange T) f
    (scalarEmbedding b T A x)
  change (LinearMap.toMatrix (b.baseChange T) (b.baseChange T) f).mulVec
    ((b.baseChange T).equivFun ((b.baseChange T).equivFun.symm (embedding A x))) = _ at hm
  rw [LinearEquiv.apply_symm_apply] at hm
  change _ = (b.baseChange T).equivFun ((b.baseChange T).equivFun.symm _)
  rw [LinearEquiv.apply_symm_apply]
  simpa only [Basis.equivFun_apply] using hm.symm.trans (transform_vector _ A h x)

/-- Entire tensor submodule image, not just a spanning-vector inclusion. -/
theorem scalar_transform_graph (f : Module.End T (T ⊗[k] V)) (A : Matrix J I T)
    (h : IsUnit (pivot (LinearMap.toMatrix (b.baseChange T) (b.baseChange T) f) A).det) :
    (scalarGraph b T A).map f =
      scalarGraph b T (transform (LinearMap.toMatrix (b.baseChange T) (b.baseChange T) f) A) := by
  let M := LinearMap.toMatrix (b.baseChange T) (b.baseChange T) f
  apply le_antisymm
  · rintro z ⟨y,hy,rfl⟩
    rw [← scalarEmbedding_range] at hy
    obtain ⟨x,rfl⟩ := hy
    rw [scalar_transform_vector b T f A h]
    rw [← scalarEmbedding_range]
    exact ⟨_,rfl⟩
  · intro z hz
    rw [← scalarEmbedding_range] at hz
    obtain ⟨x,rfl⟩ := hz
    refine ⟨scalarEmbedding b T A ((pivot M A)⁻¹.mulVec x),?_,?_⟩
    · rw [← scalarEmbedding_range]; exact ⟨_,rfl⟩
    · rw [scalar_transform_vector b T f A h,Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ h,Matrix.one_mulVec]

end LocalDensityMass.SubspaceGraphChart

namespace LocalDensityMass.SubspaceGraphChart
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R]
  {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  (M : Matrix (I ⊕ J) (I ⊕ J) R) (A : Matrix J I R)

/-- The entire principal localization of the pivot determinant. -/
abbrev pivotRing := Localization.Away (pivot M A).det
abbrev pivotObject := AffineEtaleReduction.affine (A := k) (pivotRing M A)

def pivotInclusion : pivotObject (k := k) M A ⟶ AffineEtaleReduction.affine (A := k) R :=
  RepresentationProjectiveCharts.localizationInclusion (k := k) (pivot M A).det

theorem pivotInclusion_open : IsOpenImmersion (pivotInclusion (k := k) M A).left :=
  RepresentationProjectiveCharts.localizationInclusion_isOpenImmersion _

theorem localized_pivot_unit :
    IsUnit (pivot (M.map (algebraMap R (pivotRing M A)))
      (A.map (algebraMap R (pivotRing M A)))).det := by
  rw [pivot_map]
  change IsUnit ((algebraMap R (pivotRing M A)).mapMatrix (pivot M A)).det
  rw [← RingHom.map_det]
  exact IsLocalization.Away.algebraMap_isUnit _

/-- Regular morphism from the whole pivot localization to the same graph chart. -/
def pivotMorphism : pivotObject (k := k) M A ⟶ object k I J :=
  AffineEtaleReduction.affineMap (MvPolynomial.aeval (fun ji : J × I =>
    transform (M.map (algebraMap R (pivotRing M A)))
      (A.map (algebraMap R (pivotRing M A))) ji.1 ji.2))

/-- Exact all-test coordinates of the regular morphism after any genuine base point. -/
theorem pivotMorphism_coordinates (X : Over (NaiveOrthogonal.Base (A := k)))
    (q : X ⟶ pivotObject (k := k) M A) :
    coordinates (q ≫ pivotMorphism (k := k) M A) =
      transform (M.map ((NaiveOrthogonal.affineOverHomEquiv _ X q).comp
        (IsScalarTower.toAlgHom k R (pivotRing M A)) : R →ₐ[k] NaiveOrthogonal.globalRing X))
        (A.map ((NaiveOrthogonal.affineOverHomEquiv _ X q).comp
        (IsScalarTower.toAlgHom k R (pivotRing M A)) : R →ₐ[k] NaiveOrthogonal.globalRing X)) := by
  have ht := transform_map (NaiveOrthogonal.affineOverHomEquiv _ X q).toRingHom
    (M.map (algebraMap R (pivotRing M A))) (A.map (algebraMap R (pivotRing M A)))
    (localized_pivot_unit M A)
  ext j i
  change NaiveOrthogonal.affineOverHomEquiv _ X
    (q ≫ AffineEtaleReduction.affineMap _) (MvPolynomial.X (j,i)) = _
  rw [SmoothSchemeCenterFactorization.coordinates_postcompose]
  simp only [AlgHom.comp_apply,MvPolynomial.aeval_X]
  exact (congrFun (congrFun ht j) i).symm

/-- Every test point of the open has its represented pivot invertible. -/
theorem pivot_test_unit (X : Over (NaiveOrthogonal.Base (A := k)))
    (q : X ⟶ pivotObject (k := k) M A) :
    IsUnit (pivot
      (M.map (NaiveOrthogonal.affineOverHomEquiv R X (q ≫ pivotInclusion (k := k) M A)))
      (A.map (NaiveOrthogonal.affineOverHomEquiv R X (q ≫ pivotInclusion (k := k) M A)))).det := by
  let f := NaiveOrthogonal.affineOverHomEquiv R X (q ≫ pivotInclusion (k := k) M A)
  change IsUnit (pivot (M.map f.toRingHom) (A.map f.toRingHom)).det
  rw [pivot_map f.toRingHom M A]
  change IsUnit ((NaiveOrthogonal.affineOverHomEquiv R X
    (q ≫ pivotInclusion (k := k) M A)).toRingHom.mapMatrix (pivot M A)).det
  rw [← RingHom.map_det,pivotInclusion,RepresentationProjectiveCharts.localizationInclusion,
    SmoothSchemeCenterFactorization.coordinates_postcompose]
  exact (IsLocalization.Away.algebraMap_isUnit (pivot M A).det).map
    (NaiveOrthogonal.affineOverHomEquiv _ X q).toMonoidHom

/-- Every unit determinant gives a UNIQUE whole regular factor into this open. -/
theorem pivotInclusion_lift_iff (X : Over (NaiveOrthogonal.Base (A := k)))
    (p : X ⟶ AffineEtaleReduction.affine (A := k) R) :
    (∃! q : X ⟶ pivotObject (k := k) M A, q ≫ pivotInclusion (k := k) M A = p) ↔
      IsUnit (NaiveOrthogonal.affineOverHomEquiv R X p (pivot M A).det) := by
  letI := pivotInclusion_open (k := k) M A
  letI : Mono (pivotInclusion (k := k) M A).left := inferInstance
  constructor
  · rintro ⟨q,rfl,_⟩
    rw [pivotInclusion,RepresentationProjectiveCharts.localizationInclusion,
      SmoothSchemeCenterFactorization.coordinates_postcompose]
    exact (IsLocalization.Away.algebraMap_isUnit (pivot M A).det).map
      (NaiveOrthogonal.affineOverHomEquiv _ X q).toMonoidHom
  · intro h
    let f := NaiveOrthogonal.affineOverHomEquiv R X p
    let g : pivotRing M A →ₐ[k] NaiveOrthogonal.globalRing X :=
      IsLocalization.Away.liftAlgHom (pivot M A).det (f := f) h
    let q := (NaiveOrthogonal.affineOverHomEquiv (pivotRing M A) X).symm g
    have hq : q ≫ pivotInclusion (k := k) M A = p := by
      apply (NaiveOrthogonal.affineOverHomEquiv R X).injective
      rw [pivotInclusion,RepresentationProjectiveCharts.localizationInclusion,
      SmoothSchemeCenterFactorization.coordinates_postcompose]
      change ((NaiveOrthogonal.affineOverHomEquiv _ X) q).comp _ = f
      rw [Equiv.apply_symm_apply]
      ext x
      exact IsLocalization.Away.lift_eq (pivot M A).det h x
    refine ⟨q,hq,?_⟩
    intro z hz
    apply Over.OverMorphism.ext
    exact (cancel_mono (pivotInclusion (k := k) M A).left).mp
      (congrArg (fun f => f.left) (hz.trans hq.symm))

end LocalDensityMass.SubspaceGraphChart

namespace LocalDensityMass.SubspaceGraphChart
variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]
  {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
  (a : Basis α k V) (b : Basis β k V)

/-- Scalar extension preserves the change-of-basis coefficients. -/
theorem basisChange_matrix (T : Type u) [CommRing T] [Algebra k T] :
    (LinearMap.toMatrix a b LinearMap.id).map (algebraMap k T) =
      LinearMap.toMatrix (a.baseChange T) (b.baseChange T) LinearMap.id := by
  ext i j
  simp only [Matrix.map_apply,LinearMap.toMatrix_apply,LinearMap.id_apply,
    Basis.baseChange_apply,Basis.baseChange_repr_tmul]
  simp [Algebra.smul_def]

theorem operator_matrix_change (T : Type u) [CommRing T] [Algebra k T] (M : Matrix α α T) :
    LinearMap.toMatrix (b.baseChange T) (b.baseChange T)
      (Matrix.toLin (a.baseChange T) (a.baseChange T) M) =
      (LinearMap.toMatrix a b LinearMap.id).map (algebraMap k T) * M *
        (LinearMap.toMatrix b a LinearMap.id).map (algebraMap k T) := by
  rw [basisChange_matrix,basisChange_matrix]
  let f := Matrix.toLin (a.baseChange T) (a.baseChange T) M
  calc
    _ = LinearMap.toMatrix (a.baseChange T) (b.baseChange T) LinearMap.id *
        LinearMap.toMatrix (a.baseChange T) (a.baseChange T) f *
        LinearMap.toMatrix (b.baseChange T) (a.baseChange T) LinearMap.id := by
      rw [← LinearMap.toMatrix_comp,← LinearMap.toMatrix_comp]
      rfl
    _ = _ := by rw [LinearMap.toMatrix_toLin]

/-- Whole basis transport is natural for every scalar algebra map. -/
theorem operator_matrix_natural {T S : Type u} [CommRing T] [Algebra k T]
    [CommRing S] [Algebra k S] (f : T →ₐ[k] S) (M : Matrix α α T) :
    LinearMap.toMatrix (b.baseChange S) (b.baseChange S)
      (Matrix.toLin (a.baseChange S) (a.baseChange S) (M.map f)) =
      (LinearMap.toMatrix (b.baseChange T) (b.baseChange T)
        (Matrix.toLin (a.baseChange T) (a.baseChange T) M)).map f := by
  rw [operator_matrix_change,operator_matrix_change]
  ext i j
  simp [Matrix.map_apply,Matrix.mul_apply,map_sum,map_mul,AlgHom.commutes]


/-- Typed coefficient equality avoids unfolding particular matrix points in transport proofs. -/
theorem operator_matrix_natural_eq {T S : Type u} [CommRing T] [Algebra k T]
    [CommRing S] [Algebra k S] (f : T →ₐ[k] S) (M : Matrix α α T) (N : Matrix α α S)
    (h : N = M.map f) :
    LinearMap.toMatrix (b.baseChange S) (b.baseChange S)
      (Matrix.toLin (a.baseChange S) (a.baseChange S) N) =
      (LinearMap.toMatrix (b.baseChange T) (b.baseChange T)
        (Matrix.toLin (a.baseChange T) (a.baseChange T) M)).map f := by
  rw [h]
  exact operator_matrix_natural a b f M

end LocalDensityMass.SubspaceGraphChart
