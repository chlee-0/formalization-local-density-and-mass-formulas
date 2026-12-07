import LocalDensityMass.Foundations.FlagVarieties.SubspaceGraphTransform

/-! Principal-open graph overlaps for constant coordinate matrices.
The basis interpretation identifies entire submodules in one tensor carrier. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Module TensorProduct
universe u
namespace LocalDensityMass.SubspaceGraphChart
variable {k : Type u} [Field k] {I J : Type}
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- Universal graph matrix in the EXISTING polynomial chart ring. -/
def universal : Matrix J I (MvPolynomial (J × I) k) := fun j i => MvPolynomial.X (j,i)

theorem universal_evaluation (X : Over (NaiveOrthogonal.Base (A := k)))
    (q : X ⟶ object k I J) :
    (universal (k := k) (I := I) (J := J)).map
      (NaiveOrthogonal.affineOverHomEquiv _ X q) = coordinates q := rfl

def constantMatrix (M : Matrix (I ⊕ J) (I ⊕ J) k) :
    Matrix (I ⊕ J) (I ⊕ J) (MvPolynomial (J × I) k) := M.map (algebraMap k _)

theorem constantMatrix_evaluation (M : Matrix (I ⊕ J) (I ⊕ J) k)
    (X : Over (NaiveOrthogonal.Base (A := k))) (q : X ⟶ object k I J) :
    (constantMatrix M).map (NaiveOrthogonal.affineOverHomEquiv _ X q) =
      M.map (algebraMap k (NaiveOrthogonal.globalRing X)) := by
  ext i j
  exact (NaiveOrthogonal.affineOverHomEquiv _ X q).commutes _

/-- The entire literal pivot localization in the old graph chart. -/
abbrev overlapObject (M : Matrix (I ⊕ J) (I ⊕ J) k) :=
  pivotObject (k := k) (constantMatrix M) universal

def overlapInclusion (M : Matrix (I ⊕ J) (I ⊕ J) k) :
    overlapObject M ⟶ object k I J := pivotInclusion _ _

def overlapSender (M : Matrix (I ⊕ J) (I ⊕ J) k) :
    overlapObject M ⟶ object k I J := pivotMorphism _ _

theorem overlapInclusion_open (M : Matrix (I ⊕ J) (I ⊕ J) k) :
    IsOpenImmersion (overlapInclusion M).left := pivotInclusion_open _ _

/-- Every Scheme has the transition coordinates. -/
theorem overlapSender_coordinates (M : Matrix (I ⊕ J) (I ⊕ J) k)
    (X : Over (NaiveOrthogonal.Base (A := k))) (z : X ⟶ overlapObject M) :
    coordinates (z ≫ overlapSender M) =
      transform (M.map (algebraMap k (NaiveOrthogonal.globalRing X)))
        (coordinates (z ≫ overlapInclusion M)) := by
  have h : coordinates (z ≫ overlapSender M) =
      transform ((constantMatrix M).map
        (NaiveOrthogonal.affineOverHomEquiv _ X (z ≫ overlapInclusion M)))
        (universal.map (NaiveOrthogonal.affineOverHomEquiv _ X (z ≫ overlapInclusion M))) := by
    rw [overlapInclusion,pivotInclusion,RepresentationProjectiveCharts.localizationInclusion,
      SmoothSchemeCenterFactorization.coordinates_postcompose]
    exact pivotMorphism_coordinates _ _ X z
  rw [constantMatrix_evaluation,universal_evaluation] at h
  exact h

theorem overlap_test_unit (M : Matrix (I ⊕ J) (I ⊕ J) k)
    (X : Over (NaiveOrthogonal.Base (A := k))) (z : X ⟶ overlapObject M) :
    IsUnit (pivot (M.map (algebraMap k (NaiveOrthogonal.globalRing X)))
      (coordinates (z ≫ overlapInclusion M))).det := by
  have h := pivot_test_unit (constantMatrix M) (universal (k := k) (I := I) (J := J)) X z
  rw [constantMatrix_evaluation,universal_evaluation] at h
  exact h

/-- The overlap domain has UNIQUE whole lifts on arbitrary Scheme tests. -/
theorem overlapInclusion_lift_iff (M : Matrix (I ⊕ J) (I ⊕ J) k)
    (X : Over (NaiveOrthogonal.Base (A := k))) (q : X ⟶ object k I J) :
    (∃! z : X ⟶ overlapObject M, z ≫ overlapInclusion M = q) ↔
      IsUnit (pivot (M.map (algebraMap k (NaiveOrthogonal.globalRing X))) (coordinates q)).det := by
  have h := pivotInclusion_lift_iff (constantMatrix M) (universal (k := k) (I := I) (J := J)) X q
  have he := (RingHom.map_det (NaiveOrthogonal.affineOverHomEquiv _ X q).toRingHom
    (pivot (constantMatrix M) universal)).trans
      (congrArg Matrix.det (pivot_map (NaiveOrthogonal.affineOverHomEquiv _ X q).toRingHom
        (constantMatrix M) universal)).symm
  change NaiveOrthogonal.affineOverHomEquiv _ X q (pivot (constantMatrix M) universal).det =
    (pivot ((constantMatrix M).map (NaiveOrthogonal.affineOverHomEquiv _ X q))
      (universal.map (NaiveOrthogonal.affineOverHomEquiv _ X q))).det at he
  rw [constantMatrix_evaluation,universal_evaluation] at he
  rw [he] at h
  exact h

/-- The unique regular domain factor. -/
def overlapLift (M : Matrix (I ⊕ J) (I ⊕ J) k)
    (X : Over (NaiveOrthogonal.Base (A := k))) (q : X ⟶ object k I J)
    (h : IsUnit (pivot (M.map (algebraMap k (NaiveOrthogonal.globalRing X))) (coordinates q)).det) :
    X ⟶ overlapObject M := Classical.choose ((overlapInclusion_lift_iff M X q).mpr h)

theorem overlapLift_fac (M : Matrix (I ⊕ J) (I ⊕ J) k)
    (X : Over (NaiveOrthogonal.Base (A := k))) (q : X ⟶ object k I J)
    (h : IsUnit (pivot (M.map (algebraMap k (NaiveOrthogonal.globalRing X))) (coordinates q)).det) :
    overlapLift M X q h ≫ overlapInclusion M = q :=
  (Classical.choose_spec ((overlapInclusion_lift_iff M X q).mpr h)).1

/-- Scalar extension preserves the inverse-matrix equation. -/
theorem constant_inverse (M N : Matrix (I ⊕ J) (I ⊕ J) k) (hNM : N * M = 1)
    (T : Type u) [CommRing T] [Algebra k T] :
    N.map (algebraMap k T) * M.map (algebraMap k T) = 1 := by
  rw [← RingHom.mapMatrix_apply,← RingHom.mapMatrix_apply,← map_mul,hNM,map_one]

/-- The reverse domain condition follows from the inverse matrix. -/
theorem overlap_reverse_unit (M N : Matrix (I ⊕ J) (I ⊕ J) k) (hNM : N * M = 1) :
    IsUnit (pivot (N.map (algebraMap k (NaiveOrthogonal.globalRing (overlapObject M))))
      (coordinates (overlapSender M))).det := by
  have he := overlapSender_coordinates M (overlapObject M) (𝟙 _)
  simp only [Category.id_comp] at he
  rw [he]
  exact inverse_pivot_unit _ _ (constant_inverse M N hNM _) _
    (overlap_test_unit M _ (𝟙 _))

def overlapTransition (M N : Matrix (I ⊕ J) (I ⊕ J) k) (hNM : N * M = 1) :
    overlapObject M ⟶ overlapObject N :=
  overlapLift N (overlapObject M) (overlapSender M) (overlap_reverse_unit M N hNM)

theorem overlapTransition_fac (M N : Matrix (I ⊕ J) (I ⊕ J) k) (hNM : N * M = 1) :
    overlapTransition M N hNM ≫ overlapInclusion N = overlapSender M :=
  overlapLift_fac _ _ _ _

/-- The reverse regular sender recovers the chart projection. -/
theorem overlapTransition_sender (M N : Matrix (I ⊕ J) (I ⊕ J) k) (hNM : N * M = 1) :
    overlapTransition M N hNM ≫ overlapSender N = overlapInclusion M := by
  apply hom_ext
  rw [overlapSender_coordinates,overlapTransition_fac]
  have he := overlapSender_coordinates M (overlapObject M) (𝟙 _)
  simp only [Category.id_comp] at he
  rw [he]
  exact inverse_transform _ _ (constant_inverse M N hNM _) _ (overlap_test_unit M _ (𝟙 _))

theorem overlapTransition_inverse (M N : Matrix (I ⊕ J) (I ⊕ J) k)
    (hNM : N * M = 1) (hMN : M * N = 1) :
    overlapTransition M N hNM ≫ overlapTransition N M hMN = 𝟙 _ := by
  letI := overlapInclusion_open M
  letI : Mono (overlapInclusion M).left := inferInstance
  apply Over.OverMorphism.ext
  apply (cancel_mono (overlapInclusion M).left).mp
  have he : overlapTransition M N hNM ≫ overlapTransition N M hMN ≫ overlapInclusion M =
      overlapInclusion M := by
    rw [overlapTransition_fac,overlapTransition_sender]
  simpa only [Over.comp_left,Over.id_left,Category.assoc,Category.id_comp] using
    congrArg (fun f => f.left) he

/-- Both regular maps form an overlap Iso of the old affine charts. -/
def overlapIso (M N : Matrix (I ⊕ J) (I ⊕ J) k)
    (hNM : N * M = 1) (hMN : M * N = 1) : overlapObject M ≅ overlapObject N where
  hom := overlapTransition M N hNM
  inv := overlapTransition N M hMN
  hom_inv_id := overlapTransition_inverse M N hNM hMN
  inv_hom_id := overlapTransition_inverse N M hMN hNM

theorem overlapIso_hom_inclusion (M N : Matrix (I ⊕ J) (I ⊕ J) k)
    (hNM : N * M = 1) (hMN : M * N = 1) :
    (overlapIso M N hNM hMN).hom ≫ overlapInclusion N = overlapSender M :=
  overlapTransition_fac M N hNM

theorem overlapIso_inv_inclusion (M N : Matrix (I ⊕ J) (I ⊕ J) k)
    (hNM : N * M = 1) (hMN : M * N = 1) :
    (overlapIso M N hNM hMN).inv ≫ overlapInclusion M = overlapSender N :=
  overlapTransition_fac N M hMN

variable {V : Type u} [AddCommGroup V] [Module k V]
  (b c : Basis (I ⊕ J) k V)

/-- Change of coordinates in the same carrier. -/
def basisMatrix : Matrix (I ⊕ J) (I ⊕ J) k := LinearMap.toMatrix b c LinearMap.id

theorem basisMatrix_inverse : basisMatrix c b * basisMatrix b c = 1 := by
  rw [basisMatrix,basisMatrix,← LinearMap.toMatrix_comp]
  simpa only [LinearMap.id_comp] using LinearMap.toMatrix_id b

def basisOverlapIso : overlapObject (basisMatrix b c) ≅ overlapObject (basisMatrix c b) :=
  overlapIso _ _ (basisMatrix_inverse b c) (basisMatrix_inverse c b)

/-- Exact vector identity in the same scalar-extended module. -/
theorem scalarEmbedding_basis_change (T : Type u) [CommRing T] [Algebra k T]
    (A : Matrix J I T) (h : IsUnit (pivot ((basisMatrix b c).map (algebraMap k T)) A).det)
    (x : I → T) :
    scalarEmbedding b T A x = scalarEmbedding c T
      (transform ((basisMatrix b c).map (algebraMap k T)) A)
      ((pivot ((basisMatrix b c).map (algebraMap k T)) A).mulVec x) := by
  apply (c.baseChange T).equivFun.injective
  have hm := LinearMap.toMatrix_mulVec_repr (b.baseChange T) (c.baseChange T)
    LinearMap.id (scalarEmbedding b T A x)
  rw [← basisChange_matrix b c T] at hm
  change ((basisMatrix b c).map (algebraMap k T)).mulVec
    ((b.baseChange T).equivFun ((b.baseChange T).equivFun.symm (embedding A x))) = _ at hm
  rw [LinearEquiv.apply_symm_apply] at hm
  change _ = (c.baseChange T).equivFun ((c.baseChange T).equivFun.symm _)
  rw [LinearEquiv.apply_symm_apply]
  simpa only [Basis.equivFun_apply,LinearMap.id_apply] using
    hm.symm.trans (transform_vector _ A h x)

/-- Both inclusions identify the entire family, over every scalar ring. -/
theorem scalarGraph_basis_change (T : Type u) [CommRing T] [Algebra k T]
    (A : Matrix J I T) (h : IsUnit (pivot ((basisMatrix b c).map (algebraMap k T)) A).det) :
    scalarGraph b T A = scalarGraph c T (transform ((basisMatrix b c).map (algebraMap k T)) A) := by
  let P := pivot ((basisMatrix b c).map (algebraMap k T)) A
  apply le_antisymm
  · intro z hz
    rw [← scalarEmbedding_range] at hz ⊢
    obtain ⟨x,rfl⟩ := hz
    exact ⟨_,(scalarEmbedding_basis_change b c T A h x).symm⟩
  · intro z hz
    rw [← scalarEmbedding_range] at hz ⊢
    obtain ⟨x,rfl⟩ := hz
    refine ⟨P⁻¹.mulVec x,?_⟩
    rw [scalarEmbedding_basis_change b c T A h,Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ h,Matrix.one_mulVec]

/-- The overlap Iso identifies the entire scalar family on every Scheme. -/
theorem basisOverlap_family (X : Over (NaiveOrthogonal.Base (A := k)))
    (z : X ⟶ overlapObject (basisMatrix b c)) :
    scalarGraph b (NaiveOrthogonal.globalRing X)
      (coordinates (z ≫ overlapInclusion (basisMatrix b c))) =
    scalarGraph c (NaiveOrthogonal.globalRing X)
      (coordinates (z ≫ (basisOverlapIso b c).hom ≫ overlapInclusion (basisMatrix c b))) := by
  have he := overlapIso_hom_inclusion (basisMatrix b c) (basisMatrix c b)
    (basisMatrix_inverse b c) (basisMatrix_inverse c b)
  change scalarGraph b _ _ = scalarGraph c _ (coordinates (z ≫
    (overlapIso (basisMatrix b c) (basisMatrix c b) (basisMatrix_inverse b c)
      (basisMatrix_inverse c b)).hom ≫ overlapInclusion (basisMatrix c b)))
  rw [he,overlapSender_coordinates]
  exact scalarGraph_basis_change b c _ _ (overlap_test_unit _ X z)

/-- Equality of whole graph families makes the pivot surjective. -/
theorem pivot_surjective_of_scalarGraph_eq (T : Type u) [CommRing T] [Algebra k T]
    (A B : Matrix J I T) (h : scalarGraph b T A = scalarGraph c T B) :
    Function.Surjective (pivot ((basisMatrix b c).map (algebraMap k T)) A).mulVec := by
  intro x
  have hz : scalarEmbedding c T B x ∈ scalarGraph b T A := by
    rw [h,← scalarEmbedding_range]
    exact ⟨x,rfl⟩
  rw [← scalarEmbedding_range] at hz
  obtain ⟨y,hy⟩ := hz
  refine ⟨y,?_⟩
  have hm := LinearMap.toMatrix_mulVec_repr (b.baseChange T) (c.baseChange T)
    LinearMap.id (scalarEmbedding b T A y)
  rw [← basisChange_matrix b c T] at hm
  change ((basisMatrix b c).map (algebraMap k T)).mulVec
    ((b.baseChange T).equivFun ((b.baseChange T).equivFun.symm (embedding A y))) = _ at hm
  rw [LinearEquiv.apply_symm_apply] at hm
  have he : ((basisMatrix b c).map (algebraMap k T)).mulVec (embedding A y) = embedding B x := by
    calc
      _ = (c.baseChange T).equivFun (scalarEmbedding b T A y) := hm
      _ = _ := by
        rw [hy]
        exact (c.baseChange T).equivFun.apply_symm_apply _
  funext i
  have hi := congrFun he (Sum.inl i)
  rw [← frame_mulVec,Matrix.mulVec_mulVec] at hi
  exact hi

/-- A square finite matrix with surjective vector map has a unit determinant. -/
theorem unit_det_of_mulVec_surjective {T : Type u} [CommRing T] (P : Matrix I I T)
    (h : Function.Surjective P.mulVec) : IsUnit P.det := by
  classical
  choose y hy using h
  let Q : Matrix I I T := fun i j => y (Pi.single j 1) i
  have hPQ : P * Q = 1 := by
    ext i j
    change (∑ t, P i t * y (Pi.single j 1) t) = (1 : Matrix I I T) i j
    by_cases hij : i = j
    · subst j
      simpa [Matrix.mulVec,dotProduct,Matrix.one_apply] using congrFun (hy (Pi.single i 1)) i
    · have hji : j ≠ i := Ne.symm hij
      simpa [Matrix.mulVec,dotProduct,Matrix.one_apply,hij,hji] using congrFun (hy (Pi.single j 1)) i
  apply isUnit_of_mul_isUnit_left (x := P.det) (y := Q.det)
  rw [← Matrix.det_mul,hPQ,Matrix.det_one]
  exact isUnit_one

/-- The determinant domain is NECESSARY for equality of whole families. -/
theorem pivot_unit_of_scalarGraph_eq (T : Type u) [CommRing T] [Algebra k T]
    (A B : Matrix J I T) (h : scalarGraph b T A = scalarGraph c T B) :
    IsUnit (pivot ((basisMatrix b c).map (algebraMap k T)) A).det :=
  unit_det_of_mulVec_surjective _ (pivot_surjective_of_scalarGraph_eq b c T A B h)

/-- Entire family equality is represented by the same pair overlap. -/
theorem overlap_family_lift_iff (X : Over (NaiveOrthogonal.Base (A := k)))
    (q r : X ⟶ object k I J) :
    (∃! z : X ⟶ overlapObject (basisMatrix b c),
      z ≫ overlapInclusion (basisMatrix b c) = q ∧ z ≫ overlapSender (basisMatrix b c) = r) ↔
      scalarGraph b (NaiveOrthogonal.globalRing X) (coordinates q) =
        scalarGraph c (NaiveOrthogonal.globalRing X) (coordinates r) := by
  constructor
  · rintro ⟨z,⟨hq,hr⟩,_⟩
    rw [← hq,← hr,overlapSender_coordinates]
    exact scalarGraph_basis_change b c _ _ (overlap_test_unit _ X z)
  · intro h
    have hu := pivot_unit_of_scalarGraph_eq b c _ _ _ h
    obtain ⟨z,hz,huniq⟩ := (overlapInclusion_lift_iff (basisMatrix b c) X q).mpr hu
    have hs : z ≫ overlapSender (basisMatrix b c) = r := by
      apply hom_ext
      rw [overlapSender_coordinates,hz]
      apply scalarGraph_injective c (NaiveOrthogonal.globalRing X)
      exact (scalarGraph_basis_change b c _ _ hu).symm.trans h
    refine ⟨z,⟨hz,hs⟩,?_⟩
    intro t ht
    exact huniq t ht.1

/-- Both projections of the basis overlap are open immersions. -/
theorem basisOverlapSender_open : IsOpenImmersion (overlapSender (basisMatrix b c)).left := by
  letI : IsIso (basisOverlapIso b c).hom.left := by
    change IsIso (((Over.forget _).mapIso (basisOverlapIso b c)).hom)
    infer_instance
  letI := overlapInclusion_open (basisMatrix c b)
  have he := congrArg (fun f => f.left)
    (overlapIso_hom_inclusion (basisMatrix b c) (basisMatrix c b)
      (basisMatrix_inverse b c) (basisMatrix_inverse c b))
  rw [← he]
  change IsOpenImmersion (_ ≫ _)
  infer_instance

variable (e : Basis (I ⊕ J) k V)

/-- The triple domain matches the middle chart. -/
abbrev basisTripleObject := CategoryTheory.Limits.pullback
  (overlapSender (basisMatrix b c)) (overlapInclusion (basisMatrix c e))

/-- Whole endpoint families agree on the triple, by its middle projection equation. -/
theorem basisTriple_family :
    scalarGraph b (NaiveOrthogonal.globalRing (basisTripleObject b c e))
      (coordinates (CategoryTheory.Limits.pullback.fst _ _ ≫ overlapInclusion (basisMatrix b c))) =
    scalarGraph e (NaiveOrthogonal.globalRing (basisTripleObject b c e))
      (coordinates (CategoryTheory.Limits.pullback.snd _ _ ≫ overlapSender (basisMatrix c e))) := by
  have hbc := (overlap_family_lift_iff b c (basisTripleObject b c e)
    (CategoryTheory.Limits.pullback.fst _ _ ≫ overlapInclusion (basisMatrix b c))
    (CategoryTheory.Limits.pullback.fst _ _ ≫ overlapSender (basisMatrix b c))).mp
      ⟨CategoryTheory.Limits.pullback.fst _ _,⟨rfl,rfl⟩,by
        intro z hz
        letI := overlapInclusion_open (basisMatrix b c)
        letI : Mono (overlapInclusion (basisMatrix b c)).left := inferInstance
        apply Over.OverMorphism.ext
        exact (cancel_mono (overlapInclusion (basisMatrix b c)).left).mp
          (congrArg (fun f => f.left) hz.1)⟩
  have hce : scalarGraph c (NaiveOrthogonal.globalRing (basisTripleObject b c e))
      (coordinates (CategoryTheory.Limits.pullback.snd _ _ ≫ overlapInclusion (basisMatrix c e))) =
      scalarGraph e (NaiveOrthogonal.globalRing (basisTripleObject b c e))
        (coordinates (CategoryTheory.Limits.pullback.snd _ _ ≫ overlapSender (basisMatrix c e))) := by
    rw [overlapSender_coordinates]
    exact scalarGraph_basis_change c e _ _ (overlap_test_unit _ _ (CategoryTheory.Limits.pullback.snd _ _))
  rw [CategoryTheory.Limits.pullback.condition] at hbc
  exact hbc.trans hce

/-- Regular triple composition into the entire endpoint overlap. -/
def basisTripleComposition : basisTripleObject b c e ⟶ overlapObject (basisMatrix b e) :=
  Classical.choose ((overlap_family_lift_iff b e (basisTripleObject b c e)
    (CategoryTheory.Limits.pullback.fst _ _ ≫ overlapInclusion (basisMatrix b c))
    (CategoryTheory.Limits.pullback.snd _ _ ≫ overlapSender (basisMatrix c e))).mpr
      (basisTriple_family b c e))

/-- Exact projection of the whole composition. -/
theorem basisTripleComposition_source :
    basisTripleComposition b c e ≫ overlapInclusion (basisMatrix b e) =
      CategoryTheory.Limits.pullback.fst _ _ ≫ overlapInclusion (basisMatrix b c) :=
  (Classical.choose_spec ((overlap_family_lift_iff b e (basisTripleObject b c e) _ _).mpr
    (basisTriple_family b c e))).1.1

/-- Exact target projection of the whole composition. -/
theorem basisTripleComposition_target :
    basisTripleComposition b c e ≫ overlapSender (basisMatrix b e) =
      CategoryTheory.Limits.pullback.snd _ _ ≫ overlapSender (basisMatrix c e) :=
  (Classical.choose_spec ((overlap_family_lift_iff b e (basisTripleObject b c e) _ _).mpr
    (basisTriple_family b c e))).1.2

/-- Every Scheme's compatible overlap pair composes to its UNIQUE whole endpoint lift. -/
theorem basisTripleComposition_on_tests
    (X : Over (NaiveOrthogonal.Base (A := k)))
    (x : X ⟶ overlapObject (basisMatrix b c)) (y : X ⟶ overlapObject (basisMatrix c e))
    (hxy : x ≫ overlapSender (basisMatrix b c) = y ≫ overlapInclusion (basisMatrix c e)) :
    ∃! z : X ⟶ overlapObject (basisMatrix b e),
      z ≫ overlapInclusion (basisMatrix b e) = x ≫ overlapInclusion (basisMatrix b c) ∧
        z ≫ overlapSender (basisMatrix b e) = y ≫ overlapSender (basisMatrix c e) := by
  refine ⟨CategoryTheory.Limits.pullback.lift x y hxy ≫ basisTripleComposition b c e,?_,?_⟩
  · constructor
    · rw [Category.assoc,basisTripleComposition_source,← Category.assoc,CategoryTheory.Limits.pullback.lift_fst]
    · rw [Category.assoc,basisTripleComposition_target,← Category.assoc,CategoryTheory.Limits.pullback.lift_snd]
  · intro z hz
    letI := overlapInclusion_open (basisMatrix b e)
    letI : Mono (overlapInclusion (basisMatrix b e)).left := inferInstance
    apply Over.OverMorphism.ext
    apply (cancel_mono (overlapInclusion (basisMatrix b e)).left).mp
    have he : z ≫ overlapInclusion (basisMatrix b e) =
        (CategoryTheory.Limits.pullback.lift x y hxy ≫ basisTripleComposition b c e) ≫
          overlapInclusion (basisMatrix b e) := by
      rw [Category.assoc,basisTripleComposition_source,← Category.assoc,CategoryTheory.Limits.pullback.lift_fst]
      exact hz.1
    exact congrArg (fun f => f.left) he

end LocalDensityMass.SubspaceGraphChart
