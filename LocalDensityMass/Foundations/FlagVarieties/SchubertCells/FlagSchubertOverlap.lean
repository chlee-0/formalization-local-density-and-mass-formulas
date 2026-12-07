import LocalDensityMass.Foundations.FlagVarieties.SchubertCells.FlagSchubertMinors

/-! Whole determinantal compatibility on the same graph overlaps.
No field-point/radical substitution or global Schubert gluing is asserted. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module MonoidalCategory
  CartesianMonoidalCategory Opposite TensorProduct
open scoped BigOperators TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
universe u
namespace LocalDensityMass.DeterminantalRank
variable {R S : Type u} [CommRing R] [CommRing S]
  {M N M' N' : Type} [Fintype M] [Fintype N] [Fintype M'] [Fintype N']
  [DecidableEq M] [DecidableEq N] [DecidableEq M'] [DecidableEq N']

/-- Whole minor ideals commute with the scalar ring map. -/
theorem ideal_map (φ : R →+* S) (A : Matrix M N R) (p : ℕ) :
    (ideal A p).map φ = ideal (A.map φ) p := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap,ideal,Ideal.span_le]
    rintro _ ⟨⟨r,c⟩,rfl⟩
    change φ (A.submatrix r c).det ∈ ideal (A.map φ) p
    have he : φ (A.submatrix r c).det = ((A.map φ).submatrix r c).det := φ.map_det _
    rw [he]
    exact Ideal.subset_span ⟨(r,c),rfl⟩
  · rw [ideal,Ideal.span_le]
    rintro _ ⟨⟨r,c⟩,rfl⟩
    have he : φ (A.submatrix r c).det = ((A.map φ).submatrix r c).det := φ.map_det _
    change ((A.map φ).submatrix r c).det ∈ (ideal A p).map φ
    rw [← he]
    exact Ideal.mem_map_of_mem φ (Ideal.subset_span ⟨(r,c),rfl⟩)

/-- Multiplication gives containment of the whole ideal, even over the zero ring. -/
theorem ideal_sandwich_le (A : Matrix M N R) (P : Matrix M' M R) (Q : Matrix N N' R)
    (p : ℕ) : ideal (P * (A * Q)) p ≤ ideal A p := by
  let φ := Ideal.Quotient.mk (ideal A p)
  have hk : ideal A p ≤ RingHom.ker φ := fun x hx => Ideal.Quotient.eq_zero_iff_mem.mpr hx
  have hz := (ideal_le_ker_iff φ A p).mp hk
  rw [ideal,Ideal.span_le]
  rintro _ ⟨⟨r,c⟩,rfl⟩
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  have he : φ ((P * (A * Q)).submatrix r c).det =
      (((P.map φ).submatrix r id) * ((A.map φ) * ((Q.map φ).submatrix id c))).det := by
    rw [RingHom.map_det]
    congr 1
    change ((P * (A * Q)).map φ).submatrix r c = _
    rw [Matrix.map_mul,Matrix.map_mul]
    rw [Matrix.submatrix_mul _ _ r id c Function.bijective_id,
      Matrix.submatrix_mul _ _ id id c Function.bijective_id]
    rfl
  rw [he]
  exact sandwich_det_zero (A.map φ) p hz _ _

/-- Two-way frame factors identify whole ideals without a rank hypothesis. -/
theorem ideal_eq_of_factors (A : Matrix M N R) (B : Matrix M N R)
    (C D : Matrix N N R) (hA : A = B * C) (hB : B = A * D) (p : ℕ) :
    ideal A p = ideal B p := by
  apply le_antisymm
  · rw [hA]
    simpa only [Matrix.one_mul] using ideal_sandwich_le B (1 : Matrix M M R) C p
  · rw [hB]
    simpa only [Matrix.one_mul] using ideal_sandwich_le A (1 : Matrix M M R) D p
end LocalDensityMass.DeterminantalRank

namespace LocalDensityMass.SubspaceGraphChart
variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]
  {I J I' J' : Type} [Fintype I] [Fintype J] [Fintype I'] [Fintype J']
  [DecidableEq I] [DecidableEq J] [DecidableEq I'] [DecidableEq J']
  (b b' : Basis (I ⊕ J) k V) (c : Basis (I' ⊕ J') k V)
  {T : Type u} [CommRing T] [Algebra k T]

/-- Literal coordinate frame map: the receiving split retraction after the OLD embedding. -/
def schubertFrameChange (A : Matrix J I T) : Matrix I I T :=
  LinearMap.toMatrix' ((scalarRetraction b' T).comp (scalarEmbedding b T A))

/-- The old quotient-after-embedding matrix is the matrix of that whole map. -/
theorem incidenceMatrix_eq_toMatrix (A : Matrix J I T) :
    incidenceMatrix b c A 0 =
      LinearMap.toMatrix' ((scalarQuotient c T 0).comp (scalarEmbedding b T A)) := by
  ext j i
  exact incidenceMatrix_coefficient b c A 0 j i

/-- Whole graph equality supplies the frame factor over any scalar ring. -/
theorem incidenceMatrix_frame_factor (A B : Matrix J I T)
    (h : scalarGraph b T A = scalarGraph b' T B) :
    incidenceMatrix b c A 0 = incidenceMatrix b' c B 0 * schubertFrameChange b b' A := by
  have he : (scalarEmbedding b' T B).comp
      ((scalarRetraction b' T).comp (scalarEmbedding b T A)) = scalarEmbedding b T A := by
    apply LinearMap.ext
    intro x
    have hx : scalarEmbedding b T A x ∈ scalarGraph b' T B := by
      rw [← h,← scalarEmbedding_range]
      exact ⟨x,rfl⟩
    rw [← scalarEmbedding_range] at hx
    obtain ⟨y,hy⟩ := hx
    change scalarEmbedding b' T B (scalarRetraction b' T (scalarEmbedding b T A x)) = _
    rw [← hy]
    have hr := congrArg (fun f => f y) (scalarEmbedding_retraction b' T B)
    change scalarRetraction b' T (scalarEmbedding b' T B y) = y at hr
    rw [hr]
  rw [incidenceMatrix_eq_toMatrix,incidenceMatrix_eq_toMatrix,schubertFrameChange,
    ← LinearMap.toMatrix'_comp]
  apply congrArg LinearMap.toMatrix'
  rw [LinearMap.comp_assoc,he]

/-- Same whole graph gives equality of the whole determinantal ideals. -/
theorem schubertMinor_ideal_congr (A B : Matrix J I T)
    (h : scalarGraph b T A = scalarGraph b' T B) (p : ℕ) :
    DeterminantalRank.ideal (incidenceMatrix b c A 0) p =
      DeterminantalRank.ideal (incidenceMatrix b' c B 0) p :=
  DeterminantalRank.ideal_eq_of_factors _ _ (schubertFrameChange b b' A) (schubertFrameChange b' b B)
    (incidenceMatrix_frame_factor b b' c A B h) (incidenceMatrix_frame_factor b' b c B A h.symm) p

/-- Scalar evaluation is exactly the whole pulled-back ideal of the chart receiver. -/
theorem schubertMinorIdeal_evaluation (p : ℕ) (X : Over (NaiveOrthogonal.Base (A := k)))
    (q : X ⟶ object k I J) :
    (schubertMinorIdeal b c p).map (NaiveOrthogonal.affineOverHomEquiv _ X q).toRingHom =
      DeterminantalRank.ideal (incidenceMatrix b c (coordinates q) 0) p := by
  let φ := NaiveOrthogonal.affineOverHomEquiv (MvPolynomial (J × I) k) X q
  rw [schubertMinorIdeal,DeterminantalRank.ideal_map]
  have he : (incidenceMatrix b c (universal (k := k) (I := I) (J := J)) 0).map φ =
      incidenceMatrix b c (coordinates q) 0 := by
    rw [incidenceMatrix_map]
    have hz : (0 : Matrix J' I' (MvPolynomial (J × I) k)).map φ = 0 := by ext j i; exact map_zero φ
    rw [hz]
    rfl
  change DeterminantalRank.ideal ((incidenceMatrix b c universal 0).map φ) p = _
  rw [he]

/-- Glued-chart equality identifies whole pullback ideals on every Scheme test. -/
theorem schubertMinor_pullback_ideal_eq (p : ℕ) (X : Over (NaiveOrthogonal.Base (A := k)))
    (q q' : X ⟶ object k I J)
    (h : q ≫ basisGluedChartOver b = q' ≫ basisGluedChartOver b') :
    (schubertMinorIdeal b c p).map (NaiveOrthogonal.affineOverHomEquiv _ X q).toRingHom =
      (schubertMinorIdeal b' c p).map (NaiveOrthogonal.affineOverHomEquiv _ X q').toRingHom := by
  rw [schubertMinorIdeal_evaluation,schubertMinorIdeal_evaluation]
  exact schubertMinor_ideal_congr b b' c _ _ ((basisGluedChart_eq_iff X b b' q q').mp h) p

/-- The old overlap and its transition give equal whole ideals, with no hypothesis. -/
theorem schubertMinor_overlap_ideal_eq (p : ℕ) (X : Over (NaiveOrthogonal.Base (A := k)))
    (z : X ⟶ overlapObject (basisMatrix b b')) :
    DeterminantalRank.ideal (incidenceMatrix b c (coordinates (z ≫ overlapInclusion (basisMatrix b b'))) 0) p =
      DeterminantalRank.ideal (incidenceMatrix b' c
        (coordinates (z ≫ (basisOverlapIso b b').hom ≫ overlapInclusion (basisMatrix b' b))) 0) p :=
  schubertMinor_ideal_congr b b' c _ _ (basisOverlap_family b b' X z) p
end LocalDensityMass.SubspaceGraphChart

namespace LocalDensityMass.DeterminantalRank
variable {R : Type u} [CommRing R] {M N : Type}
  [Fintype M] [Fintype N] [DecidableEq M] [DecidableEq N]

/-- Whole ideal vanishing, without a field or reducedness premise. -/
theorem ideal_eq_bot_iff (A : Matrix M N R) (p : ℕ) :
    ideal A p = ⊥ ↔ ∀ (r : Fin p → M) (c : Fin p → N), (A.submatrix r c).det = 0 := by
  have hk : RingHom.ker (RingHom.id R) = ⊥ := by
    ext x
    simp only [RingHom.mem_ker, RingHom.id_apply, Ideal.mem_bot]
  have hA : A.map (RingHom.id R) = A := by ext i j; rfl
  simpa only [hk, le_bot_iff, hA] using ideal_le_ker_iff (RingHom.id R) A p
end LocalDensityMass.DeterminantalRank

namespace LocalDensityMass.SubspaceGraphChart
variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]
  {I J I' J' : Type} [Fintype I] [Fintype J] [Fintype I'] [Fintype J']
  [DecidableEq I] [DecidableEq J] [DecidableEq I'] [DecidableEq J']
  (b b' : Basis (I ⊕ J) k V) (c : Basis (I' ⊕ J') k V)

/-- Local presentations of one glued family have the same whole receiver lifts. -/
theorem schubertMinor_glued_lift_iff (p : ℕ) (X : Over (NaiveOrthogonal.Base (A := k)))
    (q q' : X ⟶ object k I J)
    (h : q ≫ basisGluedChartOver b = q' ≫ basisGluedChartOver b') :
    (∃! z : X ⟶ schubertMinorObject b c p, z ≫ schubertMinorInclusion b c p = q) ↔
    (∃! z : X ⟶ schubertMinorObject b' c p, z ≫ schubertMinorInclusion b' c p = q') := by
  rw [schubertMinor_lift_iff,schubertMinor_lift_iff,
    ← DeterminantalRank.ideal_eq_bot_iff,← DeterminantalRank.ideal_eq_bot_iff]
  rw [schubertMinor_ideal_congr b b' c _ _ ((basisGluedChart_eq_iff X b b' q q').mp h) p]

/-- The pullback projection is Mono because the receiver is closed. -/
theorem schubertMinorRestriction_mono (p : ℕ) (X : Over (NaiveOrthogonal.Base (A := k)))
    (q : X ⟶ object k I J) : Mono (pullback.snd (schubertMinorInclusion b c p) q) := by
  letI := schubertMinorInclusion_closed b c p
  letI : Mono (schubertMinorInclusion b c p) := Over.mono_of_mono_left _
  infer_instance

/-- A UNIQUE regular restriction map over the same parameter Scheme. -/
theorem schubertMinorRestriction_map_exists (p : ℕ) (X : Over (NaiveOrthogonal.Base (A := k)))
    (q q' : X ⟶ object k I J)
    (h : q ≫ basisGluedChartOver b = q' ≫ basisGluedChartOver b') :
    ∃! f : pullback (schubertMinorInclusion b c p) q ⟶ pullback (schubertMinorInclusion b' c p) q',
      f ≫ pullback.snd _ _ = pullback.snd _ _ := by
  let Y := pullback (schubertMinorInclusion b c p) q
  let e : Y ⟶ X := pullback.snd _ _
  letI := schubertMinorInclusion_closed b c p
  letI : Mono (schubertMinorInclusion b c p) := Over.mono_of_mono_left _
  letI := schubertMinorRestriction_mono b' c p X q'
  have hs : ∃! z : Y ⟶ schubertMinorObject b c p, z ≫ schubertMinorInclusion b c p = e ≫ q := by
    refine ⟨pullback.fst _ _,pullback.condition,?_⟩
    intro z hz
    exact (cancel_mono (schubertMinorInclusion b c p)).mp (hz.trans pullback.condition.symm)
  have he : (e ≫ q) ≫ basisGluedChartOver b = (e ≫ q') ≫ basisGluedChartOver b' := by
    simpa only [Category.assoc] using congrArg (fun z => e ≫ z) h
  obtain ⟨z,hz,_⟩ := (schubertMinor_glued_lift_iff b b' c p Y (e ≫ q) (e ≫ q') he).mp hs
  refine ⟨pullback.lift z e hz,pullback.lift_snd _ _ _,?_⟩
  intro f hf
  exact (cancel_mono (pullback.snd (schubertMinorInclusion b' c p) q')).mp
    (hf.trans (pullback.lift_snd _ _ _).symm)

def schubertMinorRestrictionMap (p : ℕ) (X : Over (NaiveOrthogonal.Base (A := k)))
    (q q' : X ⟶ object k I J)
    (h : q ≫ basisGluedChartOver b = q' ≫ basisGluedChartOver b') :
    pullback (schubertMinorInclusion b c p) q ⟶ pullback (schubertMinorInclusion b' c p) q' :=
  (schubertMinorRestriction_map_exists b b' c p X q q' h).choose

theorem schubertMinorRestrictionMap_fac (p : ℕ) (X : Over (NaiveOrthogonal.Base (A := k)))
    (q q' : X ⟶ object k I J)
    (h : q ≫ basisGluedChartOver b = q' ≫ basisGluedChartOver b') :
    schubertMinorRestrictionMap b b' c p X q q' h ≫ pullback.snd _ _ = pullback.snd _ _ :=
  (schubertMinorRestriction_map_exists b b' c p X q q' h).choose_spec.1

/-- Inverse regular arrows identify the whole closed receivers. -/
def schubertMinorRestrictionIso (p : ℕ) (X : Over (NaiveOrthogonal.Base (A := k)))
    (q q' : X ⟶ object k I J)
    (h : q ≫ basisGluedChartOver b = q' ≫ basisGluedChartOver b') :
    pullback (schubertMinorInclusion b c p) q ≅ pullback (schubertMinorInclusion b' c p) q' := by
  letI := schubertMinorRestriction_mono b c p X q
  letI := schubertMinorRestriction_mono b' c p X q'
  exact incidenceIsoOfProjections (schubertMinorRestrictionMap b b' c p X q q' h)
    (schubertMinorRestrictionMap b' b c p X q' q h.symm)
    (pullback.snd _ _) (pullback.snd _ _)
    (schubertMinorRestrictionMap_fac b b' c p X q q' h)
    (schubertMinorRestrictionMap_fac b' b c p X q' q h.symm)

theorem schubertMinorRestrictionIso_projections (p : ℕ) (X : Over (NaiveOrthogonal.Base (A := k)))
    (q q' : X ⟶ object k I J)
    (h : q ≫ basisGluedChartOver b = q' ≫ basisGluedChartOver b') :
    (schubertMinorRestrictionIso b b' c p X q q' h).hom ≫ pullback.snd _ _ = pullback.snd _ _ ∧
    (schubertMinorRestrictionIso b b' c p X q q' h).inv ≫ pullback.snd _ _ = pullback.snd _ _ :=
  ⟨schubertMinorRestrictionMap_fac b b' c p X q q' h,
    schubertMinorRestrictionMap_fac b' b c p X q' q h.symm⟩

/-- Regular comparisons satisfy the cocycle over the same parameter Scheme. -/
theorem schubertMinorRestrictionMap_cocycle (b'' : Basis (I ⊕ J) k V) (p : ℕ)
    (X : Over (NaiveOrthogonal.Base (A := k))) (q q' q'' : X ⟶ object k I J)
    (h : q ≫ basisGluedChartOver b = q' ≫ basisGluedChartOver b')
    (h' : q' ≫ basisGluedChartOver b' = q'' ≫ basisGluedChartOver b'') :
    schubertMinorRestrictionMap b b' c p X q q' h ≫ schubertMinorRestrictionMap b' b'' c p X q' q'' h' =
      schubertMinorRestrictionMap b b'' c p X q q'' (h.trans h') := by
  letI := schubertMinorRestriction_mono b'' c p X q''
  exact incidenceCompositionOfProjections _ _ _ (pullback.snd _ _) (pullback.snd _ _) (pullback.snd _ _)
    (schubertMinorRestrictionMap_fac b b' c p X q q' h)
    (schubertMinorRestrictionMap_fac b' b'' c p X q' q'' h')
    (schubertMinorRestrictionMap_fac b b'' c p X q q'' (h.trans h'))

/-- Receiver Iso on the old overlap; its whole compatibility is internal. -/
def schubertMinorOverlapIso (p : ℕ) (X : Over (NaiveOrthogonal.Base (A := k)))
    (z : X ⟶ overlapObject (basisMatrix b b')) :=
  schubertMinorRestrictionIso b b' c p X
    (z ≫ overlapInclusion (basisMatrix b b'))
    (z ≫ (basisOverlapIso b b').hom ≫ overlapInclusion (basisMatrix b' b))
    ((basisGluedChart_eq_iff X b b' _ _).mpr (basisOverlap_family b b' X z))

theorem schubertMinorOverlapIso_projections (p : ℕ) (X : Over (NaiveOrthogonal.Base (A := k)))
    (z : X ⟶ overlapObject (basisMatrix b b')) :
    (schubertMinorOverlapIso b b' c p X z).hom ≫ pullback.snd _ _ = pullback.snd _ _ ∧
    (schubertMinorOverlapIso b b' c p X z).inv ≫ pullback.snd _ _ = pullback.snd _ _ :=
  schubertMinorRestrictionIso_projections _ _ _ _ _ _ _ _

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
open SubspaceGraphChart
variable (W U : Submodule K (L.quotientFieldBorelLineIndex D m hm K → K))
  (b' : Basis (Fin (finrank K W) ⊕ Fin (finrank K (complement W))) K
    (L.quotientFieldBorelLineIndex D m hm K → K))

/-- The graph receiver has the same whole ideal on an overlap. -/
theorem quotientFieldGraphSchubertMinor_overlap_ideal (p : ℕ)
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (z : X ⟶ overlapObject (basisMatrix (L.quotientFieldSubspaceGraphBasis D m hm K W) b')) :
    DeterminantalRank.ideal (incidenceMatrix (L.quotientFieldSubspaceGraphBasis D m hm K W)
      (L.quotientFieldSubspaceGraphBasis D m hm K U)
      (coordinates (z ≫ overlapInclusion (basisMatrix (L.quotientFieldSubspaceGraphBasis D m hm K W) b'))) 0) p =
    DeterminantalRank.ideal (incidenceMatrix b' (L.quotientFieldSubspaceGraphBasis D m hm K U)
      (coordinates (z ≫ (basisOverlapIso (L.quotientFieldSubspaceGraphBasis D m hm K W) b').hom ≫
        overlapInclusion (basisMatrix b' (L.quotientFieldSubspaceGraphBasis D m hm K W)))) 0) p :=
  schubertMinor_overlap_ideal_eq _ _ _ _ _ _

/-- Receiver Iso on the overlap, without a supplied compatibility premise. -/
def quotientFieldGraphSchubertMinorOverlapIso (p : ℕ)
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (z : X ⟶ overlapObject (basisMatrix (L.quotientFieldSubspaceGraphBasis D m hm K W) b')) :=
  schubertMinorOverlapIso (L.quotientFieldSubspaceGraphBasis D m hm K W) b'
    (L.quotientFieldSubspaceGraphBasis D m hm K U) p X z

/-- Both inverse arrows retain the same parameter Scheme projection. -/
theorem quotientFieldGraphSchubertMinor_overlapIso_projections (p : ℕ)
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (z : X ⟶ overlapObject (basisMatrix (L.quotientFieldSubspaceGraphBasis D m hm K W) b')) :
    (L.quotientFieldGraphSchubertMinorOverlapIso D m hm K W U b' p X z).hom ≫
      pullback.snd _ _ = pullback.snd _ _ ∧
    (L.quotientFieldGraphSchubertMinorOverlapIso D m hm K W U b' p X z).inv ≫
      pullback.snd _ _ = pullback.snd _ _ := by
  exact schubertMinorOverlapIso_projections _ _ _ _ _ _

/-- The whole receiver and its transition have equivalent unique lifts on ANY test. -/
theorem quotientFieldGraphSchubertMinor_overlap_lift_iff (p : ℕ)
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (z : X ⟶ overlapObject (basisMatrix (L.quotientFieldSubspaceGraphBasis D m hm K W) b')) :
    (∃! y : X ⟶ L.quotientFieldGraphSchubertMinorObject D m hm K W U p,
      y ≫ L.quotientFieldGraphSchubertMinorInclusion D m hm K W U p =
        z ≫ overlapInclusion (basisMatrix (L.quotientFieldSubspaceGraphBasis D m hm K W) b')) ↔
    (∃! y : X ⟶ schubertMinorObject b' (L.quotientFieldSubspaceGraphBasis D m hm K U) p,
      y ≫ schubertMinorInclusion b' (L.quotientFieldSubspaceGraphBasis D m hm K U) p =
        z ≫ (basisOverlapIso (L.quotientFieldSubspaceGraphBasis D m hm K W) b').hom ≫
          overlapInclusion (basisMatrix b' (L.quotientFieldSubspaceGraphBasis D m hm K W))) := by
  apply schubertMinor_glued_lift_iff
  exact (basisGluedChart_eq_iff X _ _ _ _).mpr (basisOverlap_family _ _ X z)
end LocalDensityMass.BasedLattice
