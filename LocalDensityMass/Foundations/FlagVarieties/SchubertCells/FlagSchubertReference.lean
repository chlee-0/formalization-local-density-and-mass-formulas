import LocalDensityMass.Foundations.FlagVarieties.SchubertCells.FlagSchubertQuotient

/-! Reference quotient-frame comparisons for the same whole rank receivers.
No flag pivot cell or fixed point is constructed. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module TensorProduct
open scoped BigOperators TensorProduct
universe u
namespace LocalDensityMass.DeterminantalRank
variable {R : Type u} [CommRing R] {M N M' : Type}
  [Fintype M] [Fintype N] [Fintype M'] [DecidableEq M] [DecidableEq N] [DecidableEq M']

/-- Opposite left factors preserve the whole minor ideal over every ring. -/
theorem ideal_eq_of_left_factors (A : Matrix M N R) (B : Matrix M' N R)
    (C : Matrix M M' R) (D : Matrix M' M R)
    (hA : A = C * B) (hB : B = D * A) (p : ℕ) : ideal A p = ideal B p := by
  apply le_antisymm
  · rw [hA]
    simpa only [Matrix.mul_one] using ideal_sandwich_le B C (1 : Matrix N N R) p
  · rw [hB]
    simpa only [Matrix.mul_one] using ideal_sandwich_le A D (1 : Matrix N N R) p
end LocalDensityMass.DeterminantalRank

namespace LocalDensityMass.SubspaceGraphChart
variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]
  {I J I' J' I'' J'' : Type}
  [Fintype I] [Fintype J] [Fintype I'] [Fintype J'] [Fintype I''] [Fintype J'']
  [DecidableEq I] [DecidableEq J] [DecidableEq I'] [DecidableEq J']
  [DecidableEq I''] [DecidableEq J'']
  (b : Basis (I ⊕ J) k V) (c : Basis (I' ⊕ J') k V) (d : Basis (I'' ⊕ J'') k V)
  {T : Type u} [CommRing T] [Algebra k T]

/-- The receiving quotient after the OLD split section, in the same tensor carrier. -/
def referenceQuotientChange (D : Matrix J'' I'' T) : (J' → T) →ₗ[T] (J'' → T) :=
  (scalarQuotient d T D).comp (scalarComplement c T)

/-- Whole graph equality gives the quotient factor, not pointwise rank equality. -/
theorem referenceQuotient_factor (B : Matrix J' I' T) (D : Matrix J'' I'' T)
    (h : scalarGraph c T B = scalarGraph d T D) :
    (referenceQuotientChange c d D).comp (scalarQuotient c T B) = scalarQuotient d T D := by
  have hz : (scalarQuotient d T D).comp (scalarEmbedding c T B) = 0 := by
    apply LinearMap.ext
    intro x
    change scalarEmbedding c T B x ∈ LinearMap.ker (scalarQuotient d T D)
    rw [scalarQuotient_ker,← h,← scalarEmbedding_range]
    exact ⟨x,rfl⟩
  have hs := congrArg (fun f => (scalarQuotient d T D).comp f) (scalarGraph_split c T B)
  rw [LinearMap.comp_add,← LinearMap.comp_assoc,hz,LinearMap.zero_comp,
    zero_add,LinearMap.comp_id] at hs
  exact hs

/-- Both reference quotient maps are inverse over every coefficient algebra. -/
theorem referenceQuotient_inverse (B : Matrix J' I' T) (D : Matrix J'' I'' T)
    (h : scalarGraph c T B = scalarGraph d T D) :
    (referenceQuotientChange d c B).comp (referenceQuotientChange c d D) = LinearMap.id := by
  change (referenceQuotientChange d c B).comp
    ((scalarQuotient d T D).comp (scalarComplement c T)) = _
  rw [← LinearMap.comp_assoc,referenceQuotient_factor d c D B h.symm,
    scalarComplement_quotient]

/-- A quotient-frame linear Iso; reference ranks need not share index types. -/
def referenceQuotientEquiv (B : Matrix J' I' T) (D : Matrix J'' I'' T)
    (h : scalarGraph c T B = scalarGraph d T D) : (J' → T) ≃ₗ[T] (J'' → T) where
  toLinearMap := referenceQuotientChange c d D
  invFun := referenceQuotientChange d c B
  left_inv x := congrArg (fun f => f x) (referenceQuotient_inverse c d B D h)
  right_inv x := congrArg (fun f => f x) (referenceQuotient_inverse d c D B h.symm)

/-- Both quotient triangles use the whole projections. -/
theorem referenceQuotientEquiv_triangles (B : Matrix J' I' T) (D : Matrix J'' I'' T)
    (h : scalarGraph c T B = scalarGraph d T D) :
    (referenceQuotientEquiv c d B D h).toLinearMap.comp (scalarQuotient c T B) = scalarQuotient d T D ∧
    (referenceQuotientEquiv c d B D h).symm.toLinearMap.comp (scalarQuotient d T D) = scalarQuotient c T B :=
  ⟨referenceQuotient_factor c d B D h,referenceQuotient_factor d c D B h.symm⟩

/-- The incidence matrix is the quotient-after-embedding operator at any receiver. -/
theorem incidenceMatrix_eq_toMatrix_at (A : Matrix J I T) (B : Matrix J' I' T) :
    incidenceMatrix b c A B =
      LinearMap.toMatrix' ((scalarQuotient c T B).comp (scalarEmbedding b T A)) := by
  ext j i
  exact incidenceMatrix_coefficient b c A B j i

/-- Exact receiving-frame matrix factor, in the scalar coordinates. -/
theorem incidenceMatrix_reference_factor (A : Matrix J I T) (B : Matrix J' I' T)
    (D : Matrix J'' I'' T) (h : scalarGraph c T B = scalarGraph d T D) :
    incidenceMatrix b d A D = LinearMap.toMatrix' (referenceQuotientChange c d D) *
      incidenceMatrix b c A B := by
  rw [incidenceMatrix_eq_toMatrix_at,incidenceMatrix_eq_toMatrix_at,← LinearMap.toMatrix'_comp]
  apply congrArg LinearMap.toMatrix'
  rw [← LinearMap.comp_assoc,referenceQuotient_factor c d B D h]

/-- Whole rank-minor ideals are independent of the receiving quotient frame. -/
theorem schubertMinor_reference_ideal (A : Matrix J I T) (B : Matrix J' I' T)
    (D : Matrix J'' I'' T) (h : scalarGraph c T B = scalarGraph d T D) (p : ℕ) :
    DeterminantalRank.ideal (incidenceMatrix b c A B) p =
      DeterminantalRank.ideal (incidenceMatrix b d A D) p :=
  DeterminantalRank.ideal_eq_of_left_factors _ _
    (LinearMap.toMatrix' (referenceQuotientChange d c B))
    (LinearMap.toMatrix' (referenceQuotientChange c d D))
    (incidenceMatrix_reference_factor b d c A D B h.symm)
    (incidenceMatrix_reference_factor b c d A B D h) p

/-- Equal reference subspaces have equal whole zero graphs over any scalar algebra. -/
theorem scalarGraph_zero_reference (h : leftSpace c = leftSpace d) :
    scalarGraph c T 0 = scalarGraph d T 0 := by
  rw [scalarGraph_zero,scalarGraph_zero,h]

/-- The same chart's whole universal rank ideal does not depend on its reference basis. -/
theorem schubertMinorIdeal_reference (h : leftSpace c = leftSpace d) (p : ℕ) :
    schubertMinorIdeal b c p = schubertMinorIdeal b d p :=
  schubertMinor_reference_ideal b c d _ 0 0 (scalarGraph_zero_reference c d h) p

/-- The reference change preserves unique whole lifts on every Scheme test. -/
theorem schubertMinor_reference_lift_iff (h : leftSpace c = leftSpace d) (p : ℕ)
    (X : Over (NaiveOrthogonal.Base (A := k))) (q : X ⟶ object k I J) :
    (∃! z : X ⟶ schubertMinorObject b c p, z ≫ schubertMinorInclusion b c p = q) ↔
    (∃! z : X ⟶ schubertMinorObject b d p, z ≫ schubertMinorInclusion b d p = q) := by
  rw [schubertMinor_lift_iff,schubertMinor_lift_iff,
    ← DeterminantalRank.ideal_eq_bot_iff,← DeterminantalRank.ideal_eq_bot_iff]
  rw [schubertMinor_reference_ideal b c d _ 0 0 (scalarGraph_zero_reference c d h) p]

/-- A UNIQUE regular receiver comparison over the same graph chart. -/
theorem schubertReferenceMap_exists (h : leftSpace c = leftSpace d) (p : ℕ) :
    ∃! f : schubertMinorObject b c p ⟶ schubertMinorObject b d p,
      f ≫ schubertMinorInclusion b d p = schubertMinorInclusion b c p := by
  have hs : ∃! f : schubertMinorObject b c p ⟶ schubertMinorObject b c p,
      f ≫ schubertMinorInclusion b c p = schubertMinorInclusion b c p := by
    haveI := schubertMinorInclusion_closed b c p
    haveI : Mono (schubertMinorInclusion b c p) := Over.mono_of_mono_left _
    exact ⟨𝟙 _,Category.id_comp _,fun f hf => (cancel_mono (schubertMinorInclusion b c p)).mp
      (hf.trans (Category.id_comp _).symm)⟩
  exact (schubertMinor_reference_lift_iff b c d h p _ _).mp hs

def schubertReferenceMap (h : leftSpace c = leftSpace d) (p : ℕ) :
    schubertMinorObject b c p ⟶ schubertMinorObject b d p :=
  (schubertReferenceMap_exists b c d h p).choose

theorem schubertReferenceMap_fac (h : leftSpace c = leftSpace d) (p : ℕ) :
    schubertReferenceMap b c d h p ≫ schubertMinorInclusion b d p = schubertMinorInclusion b c p :=
  (schubertReferenceMap_exists b c d h p).choose_spec.1

/-- The whole closed receivers are natively isomorphic over their same chart. -/
def schubertReferenceIso (h : leftSpace c = leftSpace d) (p : ℕ) :
    schubertMinorObject b c p ≅ schubertMinorObject b d p := by
  haveI := schubertMinorInclusion_closed b c p
  haveI := schubertMinorInclusion_closed b d p
  haveI : Mono (schubertMinorInclusion b c p) := Over.mono_of_mono_left _
  haveI : Mono (schubertMinorInclusion b d p) := Over.mono_of_mono_left _
  exact incidenceIsoOfProjections (schubertReferenceMap b c d h p)
    (schubertReferenceMap b d c h.symm p) (schubertMinorInclusion b c p) (schubertMinorInclusion b d p)
    (schubertReferenceMap_fac b c d h p) (schubertReferenceMap_fac b d c h.symm p)

theorem schubertReferenceIso_triangles (h : leftSpace c = leftSpace d) (p : ℕ) :
    (schubertReferenceIso b c d h p).hom ≫ schubertMinorInclusion b d p = schubertMinorInclusion b c p ∧
    (schubertReferenceIso b c d h p).inv ≫ schubertMinorInclusion b c p = schubertMinorInclusion b d p :=
  ⟨schubertReferenceMap_fac b c d h p,schubertReferenceMap_fac b d c h.symm p⟩
/-- Comparisons satisfy the reference-frame cocycle over the same chart. -/
theorem schubertReferenceMap_cocycle (e : Basis (I' ⊕ J') k V)
    (h : leftSpace c = leftSpace d) (h' : leftSpace d = leftSpace e) (p : ℕ) :
    schubertReferenceMap b c d h p ≫ schubertReferenceMap b d e h' p =
      schubertReferenceMap b c e (h.trans h') p := by
  haveI := schubertMinorInclusion_closed b e p
  haveI : Mono (schubertMinorInclusion b e p) := Over.mono_of_mono_left _
  apply (cancel_mono (schubertMinorInclusion b e p)).mp
  simp only [Category.assoc,schubertReferenceMap_fac]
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
  (c : Basis (Fin (finrank K U) ⊕ Fin (finrank K (complement U))) K
    (L.quotientFieldBorelLineIndex D m hm K → K))

/-- A new frame of same U gives the own-rank whole ideal, on ANY Scheme test. -/
theorem quotientFieldGraphSchubertMinor_reference_ideal (hU : leftSpace c = U) (p : ℕ)
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (q : X ⟶ L.quotientFieldSubspaceGraphChart D m hm K W) :
    DeterminantalRank.ideal (incidenceMatrix (L.quotientFieldSubspaceGraphBasis D m hm K W)
      (L.quotientFieldSubspaceGraphBasis D m hm K U) (coordinates q) 0) p =
    DeterminantalRank.ideal (incidenceMatrix (L.quotientFieldSubspaceGraphBasis D m hm K W)
      c (coordinates q) 0) p := by
  have h : leftSpace (L.quotientFieldSubspaceGraphBasis D m hm K U) = leftSpace c :=
    (adaptedBasis_leftSpace U).trans hU.symm
  exact schubertMinor_reference_ideal _ _ _ _ 0 0 (scalarGraph_zero_reference _ _ h) p

/-- Reference comparison for the whole receiver, with unchanged rank. -/
def quotientFieldGraphSchubertMinorReferenceIso (hU : leftSpace c = U) (p : ℕ) :
    L.quotientFieldGraphSchubertMinorObject D m hm K W U p ≅
      schubertMinorObject (L.quotientFieldSubspaceGraphBasis D m hm K W) c p :=
  schubertReferenceIso _ _ _ ((adaptedBasis_leftSpace U).trans hU.symm) p

/-- Both inclusion triangles survive the same reference Iso. -/
theorem quotientFieldGraphSchubertMinor_referenceIso_triangles (hU : leftSpace c = U) (p : ℕ) :
    (L.quotientFieldGraphSchubertMinorReferenceIso D m hm K W U c hU p).hom ≫
      schubertMinorInclusion (L.quotientFieldSubspaceGraphBasis D m hm K W) c p =
        L.quotientFieldGraphSchubertMinorInclusion D m hm K W U p ∧
    (L.quotientFieldGraphSchubertMinorReferenceIso D m hm K W U c hU p).inv ≫
      L.quotientFieldGraphSchubertMinorInclusion D m hm K W U p =
        schubertMinorInclusion (L.quotientFieldSubspaceGraphBasis D m hm K W) c p :=
  schubertReferenceIso_triangles _ _ _ _ p

/-- The receiver and same-U reference frame give equal unique lifts on every Scheme. -/
theorem quotientFieldGraphSchubertMinor_reference_lift_iff (hU : leftSpace c = U) (p : ℕ)
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (q : X ⟶ L.quotientFieldSubspaceGraphChart D m hm K W) :
    (∃! z : X ⟶ L.quotientFieldGraphSchubertMinorObject D m hm K W U p,
      z ≫ L.quotientFieldGraphSchubertMinorInclusion D m hm K W U p = q) ↔
    (∃! z : X ⟶ schubertMinorObject (L.quotientFieldSubspaceGraphBasis D m hm K W) c p,
      z ≫ schubertMinorInclusion (L.quotientFieldSubspaceGraphBasis D m hm K W) c p = q) :=
  schubertMinor_reference_lift_iff _ _ _ ((adaptedBasis_leftSpace U).trans hU.symm) p X q
end LocalDensityMass.BasedLattice
