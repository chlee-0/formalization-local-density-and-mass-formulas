import LocalDensityMass.Foundations.FlagVarieties.SchubertCells.FlagSchubertReference
import LocalDensityMass.Foundations.FlagVarieties.SchubertCells.FlagSchubertPivot

/-! Coordinate-prefix reference subspaces in the same carrier.
These split frames do not construct the flag pivot opens or cells. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module TensorProduct
open scoped BigOperators TensorProduct
universe u
namespace LocalDensityMass.DeterminantalRank
variable {R : Type u} [CommRing R] {M N M' N' : Type}
  [Fintype M] [Fintype N] [Fintype M'] [Fintype N']
  [DecidableEq M] [DecidableEq N] [DecidableEq M'] [DecidableEq N']

/-- Finite coordinate relabeling preserves the whole minor ideal. -/
theorem ideal_submatrix_equiv (A : Matrix M N R) (e : M' ≃ M) (f : N' ≃ N) (p : ℕ) :
    ideal (A.submatrix e f) p = ideal A p := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨⟨r,c⟩,rfl⟩
    exact Ideal.subset_span (Set.mem_range_self ((e ∘ r),(f ∘ c)))
  · apply Ideal.span_le.mpr
    rintro _ ⟨⟨r,c⟩,rfl⟩
    have he : (A.submatrix e f).submatrix (e.symm ∘ r) (f.symm ∘ c) = A.submatrix r c := by
      ext i j
      simp
    change (A.submatrix r c).det ∈ ideal (A.submatrix e f) p
    rw [← he]
    exact Ideal.subset_span (Set.mem_range_self ((e.symm ∘ r),(f.symm ∘ c)))
end LocalDensityMass.DeterminantalRank

namespace LocalDensityMass.SchubertPrefix
variable {n : ℕ}

/-- The complement labels of a coordinate prefix, including both end cutoffs. -/
abbrev suffix (n a : ℕ) := {i : Fin n // a ≤ i.val}

/-- Partition of the same finite basis labels. -/
def splitEquiv (a : ℕ) : (SchubertPivot.column (n := n) a ⊕ suffix n a) ≃ Fin n where
  toFun := Sum.elim Subtype.val Subtype.val
  invFun i := if h : i.val < a then Sum.inl ⟨i,h⟩ else Sum.inr ⟨i,by omega⟩
  left_inv x := by cases x with
    | inl i => simp [i.property]
    | inr i => simp [not_lt_of_ge i.property]
  right_inv i := by dsimp; split <;> rfl

variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]
  (e : Basis (Fin n) k V)

/-- A split basis of the carrier, with a fixed ordered reference prefix. -/
def basis (a : ℕ) : Basis (SchubertPivot.column (n := n) a ⊕ suffix n a) k V :=
  e.reindex (splitEquiv a).symm

theorem basis_left (a : ℕ) (i : SchubertPivot.column (n := n) a) :
    basis e a (Sum.inl i) = e i.val := by simp [basis,splitEquiv]

theorem basis_right (a : ℕ) (i : suffix n a) :
    basis e a (Sum.inr i) = e i.val := by simp [basis,splitEquiv]

/-- The reference is the span of the prefix vectors. -/
def space (a : ℕ) : Submodule k V :=
  Submodule.span k {v | ∃ i : Fin n, i.val < a ∧ e i = v}

theorem leftSpace_basis (a : ℕ) : SubspaceGraphChart.leftSpace (basis e a) = space e a := by
  unfold SubspaceGraphChart.leftSpace space
  apply congrArg (Submodule.span k)
  ext v
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨i.val,i.property,basis_left e a i |>.symm⟩
  · rintro ⟨i,hi,rfl⟩
    exact ⟨⟨i,hi⟩,basis_left e a ⟨i,hi⟩⟩

theorem space_mono {a b : ℕ} (h : a ≤ b) : space e a ≤ space e b := by
  apply Submodule.span_mono
  rintro v ⟨i,hi,rfl⟩
  exact ⟨i,lt_of_lt_of_le hi h,rfl⟩

theorem space_zero : space e 0 = ⊥ := by
  simp [space]

theorem space_full : space e n = ⊤ := by
  have he : {v | ∃ i : Fin n, i.val < n ∧ e i = v} = Set.range e := by
    ext v
    simp only [Set.mem_ofPred_eq,Set.mem_range]
    constructor
    · rintro ⟨i,_,hi⟩; exact ⟨i,hi⟩
    · rintro ⟨i,rfl⟩; exact ⟨i,i.isLt,rfl⟩
  rw [space,he,e.span_eq]

variable (T : Type u) [CommRing T] [Algebra k T]

/-- Reindexing retains the scalar coordinate, even over zero rings. -/
theorem basis_scalar_repr (a : ℕ) (z : T ⊗[k] V)
    (i : SchubertPivot.column (n := n) a ⊕ suffix n a) :
    ((basis e a).baseChange T).repr z i = (e.baseChange T).repr z (splitEquiv a i) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,Finsupp.add_apply,hx,hy]
  | tmul c v => simp [Basis.baseChange_repr_tmul,basis]

/-- The quotient is exactly restriction to the complementary coordinates. -/
theorem quotient_apply (a : ℕ) (z : T ⊗[k] V) (i : suffix n a) :
    SubspaceGraphChart.scalarQuotient (basis e a) T 0 z i =
      (e.baseChange T).repr z i.val := by
  change ((basis e a).baseChange T).repr z (Sum.inr i) -
    ∑ j, (0 : T) * ((basis e a).baseChange T).repr z (Sum.inl j) = _
  simp only [zero_mul,Finset.sum_const_zero,sub_zero]
  exact basis_scalar_repr e T a z (Sum.inr i)

/-- The whole zero graph is the same scalar extension of the prefix subspace. -/
theorem scalarGraph_zero (a : ℕ) :
    SubspaceGraphChart.scalarGraph (basis e a) T 0 =
      LinearMap.range (AlgebraTensorModule.lTensor T T (space e a).subtype) := by
  rw [SubspaceGraphChart.scalarGraph_zero,leftSpace_basis]

/-- Exact whole membership equations for the coordinate-prefix reference. -/
theorem mem_scalar_prefix (a : ℕ) (z : T ⊗[k] V) :
    z ∈ LinearMap.range (AlgebraTensorModule.lTensor T T (space e a).subtype) ↔
      ∀ i : suffix n a, (e.baseChange T).repr z i.val = 0 := by
  rw [← scalarGraph_zero,← SubspaceGraphChart.scalarQuotient_ker,LinearMap.mem_ker]
  simp only [funext_iff,Pi.zero_apply,quotient_apply]
/-- Permutation relabeling of the complementary reference coordinates. -/
def rowEquiv (w : Equiv.Perm (Fin n)) (a : ℕ) :
    SchubertPivot.row w a ≃ suffix n a where
  toFun i := ⟨w i.val,i.property⟩
  invFun i := ⟨w.symm i.val,by simpa using i.property⟩
  left_inv i := by apply Subtype.ext; exact w.symm_apply_apply i.val
  right_inv i := by apply Subtype.ext; exact w.apply_symm_apply i.val

/-- Column operator in the same tensor carrier, not a detached matrix space. -/
def frameMap (w : Equiv.Perm (Fin n)) (L : Matrix (Fin n) (Fin n) T) (b : ℕ) :
    (SchubertPivot.column (n := n) b → T) →ₗ[T] (T ⊗[k] V) :=
  (e.baseChange T).equivFun.symm.toLinearMap.comp
    (L.submatrix w.symm Subtype.val).mulVecLin

/-- The pivot block IS quotient-after-frame, with the exact row relabeling. -/
theorem quotient_frame_block (w : Equiv.Perm (Fin n)) (L : Matrix (Fin n) (Fin n) T)
    (a b : ℕ) :
    (LinearMap.toMatrix' ((SubspaceGraphChart.scalarQuotient (basis e a) T 0).comp
      (frameMap e T w L b))).submatrix (rowEquiv w a) id = SchubertPivot.block L w a b := by
  ext i j
  change SubspaceGraphChart.scalarQuotient (basis e a) T 0
    (frameMap e T w L b (Pi.single j 1)) (rowEquiv w a i) = L i.val j.val
  rw [quotient_apply]
  change (e.baseChange T).equivFun
    ((e.baseChange T).equivFun.symm ((L.submatrix w.symm Subtype.val).mulVec (Pi.single j 1))) _ = _
  rw [LinearEquiv.apply_symm_apply,Matrix.mulVec_single_one]
  simp [rowEquiv]

/-- The quotient-frame operator has EXACTLY the whole pivot-block ideal. -/
theorem quotient_frame_ideal (w : Equiv.Perm (Fin n)) (L : Matrix (Fin n) (Fin n) T)
    (a b p : ℕ) :
    DeterminantalRank.ideal (LinearMap.toMatrix'
      ((SubspaceGraphChart.scalarQuotient (basis e a) T 0).comp (frameMap e T w L b))) p =
      DeterminantalRank.ideal (SchubertPivot.block L w a b) p := by
  rw [← quotient_frame_block e T w L a b]
  exact (DeterminantalRank.ideal_submatrix_equiv _ (rowEquiv w a) (Equiv.refl _) p).symm

/-- Every cutoff uses the exact rank-count minor size in the whole quotient operators. -/
theorem quotient_frame_rank_ideal (w : Equiv.Perm (Fin n))
    (L : Matrix (Fin n) (Fin n) T) :
    (⨆ (a : Fin (n+1)) (b : Fin (n+1)), DeterminantalRank.ideal (LinearMap.toMatrix'
      ((SubspaceGraphChart.scalarQuotient (basis e a.val) T 0).comp (frameMap e T w L b.val)))
        (b.val-SchubertPivot.rankCount w a.val b.val+1)) = SchubertPivot.ideal L w := by
  simp only [quotient_frame_ideal,SchubertPivot.ideal_rank_formula]

/-- Every cutoff of a complete flag has these split prefix frames internally. -/
theorem complete_flag_prefix_basis [Module.Finite k V]
    (s : List (Submodule k V)) (hs : s.IsChain CompleteFlagBasis.step)
    (hh : s.head? = some ⊥) (hl : s.getLast? = some ⊤) :
    ∃ N : ℕ, ∃ e : Basis (Fin N) k V,
      ∀ a : Fin (N+1), space e a.val ∈ s := by
  obtain ⟨N,e,he⟩ := CompleteFlagBasis.basis_of_flag s hs hh hl
  refine ⟨N,e,?_⟩
  intro a
  by_cases ha : a.val = 0
  · rw [ha,space_zero]
    exact List.mem_of_head? hh
  · let j : Fin N := ⟨a.val-1,by have := a.isLt; omega⟩
    have hj : j.val+1 = a.val := by dsimp [j]; omega
    simpa only [space,hj] using he j
end LocalDensityMass.SchubertPrefix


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
variable (W : Submodule K (L.quotientFieldBorelLineIndex D m hm K → K))
  {N : ℕ} (e : Basis (Fin N) K (L.quotientFieldBorelLineIndex D m hm K → K))
  (a p : ℕ)

/-- The receiver at a coordinate-prefix reference has a split-frame Iso.
No alternate reference basis or same-U certificate is supplied. -/
def quotientFieldGraphSchubertPrefixIso :
    L.quotientFieldGraphSchubertMinorObject D m hm K W (SchubertPrefix.space e a) p ≅
      schubertMinorObject (L.quotientFieldSubspaceGraphBasis D m hm K W)
        (SchubertPrefix.basis e a) p :=
  schubertReferenceIso _ _ _ ((adaptedBasis_leftSpace _).trans
    (SchubertPrefix.leftSpace_basis e a).symm) p

/-- Both triangles retain the whole inclusion and same source graph chart. -/
theorem quotientFieldGraphSchubertPrefixIso_triangles :
    (L.quotientFieldGraphSchubertPrefixIso D m hm K W e a p).hom ≫
        schubertMinorInclusion (L.quotientFieldSubspaceGraphBasis D m hm K W)
          (SchubertPrefix.basis e a) p =
      L.quotientFieldGraphSchubertMinorInclusion D m hm K W (SchubertPrefix.space e a) p ∧
    (L.quotientFieldGraphSchubertPrefixIso D m hm K W e a p).inv ≫
        L.quotientFieldGraphSchubertMinorInclusion D m hm K W (SchubertPrefix.space e a) p =
      schubertMinorInclusion (L.quotientFieldSubspaceGraphBasis D m hm K W)
        (SchubertPrefix.basis e a) p :=
  schubertReferenceIso_triangles _ _ _ ((adaptedBasis_leftSpace _).trans
    (SchubertPrefix.leftSpace_basis e a).symm) p

/-- Every Scheme has the exact unique whole lift criterion in the prefix coordinates. -/
theorem quotientFieldGraphSchubertPrefix_lift_iff
    (X : Over (NaiveOrthogonal.Base (A := K)))
    (q : X ⟶ L.quotientFieldSubspaceGraphChart D m hm K W) :
    (∃! z : X ⟶ L.quotientFieldGraphSchubertMinorObject D m hm K W
      (SchubertPrefix.space e a) p,
      z ≫ L.quotientFieldGraphSchubertMinorInclusion D m hm K W
        (SchubertPrefix.space e a) p = q) ↔
    ∀ (r : Fin p → SchubertPrefix.suffix N a)
      (t : Fin p → Fin (finrank K W)),
      ((incidenceMatrix (L.quotientFieldSubspaceGraphBasis D m hm K W)
        (SchubertPrefix.basis e a) (coordinates q) 0).submatrix r t).det = 0 := by
  exact (schubertMinor_reference_lift_iff
    (L.quotientFieldSubspaceGraphBasis D m hm K W)
    (L.quotientFieldSubspaceGraphBasis D m hm K (SchubertPrefix.space e a))
    (SchubertPrefix.basis e a)
    ((adaptedBasis_leftSpace _).trans (SchubertPrefix.leftSpace_basis e a).symm) p X q).trans
    (schubertMinor_lift_iff _ _ p X q)

/-- The same chosen Borel supplies a reference basis whose every prefix is in its flag.
No completeness or basis certificate is supplied to this application. -/
theorem quotientFieldBorelSchubertPrefix_basis :
    ∃ N : ℕ, ∃ e : Basis (Fin N) K (L.quotientFieldBorelLineIndex D m hm K → K),
      ∀ a : Fin (N+1), SchubertPrefix.space e a.val ∈
        L.quotientFieldBorelChevalleyFlag D m hm K := by
  exact SchubertPrefix.complete_flag_prefix_basis _
    (CompleteFlagBasis.chain_of_character _ _ (L.quotientFieldBorelChevalleyFlag_chain D m hm K))
    rfl (L.quotientFieldBorelChevalleyFlag_last D m hm K)
end LocalDensityMass.BasedLattice
