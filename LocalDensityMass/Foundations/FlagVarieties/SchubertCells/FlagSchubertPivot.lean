import LocalDensityMass.Foundations.FlagVarieties.SchubertCells.FlagSchubertMinors

/-! Whole pivot-minor ideals over arbitrary commutative rings.
The affine pivot-open and its classifier Iso are not asserted here. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module
open scoped BigOperators
universe u
namespace LocalDensityMass.DeterminantalRank
variable {R : Type u} [CommRing R] {M N T : Type}
  [Fintype T] [DecidableEq T]

/-- A literal minor on ANY finite index type belongs to the OLD whole minor ideal. -/
theorem det_mem_ideal (A : Matrix M N R) (r : T → M) (c : T → N) :
    (A.submatrix r c).det ∈ ideal A (Fintype.card T) := by
  let e := (Fintype.equivFin T).symm
  have h := Ideal.subset_span (s := Set.range (fun rc :
    (Fin (Fintype.card T) → M) × (Fin (Fintype.card T) → N) => (A.submatrix rc.1 rc.2).det))
    (Set.mem_range_self ((r ∘ e),(c ∘ e)))
  have he : (A.submatrix (r ∘ e) (c ∘ e)).det = (A.submatrix r c).det :=
    by simpa only [Matrix.submatrix_submatrix] using Matrix.det_submatrix_equiv_self e (A.submatrix r c)
  rw [he] at h
  exact h

variable [DecidableEq N]

/-- More selected columns than potentially nonzero column labels force every minor to vanish. -/
theorem minors_zero_of_column_support (A : Matrix M N R) (s : Finset N) (p : ℕ)
    (hp : s.card < p) (hz : ∀ i j, j ∉ s → A i j = 0) :
    ∀ (r : Fin p → M) (c : Fin p → N), (A.submatrix r c).det = 0 := by
  intro r c
  by_cases h : ∀ j, c j ∈ s
  · let f : Fin p → s := fun j => ⟨c j,h j⟩
    have hn : ¬ Function.Injective f := by
      intro hi
      have hc := Fintype.card_le_of_injective f hi
      simp only [Fintype.card_fin,Fintype.card_coe] at hc
      omega
    obtain ⟨i,j,he,hij⟩ := Function.not_injective_iff.mp hn
    apply Matrix.det_zero_of_column_eq hij
    intro k
    exact congrArg (fun t => A (r k) t) (congrArg Subtype.val he)
  · obtain ⟨j,hj⟩ := not_forall.mp h
    exact Matrix.det_eq_zero_of_column_eq_zero j (fun i => hz (r i) (c j) hj)
end LocalDensityMass.DeterminantalRank

namespace LocalDensityMass.SchubertPivot
variable {R : Type u} [CommRing R] {n : ℕ}

abbrev row (w : Equiv.Perm (Fin n)) (a : ℕ) := {k : Fin n // a ≤ (w k).val}
abbrev column (b : ℕ) := {j : Fin n // j.val < b}
abbrev survivor (w : Equiv.Perm (Fin n)) (a b : ℕ) :=
  {j : Fin n // j.val < b ∧ a ≤ (w j).val}

def block (L : Matrix (Fin n) (Fin n) R) (w : Equiv.Perm (Fin n)) (a b : ℕ) :
    Matrix (row w a) (column (n := n) b) R := L.submatrix Subtype.val Subtype.val

/-- The EXACT finite sum of whole rank-minor ideals, with all thresholds from zero through n. -/
def ideal (L : Matrix (Fin n) (Fin n) R) (w : Equiv.Perm (Fin n)) : Ideal R :=
  ⨆ (a : Fin (n+1)) (b : Fin (n+1)),
    DeterminantalRank.ideal (block L w a.val b.val) (Fintype.card (survivor w a.val b.val) + 1)

/-- The literal forbidden lower-entry ideal; the whole ideal is never radicalized. -/
def forbiddenIdeal (L : Matrix (Fin n) (Fin n) R) (w : Equiv.Perm (Fin n)) : Ideal R :=
  Ideal.span (Set.range (fun ij : {ij : Fin n × Fin n // ij.2 < ij.1 ∧ w ij.2 < w ij.1} =>
    L ij.val.1 ij.val.2))

/-- Row choice for the selected minor which extracts the forbidden entry L_kj. -/
def selectedRow (w : Equiv.Perm (Fin n)) (j k : Fin n) (hw : w j < w k) :
    (survivor w ((w j).val+1) (j.val+1) ⊕ Unit) → row w ((w j).val+1)
  | Sum.inl i => ⟨i.val,i.property.2⟩
  | Sum.inr _ => ⟨k,by simpa using hw⟩

def selectedColumn (w : Equiv.Perm (Fin n)) (j : Fin n) :
    (survivor w ((w j).val+1) (j.val+1) ⊕ Unit) → column (n := n) (j.val+1)
  | Sum.inl i => ⟨i.val,i.property.1⟩
  | Sum.inr _ => ⟨j,by omega⟩

/-- The selected block determinant is L_kj ITSELF, without a sign or an induction. -/
theorem selected_det (L : Matrix (Fin n) (Fin n) R)
    (hup : ∀ i j, i < j → L i j = 0) (hd : ∀ i, L i i = 1)
    (w : Equiv.Perm (Fin n)) (j k : Fin n) (hk : j < k) (hw : w j < w k) :
    ((block L w ((w j).val+1) (j.val+1)).submatrix
      (selectedRow w j k hw) (selectedColumn w j)).det = L k j := by
  let S := survivor w ((w j).val+1) (j.val+1)
  have hi (i : S) : i.val < j := by
    have hp := i.property
    have hn : i.val ≠ j := by
      intro he
      rw [he] at hp
      omega
    have hil : i.val.val ≤ j.val := by omega
    exact lt_of_le_of_ne hil hn
  have he : (block L w ((w j).val+1) (j.val+1)).submatrix
      (selectedRow w j k hw) (selectedColumn w j) =
      Matrix.fromBlocks (L.submatrix (fun i : S => i.val) (fun i : S => i.val))
        (0 : Matrix S Unit R) (fun _ (i : S) => L k i.val) (fun _ _ : Unit => L k j) := by
    ext a b
    cases a with
    | inl a => cases b with
      | inl b => rfl
      | inr b => exact hup a.val j (hi a)
    | inr a => cases b <;> rfl
  have ht : (L.submatrix (fun i : S => i.val) (fun i : S => i.val)).IsLowerTriangular := by
    intro i l h
    exact hup i.val l.val h
  have hdet : (L.submatrix (fun i : S => i.val) (fun i : S => i.val)).det = 1 := by
    rw [Matrix.det_of_isLowerTriangular _ ht]
    simp [hd]
  calc
    _ = (Matrix.fromBlocks (L.submatrix (fun i : S => i.val) (fun i : S => i.val))
        (0 : Matrix S Unit R) (fun _ (i : S) => L k i.val) (fun _ _ : Unit => L k j)).det :=
      congrArg Matrix.det he
    _ = (L.submatrix (fun i : S => i.val) (fun i : S => i.val)).det *
        Matrix.det (fun _ _ : Unit => L k j) := Matrix.det_fromBlocks_zero₁₂ _ _ _
    _ = L k j := by
      rw [hdet,one_mul]
      exact Matrix.det_unique (fun _ _ : Unit => L k j)


/-- The lower forbidden-entry ideal is contained in the finite rank-minor ideal. -/
theorem forbiddenIdeal_le (L : Matrix (Fin n) (Fin n) R)
    (hup : ∀ i j, i < j → L i j = 0) (hd : ∀ i, L i i = 1)
    (w : Equiv.Perm (Fin n)) : forbiddenIdeal L w ≤ ideal L w := by
  rw [forbiddenIdeal,Ideal.span_le]
  rintro _ ⟨⟨⟨k,j⟩,hk,hw⟩,rfl⟩
  let a : Fin (n+1) := ⟨(w j).val+1,by have := (w j).isLt; omega⟩
  let b : Fin (n+1) := ⟨j.val+1,by have := j.isLt; omega⟩
  have hm := DeterminantalRank.det_mem_ideal (block L w a.val b.val)
    (selectedRow w j k hw) (selectedColumn w j)
  have he := selected_det L hup hd w j k hk hw
  rw [he] at hm
  have ht : Fintype.card (survivor w a.val b.val ⊕ Unit) =
      Fintype.card (survivor w a.val b.val)+1 := by simp
  rw [ht] at hm
  have hle : DeterminantalRank.ideal (block L w a.val b.val)
      (Fintype.card (survivor w a.val b.val)+1) ≤ ideal L w :=
    le_iSup_of_le a (le_iSup_of_le b le_rfl)
  exact hle hm

/-- Index normalization for the remaining quotient columns. -/
def survivorEquiv (w : Equiv.Perm (Fin n)) (a b : ℕ) :
    survivor w a b ≃ {j : column (n := n) b // a ≤ (w j.val).val} where
  toFun j := ⟨⟨j.val,j.property.1⟩,j.property.2⟩
  invFun j := ⟨j.val.val,j.val.property,j.property⟩
  left_inv j := rfl
  right_inv j := rfl

/-- Modulo the forbidden whole ideal, only the surviving column labels remain. -/
theorem ideal_le_forbiddenIdeal (L : Matrix (Fin n) (Fin n) R)
    (hup : ∀ i j, i < j → L i j = 0)
    (w : Equiv.Perm (Fin n)) : ideal L w ≤ forbiddenIdeal L w := by
  let φ := Ideal.Quotient.mk (forbiddenIdeal L w)
  apply iSup_le
  intro a
  apply iSup_le
  intro b
  have hker : RingHom.ker φ = forbiddenIdeal L w := Ideal.mk_ker
  rw [← hker,DeterminantalRank.ideal_le_ker_iff]
  let s : Finset (column (n := n) b.val) := Finset.univ.filter (fun j => a.val ≤ (w j.val).val)
  have hs : s.card = Fintype.card (survivor w a.val b.val) := by
    rw [Fintype.card_congr (survivorEquiv w a.val b.val),Fintype.card_subtype]
  apply DeterminantalRank.minors_zero_of_column_support _ s _ (by rw [hs]; omega)
  intro i j hj
  have hjw : (w j.val).val < a.val := by
    have hn : ¬ a.val ≤ (w j.val).val := by simpa only [s,Finset.mem_filter,Finset.mem_univ,true_and] using hj
    omega
  change φ (L i.val j.val) = 0
  by_cases hij : i.val < j.val
  · rw [hup _ _ hij,map_zero]
  · have hji : j.val < i.val := by
      have hn : i.val ≠ j.val := by
        intro he
        have hip := i.property
        rw [he] at hip
        omega
      exact lt_of_le_of_ne (le_of_not_gt hij) (Ne.symm hn)
    have hw : w j.val < w i.val := by have hip := i.property; change (w j.val).val < (w i.val).val; omega
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    unfold forbiddenIdeal
    exact Ideal.subset_span ⟨⟨(i.val,j.val),hji,hw⟩,rfl⟩

/-- Whole pivot rank ideal equals the forbidden lower-entry ideal over every ring. -/
theorem ideal_eq_forbiddenIdeal (L : Matrix (Fin n) (Fin n) R)
    (hup : ∀ i j, i < j → L i j = 0) (hd : ∀ i, L i i = 1)
    (w : Equiv.Perm (Fin n)) : ideal L w = forbiddenIdeal L w :=
  le_antisymm (ideal_le_forbiddenIdeal L hup w) (forbiddenIdeal_le L hup hd w)

/-- The literal upper-left rank table, in zero-based cutoff notation. -/
def rankCount (w : Equiv.Perm (Fin n)) (a b : ℕ) : ℕ :=
  Fintype.card {j : column (n := n) b // (w j.val).val < a}

/-- Prefix labels are the b labels, including b=0 and b=n. -/
def prefixEquiv (b : Fin (n+1)) : column (n := n) b.val ≃ Fin b.val where
  toFun j := ⟨j.val.val,j.property⟩
  invFun j := ⟨⟨j.val,by have := b.isLt; have := j.isLt; omega⟩,j.isLt⟩
  left_inv j := rfl
  right_inv j := rfl

theorem prefix_card (b : Fin (n+1)) : Fintype.card (column (n := n) b.val) = b.val := by
  simpa only [Fintype.card_fin] using Fintype.card_congr (prefixEquiv b)

/-- Exact cardinal normalization: surviving columns = b-r_w(a,b). -/
theorem survivor_card (w : Equiv.Perm (Fin n)) (a : ℕ) (b : Fin (n+1)) :
    Fintype.card (survivor w a b.val) = b.val-rankCount w a b.val := by
  rw [Fintype.card_congr (survivorEquiv w a b.val)]
  have h := Fintype.card_subtype_compl (fun j : column (n := n) b.val => (w j.val).val < a)
  simpa only [not_lt,rankCount,prefix_card] using h

/-- The finite ideal uses EXACTLY the Schubert minor size b-r_w(a,b)+1. -/
theorem ideal_rank_formula (L : Matrix (Fin n) (Fin n) R) (w : Equiv.Perm (Fin n)) :
    ideal L w = ⨆ (a : Fin (n+1)) (b : Fin (n+1)),
      DeterminantalRank.ideal (block L w a.val b.val) (b.val-rankCount w a.val b.val+1) := by
  simp only [ideal,survivor_card]

/-- Strict lower-triangular coordinate labels. -/
abbrev lowerIndex (n : ℕ) := {ij : Fin n × Fin n // ij.2 < ij.1}

/-- The universal same lower unitriangular matrix, over ANY coefficient ring. -/
def universalLower (R : Type u) [CommRing R] (n : ℕ) :
    Matrix (Fin n) (Fin n) (MvPolynomial (lowerIndex n) R) :=
  fun i j => if h : j < i then MvPolynomial.X ⟨(i,j),h⟩ else if i=j then 1 else 0

theorem universalLower_upper (R : Type u) [CommRing R] (n : ℕ) (i j : Fin n) (h : i < j) :
    universalLower R n i j = 0 := by
  simp only [universalLower,not_lt_of_ge (le_of_lt h),dite_false,ne_of_lt h,ite_false]

theorem universalLower_diag (R : Type u) [CommRing R] (n : ℕ) (i : Fin n) :
    universalLower R n i i = 1 := by simp [universalLower]

/-- Literal ideal of forbidden polynomial coordinates, not an abstract vanishing set. -/
def forbiddenCoordinates (R : Type u) [CommRing R] (n : ℕ) (w : Equiv.Perm (Fin n)) :
    Ideal (MvPolynomial (lowerIndex n) R) :=
  Ideal.span (Set.range (fun ij : {ij : Fin n × Fin n // ij.2 < ij.1 ∧ w ij.2 < w ij.1} =>
    (MvPolynomial.X ⟨ij.val,ij.property.1⟩ : MvPolynomial (lowerIndex n) R)))

theorem forbiddenIdeal_universal (R : Type u) [CommRing R] (n : ℕ) (w : Equiv.Perm (Fin n)) :
    forbiddenIdeal (universalLower R n) w = forbiddenCoordinates R n w := by
  unfold forbiddenIdeal forbiddenCoordinates
  congr 1
  apply congrArg Set.range
  funext ij
  simp only [universalLower,dif_pos ij.property.1]

/-- The whole polynomial rank ideal eliminates exactly the forbidden coordinates. -/
theorem universal_ideal_eq (R : Type u) [CommRing R] (n : ℕ) (w : Equiv.Perm (Fin n)) :
    ideal (universalLower R n) w = forbiddenCoordinates R n w :=
  (ideal_eq_forbiddenIdeal _ (universalLower_upper R n) (universalLower_diag R n) w).trans
    (forbiddenIdeal_universal R n w)

/-- Coefficient evaluations detect the whole universal pivot ideal over ANY receiving ring. -/
theorem universal_vanishing_iff (R : Type u) [CommRing R] (n : ℕ)
    (w : Equiv.Perm (Fin n)) {S : Type u} [CommRing S]
    (φ : MvPolynomial (lowerIndex n) R →+* S) :
    (∀ (a b : Fin (n+1))
      (r : Fin (b.val-rankCount w a.val b.val+1) → row w a.val)
      (c : Fin (b.val-rankCount w a.val b.val+1) → column (n := n) b.val),
      (((block (universalLower R n) w a.val b.val).map φ).submatrix r c).det = 0) ↔
    ∀ ij : {ij : Fin n × Fin n // ij.2 < ij.1 ∧ w ij.2 < w ij.1},
      φ (MvPolynomial.X ⟨ij.val,ij.property.1⟩) = 0 := by
  have h : ideal (universalLower R n) w ≤ RingHom.ker φ ↔
      (∀ (a b : Fin (n+1))
        (r : Fin (b.val-rankCount w a.val b.val+1) → row w a.val)
        (c : Fin (b.val-rankCount w a.val b.val+1) → column (n := n) b.val),
        (((block (universalLower R n) w a.val b.val).map φ).submatrix r c).det = 0) := by
    rw [ideal_rank_formula,iSup_le_iff]
    apply forall_congr'
    intro a
    rw [iSup_le_iff]
    apply forall_congr'
    intro b
    exact DeterminantalRank.ideal_le_ker_iff φ _ _
  rw [← h,universal_ideal_eq,forbiddenCoordinates,Ideal.span_le]
  constructor
  · intro hf ij
    exact hf (Set.mem_range_self ij)
  · intro hf x hx
    obtain ⟨ij,rfl⟩ := hx
    exact hf ij
end LocalDensityMass.SchubertPivot
