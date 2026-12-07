import LocalDensityMass.Foundations.LatticeTheory.ModularIteration

/-! Merge equal-scale modular blocks, retaining integral coordinates
and the symmetric h. Distinct-scale rank invariance is separate. -/
noncomputable section
namespace LocalDensityMass.BasedLattice
open scoped Matrix
variable {A F : Type*} [CommRing A] [IsDomain A] [Field F]
    [Algebra A F] [IsFractionRing A F]
section SameScale
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {rank : ι → ℕ} (M : ∀ j, BasedLattice A F (rank j))

/-- Coordinate count of a finite family, including all block ranks. -/
def blockSumRank : ℕ := Fintype.card (Σ j, Fin (rank j))

include M in
omit [DecidableEq ι] in
theorem blockSumRank_pos [Nonempty ι] : 0 < blockSumRank (rank := rank) := by
  obtain ⟨j⟩ := ‹Nonempty ι›
  haveI : Nonempty (Σ j, Fin (rank j)) := ⟨⟨j,⟨0,(M j).rank_pos⟩⟩⟩
  exact Fintype.card_pos

/-- Reindex the product of integral coordinate modules by Fin. -/
def blockSumCoordinates : (Fin (blockSumRank (rank := rank)) → A) ≃ₗ[A]
    ((j : ι) → Fin (rank j) → A) :=
  (LinearEquiv.piCongrLeft A (fun _ : (Σ j, Fin (rank j)) => A)
    (Fintype.equivFin (Σ j, Fin (rank j))).symm).trans
      (LinearEquiv.piCurry A (fun _ _ => A))

/-- The unnormalized Gram on the block product. -/
def blockSumGram : Matrix (Fin (blockSumRank (rank := rank)))
    (Fin (blockSumRank (rank := rank))) A :=
  (Matrix.blockDiagonal' (fun j => (M j).gram)).submatrix
    (Fintype.equivFin (Σ j, Fin (rank j))).symm
    (Fintype.equivFin (Σ j, Fin (rank j))).symm

theorem blockSumGram_pairing (x y : Fin (blockSumRank (rank := rank)) → A) :
    (blockSumGram M).toBilin' x y =
      ∑ j, (M j).h (blockSumCoordinates x j) (blockSumCoordinates y j) := by
  let e := (Fintype.equivFin (Σ j, Fin (rank j))).symm
  rw [Matrix.toBilin'_apply]
  change (∑ a, ∑ b, x a * Matrix.blockDiagonal' (fun j => (M j).gram) (e a) (e b) * y b) = _
  have he : (∑ a, ∑ b, x a * Matrix.blockDiagonal' (fun j => (M j).gram) (e a) (e b) * y b) =
      ∑ a : (Σ j, Fin (rank j)), ∑ b : (Σ j, Fin (rank j)),
        x (e.symm a) * Matrix.blockDiagonal' (fun j => (M j).gram) a b * y (e.symm b) := by
    apply Fintype.sum_equiv e
    intro a
    apply Fintype.sum_equiv e
    intro b
    simp
  rw [he]
  have hc (v : Fin (blockSumRank (rank := rank)) → A) (j : ι) (i : Fin (rank j)) :
      blockSumCoordinates v j i = v (e.symm ⟨j,i⟩) := by
    have transport (a b : Σ j, Fin (rank j)) (hab : a = b) (z : A) :
        Eq.ndrec (motive := fun _ : Σ j, Fin (rank j) => A) z hab = z := by
      cases hab
      rfl
    change Eq.ndrec (motive := fun _ : Σ j, Fin (rank j) => A)
      (v ((Fintype.equivFin (Σ j, Fin (rank j))) ⟨j,i⟩))
      ((Fintype.equivFin (Σ j, Fin (rank j))).symm_apply_apply ⟨j,i⟩) =
        v ((Fintype.equivFin (Σ j, Fin (rank j))) ⟨j,i⟩)
    exact transport _ _ _ _
  simp [Fintype.sum_sigma, Matrix.blockDiagonal'_apply, h, Matrix.toBilin'_apply,
    hc, e]

variable (π : A) (s : ℕ) (hπ : π ≠ 0)
variable (hM : ∀ j, (M j).IsModular π s)

include hπ hM in
/-- The same-scale primitive inverse is assembled from the proved block
presentations. It is not supplied as a new certificate. -/
theorem blockSumGram_scaled_inverse :
    ∃ U C : Matrix (Fin (blockSumRank (rank := rank)))
      (Fin (blockSumRank (rank := rank))) A,
      blockSumGram M = π^s • U ∧ C * U = 1 := by
  let P := fun j => (hM j).presentation hπ
  let e := (Fintype.equivFin (Σ j, Fin (rank j))).symm
  let U := (Matrix.blockDiagonal' (fun j => (P j).primitive)).submatrix e e
  let C := (Matrix.blockDiagonal' (fun j => (P j).inverse)).submatrix e e
  refine ⟨U,C,?_,?_⟩
  · have hf : (fun j => (M j).gram) = (fun j => π^s • (P j).primitive) := by
      funext j; exact (P j).factorization
    simp only [blockSumGram, hf]
    change (Matrix.blockDiagonal' (π^s • fun j => (P j).primitive)).submatrix e e = _
    rw [Matrix.blockDiagonal'_smul]
    rfl
  · change (Matrix.blockDiagonal' (fun j => (P j).inverse)).submatrix e e *
      (Matrix.blockDiagonal' (fun j => (P j).primitive)).submatrix e e = 1
    rw [Matrix.submatrix_mul_equiv _ _ _ e _, ← Matrix.blockDiagonal'_mul]
    have hi : (fun j => (P j).inverse * (P j).primitive) = (1 : ∀ j, Matrix (Fin (rank j)) (Fin (rank j)) A) := by
      funext j; exact (P j).inverse_mul
    rw [hi, Matrix.blockDiagonal'_one, Matrix.submatrix_one_equiv]

variable [Nonempty ι]

/-- Finite same-scale sum as a nondegenerate based lattice. -/
def sameScaleLattice : BasedLattice A F (blockSumRank (rank := rank)) where
  rank_pos := blockSumRank_pos M
  gram := blockSumGram M
  gram_symmetric := by
    ext a b
    change (blockSumGram M) b a = (blockSumGram M) a b
    have hs : (Matrix.blockDiagonal' (fun j => (M j).gram)).IsSymm := by
      rw [Matrix.IsSymm, Matrix.blockDiagonal'_transpose]
      congr 1; funext j; exact (M j).gram_symmetric
    exact hs.apply _ _
  generic_det_ne_zero := by
    obtain ⟨U,C,hH,hi⟩ := blockSumGram_scaled_inverse M π s hπ hM
    have hu : U.det ≠ 0 := by
      have hd := congrArg Matrix.det hi
      rw [Matrix.det_mul, Matrix.det_one] at hd
      intro hz; rw [hz,mul_zero] at hd; exact zero_ne_one hd
    have hd : (blockSumGram M).det ≠ 0 := by
      rw [hH, Matrix.det_smul]
      exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero s hπ)) hu
    change ((algebraMap A F).mapMatrix (blockSumGram M)).det ≠ 0
    rw [← RingHom.map_det]
    intro hz
    exact hd ((IsFractionRing.injective A F) (by simpa only [map_zero] using hz))

theorem sameScaleLattice_modular : (sameScaleLattice M π s hπ hM).IsModular π s := by
  obtain ⟨U,C,hH,hi⟩ := blockSumGram_scaled_inverse M π s hπ hM
  exact (ScaledUnimodularGram.isModular (L := sameScaleLattice M π s hπ hM)
    ⟨U,C,hH,hi⟩ hπ)

theorem sameScaleLattice_pairing (x y : Fin (blockSumRank (rank := rank)) → A) :
    (sameScaleLattice M π s hπ hM).h x y =
      ∑ j, (M j).h (blockSumCoordinates x j) (blockSumCoordinates y j) :=
  blockSumGram_pairing M x y

end SameScale

namespace FiniteModularAssembly
variable {n : ℕ} {L : BasedLattice A F n} {π : A}
variable (J : L.FiniteModularAssembly π)

/-- Exactly the occurring scale values; absent indices are omitted. -/
def occurringScales : Finset ℕ := Finset.univ.image J.scale

abbrev ScaleIndex := ↥J.occurringScales
abbrev ScaleFiber (s : J.ScaleIndex) := {j : J.index // J.scale j = s.val}

theorem scaleFiber_nonempty (s : J.ScaleIndex) : Nonempty (J.ScaleFiber s) := by
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp s.property
  exact ⟨⟨j,hj⟩⟩

/-- Rearrange integral block coordinates into their scale fibres. -/
def regroup : ((s : J.ScaleIndex) → (j : J.ScaleFiber s) → Fin (J.rank j.val) → A) ≃ₗ[A]
    ((j : J.index) → Fin (J.rank j) → A) where
  toFun x j := x ⟨J.scale j, Finset.mem_image.mpr ⟨j,Finset.mem_univ j,rfl⟩⟩ ⟨j,rfl⟩
  invFun x _ j := x j.val
  left_inv x := by
    funext s j
    rcases s with ⟨s,hs⟩
    rcases j with ⟨j,hj⟩
    dsimp at hj
    subst s
    rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The ambient pairing splits on all assembly coordinates. -/
theorem assembly_pairing (x y : (j : J.index) → Fin (J.rank j) → A) :
    L.h (J.decomposition.assembly x) (J.decomposition.assembly y) =
      ∑ j, (J.decomposition.block j).h (x j) (y j) := by
  rw [J.decomposition.assembly_sum y, map_sum]
  congr 1
  funext j
  exact J.decomposition.pairing_component x j (y j)

/-- Regrouping retains the pairing, with all scale fibres included. -/
theorem regroup_pairing
    (x y : (s : J.ScaleIndex) → (j : J.ScaleFiber s) → Fin (J.rank j.val) → A) :
    L.h (J.decomposition.assembly (J.regroup x)) (J.decomposition.assembly (J.regroup y)) =
      ∑ s, ∑ j : J.ScaleFiber s, (J.decomposition.block j.val).h (x s j) (y s j) := by
  rw [J.assembly_pairing]
  let e := Equiv.sigmaSubtypeFiberEquiv J.scale (fun s => s ∈ J.occurringScales)
    (fun j => Finset.mem_image.mpr ⟨j,Finset.mem_univ j,rfl⟩)
  have he : (∑ j, (J.decomposition.block j).h (J.regroup x j) (J.regroup y j)) =
      ∑ p : (Σ s : J.ScaleIndex, J.ScaleFiber s),
        (J.decomposition.block p.2.val).h (x p.1 p.2) (y p.1 p.2) := by
    apply Fintype.sum_equiv e.symm
    intro j
    rfl
  rw [he, Fintype.sum_sigma]

variable (hπ : π ≠ 0)

/-- Merged rank, summing all coordinates of a nonempty scale fibre. -/
def groupedRank (s : J.ScaleIndex) : ℕ :=
  blockSumRank (rank := fun j : J.ScaleFiber s => J.rank j.val)

/-- H based block for a single occurring scale. -/
def groupedBlock (s : J.ScaleIndex) : BasedLattice A F (J.groupedRank s) := by
  letI := J.scaleFiber_nonempty s
  exact sameScaleLattice (fun j : J.ScaleFiber s => J.decomposition.block j.val)
    π s.val hπ (fun j => by simpa only [j.property] using J.modular j.val)

theorem groupedBlock_modular (s : J.ScaleIndex) : (J.groupedBlock hπ s).IsModular π s.val := by
  letI := J.scaleFiber_nonempty s
  exact sameScaleLattice_modular _ π s.val hπ _

/-- Integral coordinates for a merged block, before ambient assembly. -/
def groupedCoordinates (s : J.ScaleIndex) : (Fin (J.groupedRank s) → A) ≃ₗ[A]
    ((j : J.ScaleFiber s) → Fin (J.rank j.val) → A) := blockSumCoordinates

theorem groupedBlock_pairing (s : J.ScaleIndex) (x y : Fin (J.groupedRank s) → A) :
    (J.groupedBlock hπ s).h x y =
      ∑ j : J.ScaleFiber s, (J.decomposition.block j.val).h
        (J.groupedCoordinates s x j) (J.groupedCoordinates s y j) := by
  letI := J.scaleFiber_nonempty s
  exact sameScaleLattice_pairing _ π s.val hπ _ x y

/-- Full ambient integral coordinates after merging equal scales. -/
def groupedAssembly : ((s : J.ScaleIndex) → Fin (J.groupedRank s) → A) ≃ₗ[A] (Fin n → A) :=
  (LinearEquiv.piCongrRight (fun s => J.groupedCoordinates s)).trans
    (J.regroup.trans J.decomposition.assembly)

theorem groupedAssembly_pairing (x y : (s : J.ScaleIndex) → Fin (J.groupedRank s) → A) :
    L.h (J.groupedAssembly x) (J.groupedAssembly y) =
      ∑ s, (J.groupedBlock hπ s).h (x s) (y s) := by
  change L.h (J.decomposition.assembly (J.regroup _)) (J.decomposition.assembly (J.regroup _)) = _
  rw [J.regroup_pairing]
  congr 1
  funext s
  exact (J.groupedBlock_pairing hπ s (x s) (y s)).symm

/-- Orthogonal modular decomposition indexed by distinct occurring scales. -/
def groupedDecomposition : L.BasedOrthogonalDecomposition J.ScaleIndex J.groupedRank where
  block := J.groupedBlock hπ
  assembly := J.groupedAssembly
  restriction s x y := by
    rw [J.groupedAssembly_pairing hπ]
    rw [Finset.sum_eq_single s]
    · simp
    · intro t _ hts
      simp [Pi.single_eq_of_ne hts]
    · simp
  orthogonal s t hst x y := by
    rw [J.groupedAssembly_pairing hπ]
    apply Finset.sum_eq_zero
    intro u _
    by_cases hus : u = s
    · subst u; simp [Pi.single_eq_of_ne hst]
    · simp [Pi.single_eq_of_ne hus]

/-- Coordinate ranks add within each scale fibre. -/
theorem groupedRank_eq_sum (s : J.ScaleIndex) :
    J.groupedRank s = ∑ j : J.ScaleFiber s, J.rank j.val := by
  simp [groupedRank, blockSumRank, Fintype.card_sigma]

/-- Attained largest scale of a finite modular assembly. -/
def largestScale : ℕ := J.decomposition.largestScale J.scale

include hπ in
/-- At all sufficiently large indices the intrinsic A_i scale detects the
largest constituent scale, even before equal-scale merging. -/
theorem pairingScale_above_largest {i : ℕ} (hi : J.largestScale ≤ i) :
    L.scaleIdeal (L.pairingLattice π i) = Ideal.span {π^(2*i-J.largestScale)} := by
  rw [J.decomposition.pairingLattice_scaleIdeal_jordan π hπ J.scale J.modular]
  apply le_antisymm
  · apply iSup_le
    intro j
    apply Ideal.span_le.mpr
    apply Set.singleton_subset_iff.mpr
    apply Ideal.mem_span_singleton.mpr
    have hs := J.decomposition.scale_le_largest J.scale j
    change J.scale j ≤ J.largestScale at hs
    exact pow_dvd_pow π (by omega)
  · obtain ⟨j,hj⟩ := J.decomposition.largestScale_occurs J.scale
    change J.scale j = J.largestScale at hj
    have hn : 2*(i-J.scale j)+J.scale j = 2*i-J.largestScale := by omega
    simpa only [hn] using (le_iSup (fun j => Ideal.span {π^(2*(i-J.scale j)+J.scale j)}) j)

/-- The largest modular scale is independent of every assembly choice. -/
theorem largestScale_eq (hπi : Irreducible π) (K : L.FiniteModularAssembly π) :
    J.largestScale = K.largestScale := by
  let i := J.largestScale+K.largestScale
  have he : Ideal.span {π^(2*i-J.largestScale)} = Ideal.span {π^(2*i-K.largestScale)} :=
    (J.pairingScale_above_largest hπi.ne_zero (i := i) (by dsimp [i]; omega)).symm.trans
      (K.pairingScale_above_largest hπi.ne_zero (i := i) (by dsimp [i]; omega))
  have h₁ := (DVR.span_pow_le_span_pow_iff π hπi _ _).mp he.le
  have h₂ := (DVR.span_pow_le_span_pow_iff π hπi _ _).mp he.ge
  dsimp [i] at h₁ h₂
  omega

end FiniteModularAssembly

/-- The source Jordan formulation, with distinct modular scales. Ranks
are positive; missing scales are omitted rather than fabricated. -/
structure JordanAssembly (L : BasedLattice A F n) (π : A) extends L.FiniteModularAssembly π where
  scale_injective : Function.Injective scale

namespace FiniteModularAssembly
variable {n : ℕ} {L : BasedLattice A F n} {π : A}
variable (J : L.FiniteModularAssembly π) (hπ : π ≠ 0)

/-- Merge all equal-scale blocks without new arithmetic certificates. -/
def toJordanAssembly : L.JordanAssembly π where
  index := J.ScaleIndex
  rank := J.groupedRank
  decomposition := J.groupedDecomposition hπ
  scale := Subtype.val
  modular := J.groupedBlock_modular hπ
  scale_injective := Subtype.val_injective

end FiniteModularAssembly

variable [IsDiscreteValuationRing A] {n : ℕ}

/-- Distinct-scale source Jordan splitting existence for every DVR lattice. -/
theorem exists_jordanAssembly (L : BasedLattice A F n) (π : A) (hπ : Irreducible π) :
    Nonempty (L.JordanAssembly π) :=
  ⟨(L.finiteModularAssembly π hπ).toJordanAssembly hπ.ne_zero⟩

/-- Chosen source Jordan assembly from the DVR lattice. -/
def jordanAssembly (L : BasedLattice A F n) (π : A) (hπ : Irreducible π) :
    L.JordanAssembly π := Classical.choice (L.exists_jordanAssembly π hπ)

/-- Source largest Jordan scale of the constructed distinct-scale splitting. -/
def jordanScaleBound (L : BasedLattice A F n) (π : A) (hπ : Irreducible π) : ℕ :=
  (L.jordanAssembly π hπ).toFiniteModularAssembly.largestScale

/-- Equal-scale merging preserves the intrinsic largest modular scale. -/
theorem jordanScaleBound_eq_modularScaleBound (L : BasedLattice A F n)
    (π : A) (hπ : Irreducible π) : L.jordanScaleBound π hπ = L.modularScaleBound π hπ :=
  (L.jordanAssembly π hπ).toFiniteModularAssembly.largestScale_eq hπ (L.finiteModularAssembly π hπ)

variable [CharZero A] {κ : Type*} [Field κ] [Fintype κ] [CharP κ 2]

/-- Source strict s_t+e support with distinct-scale Jordan existence
and choice-independent s_t derived, rather than supplied. -/
theorem residualSupport_subset_jordanScaleBound (L : BasedLattice A F n) (D : DyadicBase A κ) :
    L.residualSupport D ⊆ Set.Iic
      (L.jordanScaleBound D.uniformizer D.uniformizer_irreducible+D.ramificationIndex) := by
  rw [L.jordanScaleBound_eq_modularScaleBound]
  exact L.residualSupport_subset_modularScaleBound D

end LocalDensityMass.BasedLattice
