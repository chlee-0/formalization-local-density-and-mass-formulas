import LocalDensityMass.Lattice.LocalLattice
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Isomorphisms

/-! The volume modules Mat_n(A) and Sym_n(A) and the symmetrization map. -/
noncomputable section
namespace LocalDensityMass.VolumeMatrices
variable (A : Type*) [CommRing A] (n : ℕ)

/-- The source H is the integral symmetric matrix submodule. -/
def symmetricLattice : Submodule A (Matrix (Fin n) (Fin n) A) where
  carrier := {X | X.IsSymm}
  zero_mem' := Matrix.isSymm_zero
  add_mem' := by
    intro X Y hX hY
    exact hX.add hY
  smul_mem' := by
    intro a X hX
    exact hX.smul a

/-- Same X |-> X+transpose X, with entire symmetric codomain. -/
def symMap : Matrix (Fin n) (Fin n) A →ₗ[A] symmetricLattice A n where
  toFun X := ⟨X+X.transpose,Matrix.isSymm_add_transpose_self X⟩
  map_add' := by
    intro X Y
    apply Subtype.ext
    change X+Y+(X+Y).transpose=(X+X.transpose)+(Y+Y.transpose)
    ext i j
    simp only [Matrix.add_apply,Matrix.transpose_apply]
    ring
  map_smul' := by
    intro a X
    apply Subtype.ext
    change a • X+(a • X).transpose=a • (X+X.transpose)
    simp only [Matrix.transpose_smul,smul_add]

/-- The diagonal map modulo the ideal (2). -/
def diagonalModTwo : symmetricLattice A n →ₗ[A]
    (Fin n → A ⧸ Ideal.span ({(2:A)} : Set A)) where
  toFun X i := Ideal.Quotient.mk _ (X.val i i)
  map_add' := by intro X Y;ext i;exact map_add _ _ _
  map_smul' := by
    intro a X
    ext i
    exact (Algebra.ofId A (A ⧸ Ideal.span ({(2:A)} : Set A))).toLinearMap.map_smul a (X.val i i)

/-- The whole source sym image is exactly even diagonal, with no 2 inverse. -/
theorem sym_range_eq_ker : LinearMap.range (symMap A n) =
    LinearMap.ker (diagonalModTwo A n) := by
  apply le_antisymm
  · rintro _ ⟨X,rfl⟩
    change diagonalModTwo A n (symMap A n X)=0
    ext i
    change Ideal.Quotient.mk (Ideal.span ({(2:A)} : Set A)) (X i i+X i i)=0
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [Ideal.mem_span_singleton]
    exact ⟨X i i,by ring⟩
  · intro X hX
    have hzero : diagonalModTwo A n X=0 := hX
    have hd (i : Fin n) : (2:A) ∣ X.val i i := by
      have h : Ideal.Quotient.mk (Ideal.span ({(2:A)} : Set A)) (X.val i i)=0 := congrFun hzero i
      exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h)
    choose c hc using hd
    let U : Matrix (Fin n) (Fin n) A := fun i j => if i<j then X.val i j else if i=j then c i else 0
    refine ⟨U,Subtype.ext ?_⟩
    ext i j
    change U i j+U j i=X.val i j
    rcases lt_trichotomy i j with hij|rfl|hji
    · simp only [U,if_pos hij,if_neg (not_lt_of_ge hij.le),if_neg hij.ne.symm,add_zero]
    · simpa only [U,lt_self_iff_false,if_false,if_true] using (by rw [hc i];ring : c i+c i=X.val i i)
    · simp only [U,if_neg (not_lt_of_ge hji.le),if_neg hji.ne.symm,if_pos hji,zero_add]
      exact X.property.apply i j

/-- Every diagonal residue vector has a whole symmetric matrix lift. -/
theorem diagonalModTwo_surjective : Function.Surjective (diagonalModTwo A n) := by
  intro x
  choose a ha using fun i => Ideal.Quotient.mk_surjective (x i)
  refine ⟨⟨Matrix.diagonal a,Matrix.isSymm_diagonal a⟩,?_⟩
  ext i
  change Ideal.Quotient.mk (Ideal.span ({(2:A)} : Set A)) (Matrix.diagonal a i i)=x i
  rw [Matrix.diagonal_apply_eq]
  exact ha i

/-- The source cokernel is the literal (A/2A)^n,including empty index. -/
def symCokernelEquiv :
    (symmetricLattice A n ⧸ LinearMap.range (symMap A n)) ≃ₗ[A]
      (Fin n → A ⧸ Ideal.span ({(2:A)} : Set A)) :=
  (Submodule.quotEquivOfEq _ _ (sym_range_eq_ker A n)).trans
    ((diagonalModTwo A n).quotKerEquivOfSurjective (diagonalModTwo_surjective A n))

/-- Every whole matrix class keeps its diagonal coefficients. -/
theorem symCokernelEquiv_mk (X : symmetricLattice A n) :
    symCokernelEquiv A n (Submodule.Quotient.mk X) = diagonalModTwo A n X := by
  dsimp only [symCokernelEquiv,LinearEquiv.trans_apply]
  rw [Submodule.quotEquivOfEq_mk]
  exact (diagonalModTwo A n).quotKerEquivOfSurjective_apply_mk (diagonalModTwo_surjective A n) X
section DVR
variable {κ : Type*} [IsDomain A] [IsDiscreteValuationRing A] [CharZero A]
  [Field κ] [Fintype κ] [CharP κ 2] (D : DyadicBase A κ)

/-- The source symmetrization cokernel has length n*e, not a certificate. -/
theorem symCokernel_length :
    Module.length A (symmetricLattice A n ⧸ LinearMap.range (symMap A n)) =
      ((n * D.ramificationIndex : ℕ) : ℕ∞) := by
  have hI : Ideal.span ({(2:A)} : Set A) = IsLocalRing.maximalIdeal A ^ D.ramificationIndex := by
    rw [D.two_eq,Ideal.span_singleton_mul_left_unit D.twoUnit.isUnit,
      D.uniformizer_irreducible.maximalIdeal_eq,Ideal.span_singleton_pow]
  have he : Module.length A (A ⧸ Ideal.span ({(2:A)} : Set A)) =
      (D.ramificationIndex : ℕ∞) := by
    rw [hI]
    exact IsDiscreteValuationRing.length_quotient_pow_maximalIdeal (R:=A) D.ramificationIndex
  rw [(symCokernelEquiv A n).length_eq,Module.length_pi_of_fintype]
  simp only [he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul]
end DVR

end LocalDensityMass.VolumeMatrices
