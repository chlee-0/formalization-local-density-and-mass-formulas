import Mathlib.GroupTheory.GroupAction.Ring
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Coordinate tensor powers over every commutative receiving ring. Products
of matrix entries supply the entire action, including degree zero and
empty base index. No factorial inverse or exterior-algebra import is used. -/
noncomputable section
open Module
open scoped BigOperators
universe u
namespace LocalDensityMass.FiniteTensorMatrix
variable {R : Type u} [CommRing R] {n d : ℕ}
abbrev Index (n d : ℕ) := Fin d → Fin n

/-- Literal entries of the degree-d coordinate tensor action. -/
def power (d : ℕ) (M : Matrix (Fin n) (Fin n) R) : Matrix (Index n d) (Index n d) R :=
  fun i j => ∏ a, M (i a) (j a)

@[simp] theorem power_one (d : ℕ) : power d (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  classical
  ext i j
  by_cases h : i = j
  · subst j
    simp [power]
  · obtain ⟨a,ha⟩ := Function.ne_iff.mp h
    rw [Matrix.one_apply_ne h]
    apply Finset.prod_eq_zero (Finset.mem_univ a)
    simp [Matrix.one_apply_ne ha]

theorem power_mul (d : ℕ) (M N : Matrix (Fin n) (Fin n) R) :
    power d (M*N) = power d M * power d N := by
  classical
  ext i j
  simp only [power,Matrix.mul_apply]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro x _
  exact Finset.prod_mul_distrib

/-- The literal degree-zero action is one on its singleton index, even when n=0. -/
@[simp] theorem power_zero (M : Matrix (Fin n) (Fin n) R) (i j : Index n 0) : power 0 M i j = 1 := by
  simp [power]

/-- Entire coefficient square under every receiving-ring homomorphism. -/
theorem power_map {S : Type u} [CommRing S] (f : R →+* S) (M : Matrix (Fin n) (Fin n) R) :
    power d (M.map f) = (power d M).map f := by
  ext i j
  simp [power]

/-- Pure-tensor coordinates from a tuple of vectors. -/
def pure (v : Fin d → Fin n → R) : Index n d → R := fun i => ∏ a, v a (i a)

/-- The whole coordinate tensor action agrees with the product of the vector actions on every pure tuple. No field or reducedness premise. -/
theorem power_mulVec_pure (M : Matrix (Fin n) (Fin n) R) (v : Fin d → Fin n → R) :
    (power d M).mulVec (pure v) = pure (fun a => M.mulVec (v a)) := by
  classical
  funext i
  simp only [Matrix.mulVec, dotProduct, power, pure]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro x _
  exact Finset.prod_mul_distrib.symm

/-- Every coordinate basis vector is a pure tensor, including degree zero. -/
theorem pure_single (j : Index n d) : pure (fun a => Pi.single (j a) (1 : R)) = Pi.single j 1 := by
  classical
  funext i
  by_cases h : i = j
  · subst i
    simp [pure]
  · obtain ⟨a,ha⟩ := Function.ne_iff.mp h
    rw [Pi.single_eq_of_ne h]
    exact Finset.prod_eq_zero (Finset.mem_univ a) (Pi.single_eq_of_ne ha 1)

/-- The alternating tensor of a tuple of basis vectors. Signs are
integral units. No inverse factorial is used, including characteristic two. -/
def alternating (j : Index n d) : Index n d → R :=
  ∑ σ : Equiv.Perm (Fin d), Equiv.Perm.sign σ • pure (fun a => Pi.single (j (σ a)) 1)

/-- ALL coordinates of the translated alternating tensor are literal minors. -/
theorem power_mulVec_alternating (M : Matrix (Fin n) (Fin n) R) (j : Index n d) (i : Index n d) :
    (power d M).mulVec (alternating j) i = (M.submatrix i j).det := by
  classical
  rw [alternating,Matrix.mulVec_sum]
  simp only [Finset.sum_apply,Matrix.mulVec_smul,power_mulVec_pure,Pi.smul_apply,pure]
  rw [← Matrix.det_transpose,Matrix.det_apply]
  apply Finset.sum_congr rfl
  intro σ _
  congr 1
  apply Finset.prod_congr rfl
  intro a _
  exact congrFun (Matrix.mulVec_single_one M (j (σ a))) (i a)

/-- Alternating coordinates themselves are the corresponding identity minors. -/
theorem alternating_identity (j i : Index n d) :
    alternating (R := R) j i = ((1 : Matrix (Fin n) (Fin n) R).submatrix i j).det := by
  simpa only [power_one,Matrix.one_mulVec] using power_mulVec_alternating (1 : Matrix (Fin n) (Fin n) R) j i

/-- Alternating generators commute with every receiving-ring map. -/
theorem alternating_map {S : Type u} [CommRing S] (f : R →+* S) (j i : Index n d) :
    f (alternating (R := R) j i) = alternating (R := S) j i := by
  classical
  rw [alternating_identity,alternating_identity,RingHom.map_det]
  congr 1
  ext a b
  simp [Matrix.submatrix_apply,Matrix.one_apply]

@[simp] theorem alternating_zero (j i : Index n 0) : alternating (R := R) j i = 1 := by
  rw [alternating_identity]
  simp

/-- An injective tuple gives a primitive alternating generator: its retained
ordered coordinate is exactly one over every commutative receiving ring. -/
theorem alternating_self (j : Index n d) (hj : Function.Injective j) : alternating (R := R) j j = 1 := by
  have h := power_mulVec_alternating (1 : Matrix (Fin n) (Fin n) R) j j
  rw [power_one,Matrix.one_mulVec] at h
  rw [h]
  have he : (1 : Matrix (Fin n) (Fin n) R).submatrix j j = 1 := by
    ext a b
    simp [Matrix.submatrix_apply,Matrix.one_apply,hj.eq_iff]
  rw [he,Matrix.det_one]

/-- Any alternating-line scalar is the retained determinant minor. -/
theorem alternating_scalar_eq_det (M : Matrix (Fin n) (Fin n) R) (j : Index n d)
    (hj : Function.Injective j) (c : R)
    (hc : (power d M).mulVec (alternating j) = c • alternating j) :
    c = (M.submatrix j j).det := by
  have h := congrFun hc j
  rw [power_mulVec_alternating,Pi.smul_apply,alternating_self j hj,smul_eq_mul,mul_one] at h
  exact h.symm

/-- Inverse action and the primitive ordered coordinate force a line
scalar to be a UNIT over every ring, not merely nonzero over fields. -/
theorem alternating_scalar_isUnit (M N : Matrix (Fin n) (Fin n) R) (hNM : N*M=1)
    (j : Index n d) (hj : Function.Injective j) (c : R)
    (hc : (power d M).mulVec (alternating j) = c • alternating j) : IsUnit c := by
  have h := congrArg (fun v : Index n d → R => (power d N).mulVec v j) hc
  change (power d N).mulVec ((power d M).mulVec (alternating j)) j =
    (power d N).mulVec (c • alternating j) j at h
  rw [Matrix.mulVec_mulVec,← power_mul,hNM,power_one,Matrix.one_mulVec,
    alternating_self j hj,Matrix.mulVec_smul,Pi.smul_apply,smul_eq_mul] at h
  exact isUnit_iff_exists_inv.mpr ⟨(power d N).mulVec (alternating j) j,h.symm⟩

/-- Canonical finite numbering retains every tuple coordinate. -/
abbrev number (n d : ℕ) : Index n d ≃ Fin (Fintype.card (Index n d)) := Fintype.equivFin _
def numbered (d : ℕ) (M : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin (Fintype.card (Index n d))) (Fin (Fintype.card (Index n d))) R :=
  Matrix.reindex (number n d) (number n d) (power d M)

@[simp] theorem numbered_one (d : ℕ) : numbered d (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  rw [numbered,power_one]
  ext i j
  simp [Matrix.reindex_apply,Matrix.one_apply]

theorem numbered_mul (d : ℕ) (M N : Matrix (Fin n) (Fin n) R) :
    numbered d (M*N) = numbered d M * numbered d N := by
  rw [numbered,power_mul]
  exact (Matrix.submatrix_mul_equiv (power d M) (power d N)
    (number n d).symm (number n d).symm (number n d).symm).symm

theorem numbered_map {S : Type u} [CommRing S] (f : R →+* S) (M : Matrix (Fin n) (Fin n) R) :
    numbered d (M.map f) = (numbered d M).map f := by
  ext i j
  exact congrArg (fun A : Matrix (Index n d) (Index n d) S => A ((number n d).symm i) ((number n d).symm j))
    (power_map f M)
/-- Numbered alternating coordinates retain exactly the same primitive tensor. -/
def numberedAlternating (j : Index n d) : Fin (Fintype.card (Index n d)) → R :=
  alternating j ∘ (number n d).symm

theorem numbered_mulVec_alternating (M : Matrix (Fin n) (Fin n) R) (j i : Index n d) :
    (numbered d M).mulVec (numberedAlternating j) (number n d i) = (M.submatrix i j).det := by
  have h := congrFun (Matrix.submatrix_mulVec_equiv (power d M) (numberedAlternating (R := R) j)
    (number n d).symm (number n d).symm) (number n d i)
  simpa [numbered,numberedAlternating,Function.comp_def,power_mulVec_alternating] using h

@[simp] theorem numberedAlternating_self (j : Index n d) (hj : Function.Injective j) :
    numberedAlternating (R := R) j (number n d j) = 1 := by
  simpa [numberedAlternating] using alternating_self (R := R) j hj
/-- The exact same base alternating vector has the whole receiving scalar square. -/
theorem numberedAlternating_map {S : Type u} [CommRing S] (f : R →+* S) (j : Index n d)
    (i : Fin (Fintype.card (Index n d))) :
    f (numberedAlternating (R := R) j i) = numberedAlternating (R := S) j i :=
  alternating_map f j ((number n d).symm i)
end LocalDensityMass.FiniteTensorMatrix
