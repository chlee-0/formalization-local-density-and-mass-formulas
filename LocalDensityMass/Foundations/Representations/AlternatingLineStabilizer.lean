import LocalDensityMass.Foundations.FlatDescent.FiniteTensorMatrices
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Whole alternating-line stabilizers over arbitrary commutative rings.
Primitive minors and a unit determinant recover every off-subspace entry;
no field-point, reducedness or factorial-inversion argument is used. -/
noncomputable section
open scoped BigOperators
open scoped Matrix
universe u
namespace LocalDensityMass.FiniteTensorMatrix
variable {R : Type u} [CommRing R] {n d : ℕ}

/-- The literal scalar coordinate subspace supported on the chosen tuple. -/
def coordinateSpace (j : Index n d) : Submodule R (Fin n → R) where
  carrier := {x | ∀ r, r ∉ Set.range j → x r = 0}
  zero_mem' := by simp
  add_mem' := by intro x y hx hy r hr; simp [hx r hr,hy r hr]
  smul_mem' := by intro c x hx r hr; simp [hx r hr]

/-- Whole-subspace preservation is equivalent to all outside column
entries vanishing, over every receiving ring. -/
theorem coordinateSpace_stable_iff (M : Matrix (Fin n) (Fin n) R) (j : Index n d) :
    (∀ x ∈ coordinateSpace (R := R) j, M.mulVec x ∈ coordinateSpace j) ↔
    ∀ r, r ∉ Set.range j → ∀ a, M r (j a) = 0 := by
  classical
  constructor
  · intro h r hr a
    have hx : Pi.single (j a) (1 : R) ∈ coordinateSpace j := by
      intro s hs
      exact Pi.single_eq_of_ne (fun he => hs ⟨a,he.symm⟩) 1
    simpa only [Matrix.mulVec_single_one,Matrix.col_apply] using h _ hx r hr
  · intro h x hx r hr
    change ∑ s, M r s * x s = 0
    apply Finset.sum_eq_zero
    intro s _
    by_cases hs : s ∈ Set.range j
    · obtain ⟨a,rfl⟩ := hs
      rw [h r hr a,zero_mul]
    · rw [hx s hs,mul_zero]

/-- An outside row in any identity minor is zero. -/
theorem alternating_update_outside (j : Index n d) (r : Fin n) (hr : r ∉ Set.range j) (a : Fin d) :
    alternating (R := R) j (Function.update j a r) = 0 := by
  rw [alternating_identity]
  apply Matrix.det_eq_zero_of_row_eq_zero a
  intro b
  have hn : r ≠ j b := fun he => hr ⟨b,he.symm⟩
  rw [Matrix.submatrix_apply,Function.update_self]
  exact Matrix.one_apply_ne hn

/-- Vanishing of all row-replacement determinants detects the entire row when
the retained determinant is a unit, with no domain hypothesis. -/
theorem row_zero_of_update_minors (B : Matrix (Fin d) (Fin d) R) (hB : IsUnit B.det)
    (v : Fin d → R) (hv : ∀ a, (B.updateRow a v).det = 0) : v = 0 := by
  classical
  let c := Matrix.vecMul v B⁻¹
  have hc : (∑ a, c a • B a) = v := by
    rw [← Matrix.vecMul_eq_sum]
    change Matrix.vecMul (Matrix.vecMul v B⁻¹) B = v
    rw [Matrix.vecMul_vecMul,Matrix.nonsing_inv_mul B hB,Matrix.vecMul_one]
  have hz : c = 0 := by
    funext a
    have h := Matrix.det_updateRow_sum B a c
    rw [hc,hv a] at h
    exact hB.mul_left_eq_zero.mp h.symm
  rw [hz] at hc
  simpa using hc.symm

/-- A genuine invertible action preserving the primitive alternating line
preserves every column of the whole coordinate subspace. -/
theorem outside_entries_of_alternating_line (M N : Matrix (Fin n) (Fin n) R)
    (hNM : N*M=1) (j : Index n d) (hj : Function.Injective j) (c : R)
    (hc : (power d M).mulVec (alternating j) = c • alternating j) :
    ∀ r, r ∉ Set.range j → ∀ a, M r (j a) = 0 := by
  classical
  have hB : IsUnit (M.submatrix j j).det := by
    rw [← alternating_scalar_eq_det M j hj c hc]
    exact alternating_scalar_isUnit M N hNM j hj c hc
  intro r hr
  have hv : (fun b => M r (j b)) = 0 := by
    apply row_zero_of_update_minors (M.submatrix j j) hB
    intro a
    have h := congrFun hc (Function.update j a r)
    rw [power_mulVec_alternating,Pi.smul_apply,alternating_update_outside j r hr a,
      smul_zero] at h
    have he : (M.submatrix j j).updateRow a (fun b => M r (j b)) =
        M.submatrix (Function.update j a r) j := by
      ext b e
      by_cases hb : b = a
      · subst b
        exact (congrFun (Function.update_self a (fun b : Fin d => M r (j b)) (M.submatrix j j)) e).trans
          (congrArg (fun t : Fin n => M t (j e)) (Function.update_self a r j)).symm
      · exact (congrFun (Function.update_of_ne hb (fun b : Fin d => M r (j b)) (M.submatrix j j)) e).trans
          (congrArg (fun t : Fin n => M t (j e)) (Function.update_of_ne hb r j)).symm
    rw [he]
    exact h
  intro a
  exact congrFun hv a

/-- Whole column containment factors every translated minor through the same
retained square block, without dividing by any determinant. -/
theorem minor_factor_of_outside_entries (M : Matrix (Fin n) (Fin n) R)
    (j : Index n d) (hj : Function.Injective j)
    (hM : ∀ r, r ∉ Set.range j → ∀ a, M r (j a) = 0) (i : Index n d) :
    (M.submatrix i j).det =
      ((1 : Matrix (Fin n) (Fin n) R).submatrix i j).det * (M.submatrix j j).det := by
  classical
  rw [← Matrix.det_mul]
  congr 1
  ext a b
  change M (i a) (j b) = ∑ t, (1 : Matrix (Fin n) (Fin n) R) (i a) (j t) * M (j t) (j b)
  by_cases hi : i a ∈ Set.range j
  · obtain ⟨t,ht⟩ := hi
    rw [← ht]
    simp [Matrix.one_apply,hj.eq_iff]
  · rw [hM (i a) hi b]
    symm
    apply Finset.sum_eq_zero
    intro t _
    rw [Matrix.one_apply_ne (fun he => hi ⟨t,he.symm⟩),zero_mul]

/-- Subspace preservation gives the literal determinant action on its ordered
alternating generator, in every characteristic and degree zero. -/
theorem alternating_line_of_outside_entries (M : Matrix (Fin n) (Fin n) R)
    (j : Index n d) (hj : Function.Injective j)
    (hM : ∀ r, r ∉ Set.range j → ∀ a, M r (j a) = 0) :
    (power d M).mulVec (alternating j) = (M.submatrix j j).det • alternating j := by
  funext i
  rw [power_mulVec_alternating,Pi.smul_apply,alternating_identity,smul_eq_mul,
    minor_factor_of_outside_entries M j hj hM,mul_comm]

/-- The whole alternating-line stabilizer is exactly the whole scalar-subspace
stabilizer for inverse arrays over arbitrary commutative rings. -/
theorem alternating_line_iff_coordinateSpace (M N : Matrix (Fin n) (Fin n) R)
    (hNM : N*M=1) (j : Index n d) (hj : Function.Injective j) :
    (∃ c : R, (power d M).mulVec (alternating j) = c • alternating j) ↔
    ∀ x ∈ coordinateSpace (R := R) j, M.mulVec x ∈ coordinateSpace j := by
  rw [coordinateSpace_stable_iff]
  constructor
  · rintro ⟨c,hc⟩
    exact outside_entries_of_alternating_line M N hNM j hj c hc
  · intro h
    exact ⟨_,alternating_line_of_outside_entries M j hj h⟩

/-- Tensor change of basis transports the same line equation in both
 directions. The two inverse matrices are whole arrays. -/
theorem transported_line_iff (M P Q : Matrix (Fin n) (Fin n) R)
    (hPQ : P*Q=1) (hQP : Q*P=1) (v : Index n d → R) :
    (∃ c : R, (power d M).mulVec ((power d P).mulVec v) =
      c • (power d P).mulVec v) ↔
    ∃ c : R, (power d (Q*M*P)).mulVec v = c • v := by
  have he : (power d (Q*M*P)).mulVec v =
      (power d Q).mulVec ((power d M).mulVec ((power d P).mulVec v)) := by
    rw [power_mul,power_mul,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,Matrix.mul_assoc]
  constructor
  · rintro ⟨c,hc⟩
    refine ⟨c,?_⟩
    rw [he,hc,Matrix.mulVec_smul,Matrix.mulVec_mulVec,← power_mul,hQP,power_one,
      Matrix.one_mulVec]
  · rintro ⟨c,hc⟩
    refine ⟨c,?_⟩
    have h := congrArg (fun z => (power d P).mulVec z) hc
    change (power d P).mulVec ((power d (Q*M*P)).mulVec v) =
      (power d P).mulVec (c • v) at h
    rw [he,Matrix.mulVec_mulVec,← power_mul,hPQ,power_one,Matrix.one_mulVec,
      Matrix.mulVec_smul] at h
    exact h

/-- Canonical numbering preserves the entire line equation for every vector,
not only an individual determinant coordinate. -/
theorem numbered_line_iff (M : Matrix (Fin n) (Fin n) R) (v : Index n d → R) :
    (∃ c : R, (numbered d M).mulVec (v ∘ (number n d).symm) =
      c • (v ∘ (number n d).symm)) ↔
    ∃ c : R, (power d M).mulVec v = c • v := by
  have he : (numbered d M).mulVec (v ∘ (number n d).symm) =
      ((power d M).mulVec v) ∘ (number n d).symm := by
    simpa [numbered,Function.comp_def] using
      Matrix.submatrix_mulVec_equiv (power d M) (v ∘ (number n d).symm)
        (number n d).symm (number n d).symm
  simp only [he]
  constructor
  · rintro ⟨c,hc⟩
    refine ⟨c,?_⟩
    funext i
    simpa only [Function.comp_apply,Equiv.symm_apply_apply,Pi.smul_apply] using congrFun hc (number n d i)
  · rintro ⟨c,hc⟩
    exact ⟨c,by rw [hc]; rfl⟩

end LocalDensityMass.FiniteTensorMatrix
