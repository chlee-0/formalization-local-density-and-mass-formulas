import LocalDensityMass.Invariants.PrincipalMinorExpansion
import LocalDensityMass.Invariants.PrincipalMinorEvenDeterminant
import LocalDensityMass.Invariants.PrincipalMinorEvenUnitSquare

/-! Zeroed-Gram witnesses giving the even unimodular setup of Lemma 7.2. -/

noncomputable section
namespace LocalDensityMass.PrincipalMinor

variable {R : Type*} [CommRing R] [IsLocalRing R]

private theorem zeroDiagonal_entry {n : ℕ} (M : Matrix (Fin n) (Fin n) R)
    (i j k : Fin n) :
    zeroDiagonal M i j k = if j = i ∧ k = i then 0 else M j k := by
  by_cases hj : j = i <;> by_cases hk : k = i <;>
    simp [zeroDiagonal, Matrix.updateRow_apply, Function.update_apply, hj, hk]

/-- Zeroing a diagonal entry preserves symmetry of the Gram. -/
theorem zeroDiagonal_isSymm {n : ℕ} (M : Matrix (Fin n) (Fin n) R)
    (hM : M.IsSymm) (i : Fin n) : (zeroDiagonal M i).IsSymm := by
  apply Matrix.IsSymm.ext
  intro j k
  by_cases hh : j = i ∧ k = i
  · have hh' : k = i ∧ j = i := ⟨hh.2, hh.1⟩
    simp only [zeroDiagonal_entry, if_pos hh, if_pos hh']
  · have hh' : ¬ (k = i ∧ j = i) := fun h => hh ⟨h.2, h.1⟩
    simpa only [zeroDiagonal_entry, if_neg hh, if_neg hh'] using hM.apply j k

/-- A nonunit head contributes a nonunit determinant error. Thus its removal
preserves unimodularity over the same local ring. -/
theorem isUnit_det_zeroDiagonal {n : ℕ} (M : Matrix (Fin (n+1)) (Fin (n+1)) R)
    (i : Fin (n+1)) (hdet : IsUnit M.det) (hi : ¬ IsUnit (M i i)) :
    IsUnit (zeroDiagonal M i).det := by
  have hrecover : addDiagonal (zeroDiagonal M i) i (M i i) = M := by
    ext j k
    by_cases hj : j = i <;> by_cases hk : k = i <;>
      simp [addDiagonal, zeroDiagonal, Matrix.updateRow_apply,
        hj, hk]
  have h := det_addDiagonal (zeroDiagonal M i) i (M i i)
  rw [hrecover] at h
  rw [h] at hdet
  exact (IsLocalRing.isUnit_or_isUnit_of_isUnit_add hdet).resolve_right
    (fun hu => hi (isUnit_of_mul_isUnit_left hu))

/-- The other way to preserve the determinant unit: the principal minor is a nonunit, even if the removed diagonal is a unit. -/
theorem isUnit_det_zeroHead_of_nonunit_minor {n : ℕ}
    (M : Matrix (Fin (n+1)) (Fin (n+1)) R) (hdet : IsUnit M.det)
    (hminor : ¬ IsUnit (M.submatrix Fin.succ Fin.succ).det) :
    IsUnit (zeroDiagonal M 0).det := by
  have h := det_sub_det_zeroHead M
  rw [sub_eq_iff_eq_add] at h
  rw [h] at hdet
  exact (IsLocalRing.isUnit_or_isUnit_of_isUnit_add hdet).resolve_left
    (fun hu => hminor (isUnit_of_mul_isUnit_right hu))

variable [IsDomain R] [CharZero R]

/-- The source k=1 witness on the zeroed matrix. Its odd trailing
minor lies in2R, so the head is allowed to be a unit (ν=0). -/
theorem exists_unit_square_mod_four_zeroHead
    (h₂ : ¬ IsUnit (2 : R)) {n : ℕ} (hn : Odd n)
    (M : Matrix (Fin (n+1)) (Fin (n+1)) R) (hM : M.IsSymm)
    (hdet : IsUnit M.det) (hdiag : ∀ i, i ≠ 0 → (2 : R) ∣ M i i) :
    ∃ u : Rˣ, (4 : R) ∣
      (-1 : R)^((n+1)/2) * (zeroDiagonal M 0).det - (u : R)^2 := by
  have hminor : (2 : R) ∣ (M.submatrix Fin.succ Fin.succ).det := by
    apply two_dvd_det_of_symmetric_odd _ hn
    · intro i j
      exact hM.apply j.succ i.succ
    · intro i
      exact hdiag i.succ (Fin.succ_ne_zero i)
  have hnonunit : ¬ IsUnit (M.submatrix Fin.succ Fin.succ).det := by
    intro hu
    obtain ⟨z, hz⟩ := hminor
    rw [hz] at hu
    exact h₂ (isUnit_of_mul_isUnit_left hu)
  apply exists_unit_square_mod_four_of_even_matrix h₂ _
    (zeroDiagonal_isSymm M hM 0) (isUnit_det_zeroHead_of_nonunit_minor M hdet hnonunit)
  intro i
  by_cases hi : i = 0
  · simp [zeroDiagonal_entry, hi]
  · simpa [zeroDiagonal_entry, hi] using hdiag i hi

/-- The source k=2 witness on its doubly zeroed matrix. Only the
second head must be a nonunit, as follows from ω>ν≥0. Size two is included. -/
theorem exists_unit_square_mod_four_zeroTwoHeads
    (h₂ : ¬ IsUnit (2 : R)) {n : ℕ} (hn : Odd (n+1))
    (M : Matrix (Fin (n+2)) (Fin (n+2)) R) (hM : M.IsSymm)
    (hdet : IsUnit M.det) (hone : ¬ IsUnit (M 1 1))
    (hdiag : ∀ i, i ≠ 0 → i ≠ 1 → (2 : R) ∣ M i i) :
    ∃ u : Rˣ, (4 : R) ∣ (-1 : R)^((n+2)/2) *
      (zeroDiagonal (zeroDiagonal M 0) 1).det - (u : R)^2 := by
  have hunit := isUnit_det_zeroDiagonal M 1 hdet hone
  have hdiag₁ : ∀ i, i ≠ 0 → (2 : R) ∣ zeroDiagonal M 1 i i := by
    intro i hi₀
    by_cases hi₁ : i = 1
    · simp [zeroDiagonal_entry, hi₁]
    · simpa [zeroDiagonal_entry, hi₁] using hdiag i hi₀ hi₁
  have hcomm : zeroDiagonal (zeroDiagonal M 1) 0 =
      zeroDiagonal (zeroDiagonal M 0) 1 := by
    ext j k
    by_cases h₀ : j = 0 ∧ k = 0 <;> by_cases h₁ : j = 1 ∧ k = 1 <;>
      simp [zeroDiagonal_entry, h₀, h₁]
  obtain ⟨u, hu⟩ := exists_unit_square_mod_four_zeroHead h₂ hn
    (zeroDiagonal M 1) (zeroDiagonal_isSymm M hM 1) hunit hdiag₁
  exact ⟨u, by simpa only [hcomm] using hu⟩

end LocalDensityMass.PrincipalMinor
