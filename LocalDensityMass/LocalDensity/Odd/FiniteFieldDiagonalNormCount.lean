import LocalDensityMass.LocalDensity.Odd.FiniteFieldQuadraticCharacterSum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.SetTheory.Cardinal.Finite

/-! Counts of the diagonal norm fibres in Gan–Yu §6.2. -/

open scoped BigOperators Classical

namespace LocalDensity.Odd

variable {F : Type*} [Field F] [Fintype F]

/-- The diagonal quadratic norm for the supplied coefficient family. -/
def diagonalNorm {n : ℕ} (a x : Fin n → F) : F := ∑ i, a i * x i ^ 2

/-- The number of vectors with the specified diagonal norm. -/
noncomputable def diagonalNormCount {n : ℕ} (a : Fin n → F) (t : F) : ℕ :=
  Nat.card {x : Fin n → F // diagonalNorm a x = t}

omit [Fintype F] in
private theorem diagonalNorm_succ {n : ℕ} (a x : Fin (n + 1) → F) :
    diagonalNorm a x = a 0 * x 0 ^ 2 + diagonalNorm (Fin.tail a) (Fin.tail x) := by
  simp only [diagonalNorm, Fin.sum_univ_succ, Fin.tail]

theorem diagonalNormCount_zero (a : Fin 0 → F) (t : F) :
    diagonalNormCount a t = if t = 0 then 1 else 0 := by
  classical
  by_cases ht : t = 0
  · subst t
    simp [diagonalNormCount, diagonalNorm]
  · simp [diagonalNormCount, diagonalNorm, ht, Ne.symm ht]

/-- Split off the first coordinate of the norm fibre. -/
theorem diagonalNormCount_succ {n : ℕ} (a : Fin (n + 1) → F) (t : F) :
    diagonalNormCount a t =
      ∑ z : F, diagonalNormCount (Fin.tail a) (t - a 0 * z ^ 2) := by
  classical
  let e : {x : Fin (n + 1) → F // diagonalNorm a x = t} ≃
      Σ z : F, {y : Fin n → F // diagonalNorm (Fin.tail a) y = t - a 0 * z ^ 2} :=
    { toFun := fun x => ⟨x.val 0, Fin.tail x.val, by
        have h := x.property
        rw [diagonalNorm_succ] at h
        exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans h)⟩
      invFun := fun z => ⟨Fin.cons z.1 z.2.val, by
        rw [diagonalNorm_succ, Fin.cons_zero, Fin.tail_cons, z.2.property]
        ring⟩
      left_inv := fun x => Subtype.ext (Fin.cons_self_tail x.val)
      right_inv := by
        rintro ⟨z, y, hy⟩
        let w : Fin (n + 1) → F := Fin.cons z y
        have hhead : w 0 = z := @Fin.cons_zero n (fun _ => F) z y
        have htail : Fin.tail w = y := @Fin.tail_cons n (fun _ => F) z y
        have hp (x : Fin n → F) :
            (diagonalNorm (Fin.tail a) x = t - a 0 * (w 0) ^ 2) ↔
              (diagonalNorm (Fin.tail a) x = t - a 0 * z ^ 2) := by
          rw [hhead]
        exact Sigma.ext hhead ((Subtype.heq_iff_coe_eq hp).2 htail) }
  exact (Nat.card_congr e).trans Nat.card_sigma

private theorem card_weightedSquare (hF : ringChar F ≠ 2) {a : F} (ha : a ≠ 0) (t : F) :
    (Nat.card {z : F // a * z ^ 2 = t} : ℤ) = 1 + quadraticChar F (a * t) := by
  classical
  let e : {z : F // a * z ^ 2 = t} ≃ {z : F // z ^ 2 = t / a} :=
    Equiv.subtypeEquivRight fun z => by rw [eq_div_iff_mul_eq ha, mul_comm]
  have hs : (Nat.card {z : F // z ^ 2 = t / a} : ℤ) = quadraticChar F (t / a) + 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    simpa only [Set.toFinset_ofPred] using quadraticChar_card_sqrts hF (t / a)
  have hmul : (t / a) * a ^ 2 = a * t := by
    field_simp [ha]
  rw [Nat.card_congr e, hs, ← hmul, map_mul, quadraticChar_sq_one' ha, mul_one, add_comm]

private theorem sum_zero_target (hF : ringChar F ≠ 2) {a : F} (ha : a ≠ 0) (t : F) :
    (∑ z : F, if t - a * z ^ 2 = 0 then (Fintype.card F : ℤ) - 1 else -1) =
      (Fintype.card F : ℤ) * quadraticChar F (a * t) := by
  classical
  let q : ℤ := Fintype.card F
  calc
    _ = ∑ z : F, (q * (if a * z ^ 2 = t then 1 else 0) - 1) := by
      apply Finset.sum_congr rfl
      intro z _
      by_cases h : a * z ^ 2 = t
      · simp [h, q]
      · have h' : t - a * z ^ 2 ≠ 0 := fun hz => h (sub_eq_zero.mp hz).symm
        simp [h, h']
    _ = q * (Nat.card {z : F // a * z ^ 2 = t} : ℤ) - q := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole,
        Nat.card_eq_fintype_card, Fintype.card_subtype]
      simp [q]
    _ = _ := by
      rw [card_weightedSquare hF ha]
      dsimp [q]
      ring

private noncomputable def oddProfile (r : ℕ) (a : Fin (2 * r + 1) → F) (t : F) : ℤ :=
  (Fintype.card F : ℤ) ^ (2 * r) +
    quadraticChar F ((-1) ^ r * (∏ i, a i) * t) * (Fintype.card F : ℤ) ^ r

private noncomputable def evenProfile (r : ℕ) (a : Fin (2 * r + 2) → F) (t : F) : ℤ :=
  (Fintype.card F : ℤ) ^ (2 * r + 1) +
    quadraticChar F ((-1) ^ (r + 1) * (∏ i, a i)) * (Fintype.card F : ℤ) ^ r *
      (if t = 0 then (Fintype.card F : ℤ) - 1 else -1)

private theorem oddProfile_zero (hF : ringChar F ≠ 2) (a : Fin (2 * 0 + 1) → F)
    (ha : ∀ i, a i ≠ 0) (t : F) :
    (diagonalNormCount a t : ℤ) = oddProfile 0 a t := by
  classical
  rw [diagonalNormCount_succ, Nat.cast_sum]
  simp only [diagonalNormCount_zero, sub_eq_zero, eq_comm (a := t), Nat.cast_ite,
    Nat.cast_one, Nat.cast_zero, Finset.sum_boole]
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, card_weightedSquare hF (ha 0)]
  simp [oddProfile]

private theorem evenProfile_of_odd (hF : ringChar F ≠ 2) (r : ℕ)
    (ih : ∀ (a : Fin (2 * r + 1) → F), (∀ i, a i ≠ 0) → ∀ t,
      (diagonalNormCount a t : ℤ) = oddProfile r a t)
    (a : Fin (2 * r + 2) → F) (ha : ∀ i, a i ≠ 0) (t : F) :
    (diagonalNormCount a t : ℤ) = evenProfile r a t := by
  classical
  let q : ℤ := Fintype.card F
  let c : F := (-1) ^ r * ∏ i, Fin.tail a i
  rw [diagonalNormCount_succ, Nat.cast_sum]
  simp_rw [ih (Fin.tail a) (fun i => ha i.succ)]
  change (∑ z : F, (q ^ (2 * r) + quadraticChar F (c * (t - a 0 * z ^ 2)) * q ^ r)) = _
  calc
    _ = q * q ^ (2 * r) + quadraticChar F c *
        (∑ z : F, quadraticChar F (t - a 0 * z ^ 2)) * q ^ r := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Finset.sum_mul, Finset.mul_sum, map_mul, q]
    _ = _ := by
      rw [sum_quadraticChar_sub_mul_sq hF (ha 0)]
      have hc : c * (-a 0) = (-1) ^ (r + 1) * ∏ i, a i := by
        rw [Fin.prod_univ_succ, pow_succ]
        dsimp [c, Fin.tail]
        ring
      have hχ : quadraticChar F (c * (-a 0)) =
          quadraticChar F c * quadraticChar F (-a 0) := map_mul _ _ _
      rw [evenProfile, ← hc, hχ]
      dsimp [q]
      rw [pow_succ (Fintype.card F : ℤ) (2 * r)]
      ring

private theorem oddProfile_of_even (hF : ringChar F ≠ 2) (r : ℕ)
    (ih : ∀ (a : Fin (2 * r + 2) → F), (∀ i, a i ≠ 0) → ∀ t,
      (diagonalNormCount a t : ℤ) = evenProfile r a t)
    (a : Fin (2 * (r + 1) + 1) → F) (ha : ∀ i, a i ≠ 0) (t : F) :
    (diagonalNormCount a t : ℤ) = oddProfile (r + 1) a t := by
  classical
  let q : ℤ := Fintype.card F
  let c : F := (-1) ^ (r + 1) * ∏ i, Fin.tail a i
  rw [diagonalNormCount_succ, Nat.cast_sum]
  simp_rw [ih (Fin.tail a) (fun i => ha i.succ)]
  change (∑ z : F, (q ^ (2 * r + 1) + quadraticChar F c * q ^ r *
      (if t - a 0 * z ^ 2 = 0 then q - 1 else -1))) = _
  calc
    _ = q * q ^ (2 * r + 1) + quadraticChar F c * q ^ r *
        (∑ z : F, if t - a 0 * z ^ 2 = 0 then q - 1 else -1) := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Finset.mul_sum, q]
    _ = _ := by
      rw [sum_zero_target hF (ha 0)]
      have hc : c * (a 0 * t) = (-1) ^ (r + 1) * (∏ i, a i) * t := by
        rw [Fin.prod_univ_succ]
        dsimp [c, Fin.tail]
        ring
      have hχ : quadraticChar F (c * (a 0 * t)) =
          quadraticChar F c * quadraticChar F (a 0 * t) := map_mul _ _ _
      rw [oddProfile, ← hc, hχ]
      dsimp [q]
      simp only [Nat.mul_succ, pow_succ]
      ring

private theorem normProfiles (hF : ringChar F ≠ 2) (r : ℕ) :
    (∀ (a : Fin (2 * r + 1) → F), (∀ i, a i ≠ 0) → ∀ t,
      (diagonalNormCount a t : ℤ) = oddProfile r a t) ∧
    (∀ (a : Fin (2 * r + 2) → F), (∀ i, a i ≠ 0) → ∀ t,
      (diagonalNormCount a t : ℤ) = evenProfile r a t) := by
  induction r with
  | zero =>
    exact ⟨oddProfile_zero hF, evenProfile_of_odd hF 0 (oddProfile_zero hF)⟩
  | succ r ih =>
    have ho := oddProfile_of_even hF r ih.2
    exact ⟨ho, evenProfile_of_odd hF (r + 1) ho⟩

/-- Every target in odd rank, with the sign of the diagonal determinant. -/
theorem diagonalNormCount_odd (hF : ringChar F ≠ 2) (r : ℕ)
    (a : Fin (2 * r + 1) → F) (ha : ∀ i, a i ≠ 0) (t : F) :
    (diagonalNormCount a t : ℤ) = (Fintype.card F : ℤ) ^ (2 * r) +
      quadraticChar F ((-1) ^ r * (∏ i, a i) * t) * (Fintype.card F : ℤ) ^ r :=
  (normProfiles hF r).1 a ha t

/-- Every target in positive even rank, including the extra zero-norm contribution. -/
theorem diagonalNormCount_even (hF : ringChar F ≠ 2) (r : ℕ)
    (a : Fin (2 * r + 2) → F) (ha : ∀ i, a i ≠ 0) (t : F) :
    (diagonalNormCount a t : ℤ) = (Fintype.card F : ℤ) ^ (2 * r + 1) +
      quadraticChar F ((-1) ^ (r + 1) * (∏ i, a i)) * (Fintype.card F : ℤ) ^ r *
        (if t = 0 then (Fintype.card F : ℤ) - 1 else -1) :=
  (normProfiles hF r).2 a ha t

end LocalDensity.Odd
