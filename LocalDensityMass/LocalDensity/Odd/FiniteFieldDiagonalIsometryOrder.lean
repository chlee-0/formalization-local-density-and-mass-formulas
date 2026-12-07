import LocalDensityMass.LocalDensity.Odd.FiniteFieldDiagonalIsometryFibres

/-! The closed finite orthogonal orders on the nondegenerate diagonal. -/

open scoped BigOperators Classical

namespace LocalDensity.Odd

variable {F : Type*} [Field F] [Fintype F]

private def orthogonalOrderFactors (q : ℤ) (r : ℕ) : ℤ :=
  ∏ j ∈ Finset.range r, (q ^ (2 * (j + 1)) - 1)

private def oddOrder (q : ℤ) (r : ℕ) : ℤ :=
  2 * q ^ (r * r) * orthogonalOrderFactors q r

private def evenOrder (q : ℤ) (r : ℕ) (sign : ℤ) : ℤ :=
  2 * q ^ (r * (r + 1)) * (q ^ (r + 1) - sign) * orthogonalOrderFactors q r

private theorem firstNormChar {n r : ℕ} (a : Fin (n + 1) → F) (ha : a 0 ≠ 0) :
    quadraticChar F ((-1) ^ r * (∏ i, a i) * a 0) =
      quadraticChar F ((-1) ^ r * (∏ i, Fin.tail a i)) := by
  have h :
      (-1 : F) ^ r * (∏ i, a i) * a 0 =
        ((-1) ^ r * (∏ i, Fin.tail a i)) * a 0 ^ 2 := by
    rw [Fin.prod_univ_succ]
    change (-1 : F) ^ r * (a 0 * (∏ i, Fin.tail a i)) * a 0 =
      ((-1) ^ r * (∏ i, Fin.tail a i)) * a 0 ^ 2
    ring
  calc
    _ = quadraticChar F ((-1) ^ r * (∏ i, Fin.tail a i)) *
          quadraticChar F (a 0 ^ 2) :=
      (congrArg (quadraticChar F) h).trans (map_mul _ _ _)
    _ = _ := by rw [quadraticChar_sq_one' ha, mul_one]

private theorem signedOrderPair (hF : ringChar F ≠ 2) (r : ℕ) :
    (∀ (a : Fin (2 * r + 1) → F), (∀ i, a i ≠ 0) →
      (Nat.card (DiagonalGramIsometries a) : ℤ) = oddOrder (Fintype.card F) r) ∧
    (∀ (a : Fin (2 * r + 2) → F), (∀ i, a i ≠ 0) →
      (Nat.card (DiagonalGramIsometries a) : ℤ) = evenOrder (Fintype.card F) r
        (quadraticChar F ((-1) ^ (r + 1) * (∏ i, a i)))) := by
  let q : ℤ := Fintype.card F
  have evenStep (s : ℕ)
      (hOdd : ∀ (a : Fin (2 * s + 1) → F), (∀ i, a i ≠ 0) →
        (Nat.card (DiagonalGramIsometries a) : ℤ) = oddOrder q s)
      (a : Fin (2 * s + 2) → F) (ha : ∀ i, a i ≠ 0) :
      (Nat.card (DiagonalGramIsometries a) : ℤ) =
        evenOrder q s (quadraticChar F ((-1) ^ (s + 1) * (∏ i, a i))) := by
    rw [card_diagonalGramIsometries_succ hF a (ha 0), Nat.cast_mul,
      diagonalNormCount_even hF s a ha, ite_eq_right (ha 0), hOdd (Fin.tail a) (fun i => ha i.succ)]
    have hpow : q ^ (2 * s + 1) = q ^ s * q ^ (s + 1) := by
      rw [← pow_add]
      congr 1
      omega
    change (q ^ (2 * s + 1) + _ * q ^ s * (-1)) * oddOrder q s = evenOrder q s _
    rw [oddOrder, evenOrder, hpow, Nat.mul_succ, pow_add]
    ring
  induction r with
  | zero =>
      have hOdd (a : Fin 1 → F) (ha : ∀ i, a i ≠ 0) :
          (Nat.card (DiagonalGramIsometries a) : ℤ) = oddOrder q 0 := by
        rw [card_diagonalGramIsometries_succ hF a (ha 0), Nat.cast_mul,
          diagonalNormCount_odd hF 0 a ha, card_diagonalGramIsometries_zero]
        simp [oddOrder, orthogonalOrderFactors, ← pow_two,
          quadraticChar_sq_one' (ha 0)]
      exact ⟨hOdd, evenStep 0 hOdd⟩
  | succ s ih =>
      have hOdd (a : Fin (2 * (s + 1) + 1) → F) (ha : ∀ i, a i ≠ 0) :
          (Nat.card (DiagonalGramIsometries a) : ℤ) = oddOrder q (s + 1) := by
        let b : Fin (2 * s + 2) → F := Fin.tail a
        let sign : ℤ := quadraticChar F ((-1) ^ (s + 1) * (∏ i, b i))
        have hsign : sign ^ 2 = 1 :=
          quadraticChar_sq_one
            (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
              (Finset.prod_ne_zero_iff.mpr (fun i _ => ha i.succ)))
        have htail :
            (Nat.card (DiagonalGramIsometries (Fin.tail a)) : ℤ) =
              evenOrder q s sign := ih.2 b (fun i => ha i.succ)
        rw [card_diagonalGramIsometries_succ hF a (ha 0), Nat.cast_mul,
          diagonalNormCount_odd hF (s + 1) a ha, firstNormChar a (ha 0), htail]
        change (q ^ (2 * (s + 1)) + sign * q ^ (s + 1)) * evenOrder q s sign =
          oddOrder q (s + 1)
        have hpow : q ^ (2 * (s + 1)) = (q ^ (s + 1)) ^ 2 := by
          rw [← pow_mul, Nat.mul_comm]
        have hpair :
            (q ^ (s + 1) + sign) * (q ^ (s + 1) - sign) =
              q ^ (2 * (s + 1)) - 1 := by
          calc
            _ = (q ^ (s + 1)) ^ 2 - sign ^ 2 := by ring
            _ = _ := by rw [← hpow, hsign]
        have hexp : (s + 1) * (s + 1) = s * (s + 1) + (s + 1) := by
          rw [Nat.add_mul, one_mul]
        calc
          _ = 2 * (q ^ (s * (s + 1)) * q ^ (s + 1)) *
                ((q ^ (s + 1) + sign) * (q ^ (s + 1) - sign)) *
                orthogonalOrderFactors q s := by
            rw [evenOrder, hpow]
            ring
          _ = _ := by
            rw [hpair, ← pow_add, ← hexp]
            simp only [oddOrder, orthogonalOrderFactors, Finset.prod_range_succ]
            ring
      exact ⟨hOdd, evenStep (s + 1) hOdd⟩

/-- The order of the diagonal orthogonal group in odd rank. -/
theorem card_diagonalGramIsometries_odd (hF : ringChar F ≠ 2) (r : ℕ)
    (a : Fin (2 * r + 1) → F) (ha : ∀ i, a i ≠ 0) :
    (Nat.card (DiagonalGramIsometries a) : ℤ) =
      2 * (Fintype.card F : ℤ) ^ (r * r) *
        ∏ j ∈ Finset.range r, ((Fintype.card F : ℤ) ^ (2 * (j + 1)) - 1) :=
  (signedOrderPair hF r).1 a ha

/-- The positive even-rank order with the sign of the diagonal determinant. -/
theorem card_diagonalGramIsometries_even (hF : ringChar F ≠ 2) (r : ℕ)
    (a : Fin (2 * r + 2) → F) (ha : ∀ i, a i ≠ 0) :
    (Nat.card (DiagonalGramIsometries a) : ℤ) =
      2 * (Fintype.card F : ℤ) ^ (r * (r + 1)) *
        ((Fintype.card F : ℤ) ^ (r + 1) -
          quadraticChar F ((-1) ^ (r + 1) * (∏ i, a i))) *
        ∏ j ∈ Finset.range r, ((Fintype.card F : ℤ) ^ (2 * (j + 1)) - 1) :=
  (signedOrderPair hF r).2 a ha

end LocalDensity.Odd
