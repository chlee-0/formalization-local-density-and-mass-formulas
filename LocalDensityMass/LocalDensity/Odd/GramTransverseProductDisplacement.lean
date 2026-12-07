import LocalDensityMass.LocalDensity.Odd.GramTransverseProductDeterminant

/-! The strict lower derivative block after an upper triangular displacement
in the odd Gram tube. -/

noncomputable section

open scoped Matrix.Norms.Elementwise BigOperators

namespace LocalDensity.Odd.GramTransverseCoordinates

variable {K : Type*} [NontriviallyNormedField K] {n : ℕ}

local notation "M" => Matrix (Fin n) (Fin n) K
local notation "L" => Lower n → K
local notation "V" => Upper n → K

private abbrev lowerColumnOrder : LinearOrder (Lower n) :=
  LinearOrder.lift' (fun p : Lower n => toLex (p.val.2, p.val.1))
    (fun _ _ h => Subtype.ext (Prod.ext
      (congrArg (fun x => (ofLex x).2) h) (congrArg (fun x => (ofLex x).1) h)))

private theorem lowerDerivative_entry (U : M) (D : L →L[K] M)
    (hU : ∀ i j, j < i → U i j = 0) (hD : ∀ v (p : Lower n), D v p.val.1 p.val.2 = v p)
    (p q : Lower n) :
    gramTubeLowerDerivativeMatrix U D p q = if p.val.1 = q.val.1 then U q.val.2 p.val.2 else 0 := by
  rw [gramTubeLowerDerivativeMatrix, Matrix.mul_apply]
  have hz (b : Fin n) (hb : (p.val.1, b) ≠ q.val) :
      D (Pi.single q 1) p.val.1 b * U b p.val.2 = 0 := by
    by_cases h : b ≤ p.val.2
    · let k : Lower n := ⟨(p.val.1, b), h.trans_lt p.property⟩
      have hne : k ≠ q := fun he => hb (congrArg Subtype.val he)
      change D (Pi.single q 1) k.val.1 k.val.2 * _ = 0
      rw [hD, Pi.single_eq_of_ne hne, zero_mul]
    · rw [hU _ _ (lt_of_not_ge h), mul_zero]
  by_cases hr : p.val.1 = q.val.1
  · rw [if_pos hr, Finset.sum_eq_single q.val.2]
    · have hk : q.val.2 < p.val.1 := by rw [hr]; exact q.property
      let k : Lower n := ⟨(p.val.1, q.val.2), hk⟩
      have he : k = q := Subtype.ext (Prod.ext hr rfl)
      change D (Pi.single q 1) k.val.1 k.val.2 * _ = _
      rw [hD, he, Pi.single_eq_same, one_mul]
    · intro b _ hb
      exact hz b (fun h => hb (congrArg Prod.snd h))
    · simp
  · rw [if_neg hr]
    apply Finset.sum_eq_zero
    intro b _
    apply hz
    intro h
    have hf := congrArg Prod.fst h
    exact hr hf

private theorem lowerDerivative_zero_above (U : M) (D : L →L[K] M)
    (hU : ∀ i j, j < i → U i j = 0) (hD : ∀ v (p : Lower n), D v p.val.1 p.val.2 = v p)
    (p q : Lower n) (h : toLex (p.val.2, p.val.1) < toLex (q.val.2, q.val.1)) :
    gramTubeLowerDerivativeMatrix U D p q = 0 := by
  rw [Prod.Lex.toLex_lt_toLex] at h
  rw [lowerDerivative_entry U D hU hD]
  by_cases hr : p.val.1 = q.val.1
  · rw [if_pos hr]
    rcases h with h | ⟨_, h⟩
    · exact hU _ _ h
    · exact False.elim ((ne_of_lt h) hr)
  · rw [if_neg hr]

/-- Right multiplication by an upper triangular matrix contributes one
diagonal factor for each strictly lower entry. -/
theorem gramTubeLowerDerivativeMatrix_det (U : M) (D : L →L[K] M)
    (hU : ∀ i j, j < i → U i j = 0) (hD : ∀ v (p : Lower n), D v p.val.1 p.val.2 = v p) :
    (gramTubeLowerDerivativeMatrix U D).det = ∏ p : Lower n, U p.val.2 p.val.2 := by
  let : LinearOrder (Lower n) := lowerColumnOrder
  rw [Matrix.det_of_isLowerTriangular _ (fun p q h => lowerDerivative_zero_above U D hU hD p q h)]
  exact Finset.prod_congr rfl fun p _ => by rw [lowerDerivative_entry U D hU hD, if_pos rfl]

/-- At the identity isometry, the Gram-tube product derivative has the same
modulus throughout the integral transverse coordinate ball. -/
theorem gramTubeProductDerivativeMatrix_norm_det (π : K) (hπ : π ≠ 0)
    (hna : IsNonarchimedean (norm : K → ℝ)) (hπnorm : ‖π‖ < 1)
    (hTwo : ‖(2 : K)‖ = 1) (s : Fin n → ℕ) (u : Fin n → Kˣ)
    (hu : ∀ a, ‖(u a : K)‖ = 1) (j : ℕ) (hs : ∀ a, s a < j) (z : V)
    (hz : ∀ q, ‖z q‖ ≤ 1) (D : L →L[K] M) (T : V →L[K] V)
    (hD : ∀ v (p : Lower n), D v p.val.1 p.val.2 = v p)
    (hT : (normalizedDerivative π s u j z).toLinearMap.comp T.toLinearMap = LinearMap.id) :
    ‖(gramTubeProductDerivativeMatrix (1 + scaledUpper π s j z) D
      (fun i => π ^ (j - s i)) T).det‖ = ‖π‖ ^ (∑ p : Upper n, (j - s p.val.1)) := by
  let U : M := 1 + scaledUpper π s j z
  have hU (i a : Fin n) (h : a < i) : U i a = 0 := by
    simp [U, Matrix.add_apply, ne_of_gt h, scaledUpper, upperEntry, not_le_of_gt h]
  have hdiag (a : Fin n) : ‖U a a‖ = 1 := by
    have hsmall : ‖π ^ (j - s a) * upperEntry z a a‖ < 1 := by
      rw [norm_mul, norm_pow]
      have he : ‖upperEntry z a a‖ ≤ 1 := by simpa [upperEntry] using hz ⟨(a, a), le_rfl⟩
      exact (mul_le_of_le_one_right (pow_nonneg (norm_nonneg π) _) he).trans_lt
        (pow_lt_one₀ (norm_nonneg π) hπnorm (Nat.sub_pos_of_lt (hs a)).ne')
    have hlt : ‖π ^ (j - s a) * upperEntry z a a‖ < ‖(1 : K)‖ := by simpa using hsmall
    simpa [U, Matrix.add_apply, scaledUpper] using
      IsNonarchimedean.add_eq_left_of_lt (fun a : K => norm_neg a) hlt hna
  have hgroup : ‖(gramTubeLowerDerivativeMatrix U D).det‖ = 1 := by
    rw [gramTubeLowerDerivativeMatrix_det U D hU hD, norm_prod]
    simp [hdiag]
  have hunit :=
    normalizedDerivative_norm_det π hπ hna hπnorm hTwo s u hu j hs z hz
  have hdet : (LinearMap.toMatrix' (normalizedDerivative π s u j z).toLinearMap).det *
      (LinearMap.toMatrix' T.toLinearMap).det = 1 := by
    rw [← Matrix.det_mul, ← LinearMap.toMatrix'_comp, hT, LinearMap.toMatrix'_id, Matrix.det_one]
  have hnorm := congrArg (fun x : K => ‖x‖) hdet
  rw [norm_mul, hunit, one_mul, norm_one] at hnorm
  change ‖(gramTubeProductDerivativeMatrix U D (fun i => π ^ (j - s i)) T).det‖ = _
  rw [gramTubeProductDerivativeMatrix_det, Finset.prod_pow_eq_pow_sum,
    norm_mul, norm_mul, hgroup, hnorm, one_mul, mul_one, norm_pow]

end LocalDensity.Odd.GramTransverseCoordinates
