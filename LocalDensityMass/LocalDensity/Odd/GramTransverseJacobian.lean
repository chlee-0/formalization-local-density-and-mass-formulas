module

public import LocalDensityMass.LocalDensity.Basic.GramMapDifferential
public import LocalDensityMass.LocalDensity.Odd.GramTransverseCoordinates
public import Mathlib.Algebra.Order.Ring.IsNonarchimedean
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Order.Prod.Lex.Basic

/-! The Jacobian of the odd transverse Gram chart in its upper entries. -/

@[expose] public noncomputable section

open scoped BigOperators Matrix.Norms.Elementwise

namespace LocalDensity.Odd.GramTransverseCoordinates

open LocalDensity.GramMapDifferential

variable {K : Type*} [NontriviallyNormedField K] {n : ℕ}

local notation "M" => Matrix (Fin n) (Fin n) K
local notation "V" => Upper n → K

/-- Insert the upper directions with the row weights. -/
def upperEmbedding (c : Fin n → K) : V →L[K] M :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun j =>
    if h : i ≤ j then c i • ContinuousLinearMap.proj ⟨(i, j), h⟩ else 0

@[simp]
theorem upperEmbedding_apply (c : Fin n → K) (z : V) (i j : Fin n) :
    upperEmbedding c z i j = c i * upperEntry z i j := by
  change (if h : i ≤ j then c i • (ContinuousLinearMap.proj ⟨(i, j), h⟩ : V →L[K] K)
    else 0) z = _
  by_cases h : i ≤ j <;>
    simp [upperEntry, h, ContinuousLinearMap.proj_apply]

/-- Read precisely the upper entries of a matrix. -/
def upperReadout : M →L[K] V :=
  ContinuousLinearMap.pi fun p =>
    (ContinuousLinearMap.proj p.val.2 : (Fin n → K) →L[K] K).comp
      (ContinuousLinearMap.proj p.val.1 : (Fin n → Fin n → K) →L[K] (Fin n → K))

/-- Restrict the ambient Gram differential to the weighted upper directions. -/
def transverseDerivative (g c : Fin n → K) (U : M) (k : K) : V →L[K] V :=
  k • ((upperReadout : M →L[K] V).comp
    ((gramDerivative (Matrix.diagonal g) U).comp (upperEmbedding c)))

/-- The normalized derivative uses the chart's row and error scalings. -/
def normalizedDerivative (π : K) (s : Fin n → ℕ) (u : Fin n → Kˣ) (j : ℕ)
    (z : V) : V →L[K] V :=
  transverseDerivative (fun a => π ^ s a * (u a : K)) (fun a => π ^ (j - s a))
    (1 + scaledUpper π s j z) (π ^ j)⁻¹

/-- The normalized chart has the derivative obtained from the Gram map. -/
theorem hasStrictFDerivAt_normalizedCoordinates (π : K) (hπ : π ≠ 0) (s : Fin n → ℕ)
    (u : Fin n → Kˣ) (j : ℕ) (hs : ∀ a, s a ≤ j) (z : V) :
    HasStrictFDerivAt (normalizedCoordinates π s u j) (normalizedDerivative π s u j z) z := by
  let G : M := Matrix.diagonal (fun a => π ^ s a * (u a : K))
  let B : V →L[K] M := upperEmbedding (fun a => π ^ (j - s a))
  have hB (v : V) : B v = scaledUpper π s j v := by
    ext i k
    exact upperEmbedding_apply _ _ _ _
  have h := (hasStrictFDerivAt_gramError G (B z + 1)).comp z
    (B.hasStrictFDerivAt.add_const (1 : M))
  have h' := (((upperReadout : M →L[K] V).hasStrictFDerivAt).comp z h).const_smul (π ^ j)⁻¹
  have hf : ((π ^ j)⁻¹ • fun v : V => (upperReadout : M →L[K] V)
        ((B v + 1).transpose * G * (B v + 1) - G)) = normalizedCoordinates π s u j := by
    funext v q
    change (π ^ j)⁻¹ * (((B v + 1).transpose * G * (B v + 1) - G) q.val.1 q.val.2) = _
    rw [hB v, add_comm (scaledUpper π s j v) 1, gram_error_entry π s u j hs]
    rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hπ), one_mul]
  rw [hf, hB z, add_comm (scaledUpper π s j z) 1] at h'
  exact h'

/-- Jacobian on the upper coordinate basis. -/
def transverseJacobian (g c : Fin n → K) (U : M) (k : K) : Matrix (Upper n) (Upper n) K :=
  LinearMap.toMatrix' (transverseDerivative g c U k).toLinearMap

private theorem jacobian_entry (g c : Fin n → K) (U : M) (k : K) (q p : Upper n) :
    transverseJacobian g c U k q p = k * ∑ t, g t *
      (c t * upperEntry (Pi.single p (1 : K)) t q.val.1 * U t q.val.2 +
        U t q.val.1 * (c t * upperEntry (Pi.single p (1 : K)) t q.val.2)) := by
  rw [transverseJacobian, LinearMap.toMatrix'_apply]
  let H := upperEmbedding c (Pi.single p (1 : K))
  change k * ((H.transpose * Matrix.diagonal g * U + U.transpose * Matrix.diagonal g * H)
      q.val.1 q.val.2) = _
  have h₁ : (H.transpose * Matrix.diagonal g * U) q.val.1 q.val.2 =
      ∑ t, (H.transpose * Matrix.diagonal g) q.val.1 t * U t q.val.2 := Matrix.mul_apply
  have h₂ : (U.transpose * Matrix.diagonal g * H) q.val.1 q.val.2 =
      ∑ t, (U.transpose * Matrix.diagonal g) q.val.1 t * H t q.val.2 := Matrix.mul_apply
  rw [Matrix.add_apply, h₁, h₂]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply, H, upperEmbedding_apply]
  rw [← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  ring

private theorem upperSingle_zero (p : Upper n) (t i : Fin n) (h : p.val ≠ (t, i)) :
    upperEntry (Pi.single p (1 : K)) t i = 0 := by
  unfold upperEntry
  split
  · rw [Pi.single_eq_of_ne]
    intro he
    exact h (congrArg Subtype.val he.symm)
  · rfl

private abbrev rowOrder : LinearOrder (Upper n) :=
  LinearOrder.lift' (fun p : Upper n => toLex p.val)
    (fun _ _ h => Subtype.ext (congrArg ofLex h))

private theorem jacobian_zero_above (g c : Fin n → K) (U : M) (k : K)
    (hU : ∀ i j, j < i → U i j = 0) (q p : Upper n)
    (h : toLex q.val < toLex p.val) : transverseJacobian g c U k q p = 0 := by
  rw [jacobian_entry]
  rw [Prod.Lex.toLex_lt_toLex] at h
  have hp (t i : Fin n) (ht : t ≤ q.val.1) (hi : i ≤ q.val.2) : p.val ≠ (t, i) := by
    intro he
    have h₁ := congrArg Prod.fst he
    have h₂ := congrArg Prod.snd he
    rcases h with h | ⟨_, h⟩
    · exact (not_lt_of_ge (h₁.trans_le ht)) h
    · exact (not_lt_of_ge (h₂.trans_le hi)) h
  have hz : (∑ t : Fin n, g t *
      (c t * upperEntry (Pi.single p (1 : K)) t q.val.1 * U t q.val.2 +
        U t q.val.1 * (c t * upperEntry (Pi.single p (1 : K)) t q.val.2))) = 0 := by
    apply Finset.sum_eq_zero
    intro t _
    by_cases ht : t ≤ q.val.1
    · rw [upperSingle_zero _ _ _ (hp t _ ht q.property),
        upperSingle_zero _ _ _ (hp t _ ht le_rfl)]
      simp
    · simp [upperEntry, ht, hU _ _ (lt_of_not_ge ht)]
  rw [hz, mul_zero]

/-- Each pivot is the signed diagonal coefficient of the selected direction. -/
theorem transverseJacobian_diagonal (g c : Fin n → K) (U : M) (k : K) (q : Upper n) :
    transverseJacobian g c U k q q =
      k * ((if q.val.1 = q.val.2 then 2 else 1) * g q.val.1 * c q.val.1 * U q.val.1 q.val.1) := by
  rw [jacobian_entry, Finset.sum_eq_single q.val.1]
  · have hab : upperEntry (Pi.single q (1 : K)) q.val.1 q.val.2 = 1 := by
      simp [upperEntry, q.property]
    by_cases h : q.val.1 = q.val.2
    · have haa : upperEntry (Pi.single q (1 : K)) q.val.1 q.val.1 = 1 := by rw [← h] at hab; exact hab
      rw [hab, haa, ← h, ite_eq_left rfl]
      ring
    · have haa : upperEntry (Pi.single q (1 : K)) q.val.1 q.val.1 = 0 :=
        upperSingle_zero _ _ _ (fun he => h (congrArg Prod.snd he).symm)
      rw [hab, haa, ite_eq_right h]
      ring
  · intro t _ ht
    have hne (i : Fin n) : q.val ≠ (t, i) := fun h => ht (congrArg Prod.fst h).symm
    simp [upperSingle_zero _ _ _ (hne q.val.1), upperSingle_zero _ _ _ (hne q.val.2)]
  · simp

/-- Signed determinant in the same order on input and output coordinates. -/
theorem transverseJacobian_det (g c : Fin n → K) (U : M) (k : K)
    (hU : ∀ i j, j < i → U i j = 0) :
    (transverseJacobian g c U k).det = ∏ q : Upper n,
      k * ((if q.val.1 = q.val.2 then 2 else 1) * g q.val.1 * c q.val.1 * U q.val.1 q.val.1) := by
  let : LinearOrder (Upper n) := rowOrder
  rw [Matrix.det_of_isLowerTriangular _ (fun _ _ h => jacobian_zero_above g c U k hU _ _ h)]
  exact Finset.prod_congr rfl fun q _ => transverseJacobian_diagonal g c U k q

/-- In normalized coordinates the row powers cancel the target power exactly. -/
theorem normalizedDerivative_det (π : K) (hπ : π ≠ 0) (s : Fin n → ℕ) (u : Fin n → Kˣ)
    (j : ℕ) (hs : ∀ a, s a ≤ j) (z : V) :
    (LinearMap.toMatrix' (normalizedDerivative π s u j z).toLinearMap).det =
      ∏ q : Upper n, (if q.val.1 = q.val.2 then 2 else 1) *
        (u q.val.1 : K) * (1 + π ^ (j - s q.val.1) * upperEntry z q.val.1 q.val.1) := by
  rw [normalizedDerivative, ← transverseJacobian, transverseJacobian_det]
  · refine Finset.prod_congr rfl fun q _ => ?_
    have hp : π ^ s q.val.1 * π ^ (j - s q.val.1) = π ^ j := by
      rw [← pow_add, Nat.add_sub_of_le (hs q.val.1)]
    simp only [Matrix.add_apply, Matrix.one_apply_eq, scaledUpper]
    calc
      _ = ((π ^ j)⁻¹ * (π ^ s q.val.1 * π ^ (j - s q.val.1))) *
          ((if q.val.1 = q.val.2 then 2 else 1) * (u q.val.1 : K) *
            (1 + π ^ (j - s q.val.1) * upperEntry z q.val.1 q.val.1)) := by ring
      _ = _ := by rw [hp, inv_mul_cancel₀ (pow_ne_zero _ hπ), one_mul]
  · intro i a h
    simp [Matrix.add_apply, ne_of_gt h, scaledUpper, upperEntry, not_le_of_gt h]

/-- The derivative has nonzero determinant where the diagonal correction is small. -/
theorem normalizedDerivative_det_ne_zero (π : K) (hπ : π ≠ 0) (hTwo : (2 : K) ≠ 0)
    (s : Fin n → ℕ) (u : Fin n → Kˣ) (j : ℕ) (hs : ∀ a, s a ≤ j) (z : V)
    (hsmall : ∀ a, ‖π ^ (j - s a) * upperEntry z a a‖ < 1) :
    (LinearMap.toMatrix' (normalizedDerivative π s u j z).toLinearMap).det ≠ 0 := by
  rw [normalizedDerivative_det π hπ s u j hs]
  apply Finset.prod_ne_zero_iff.mpr
  intro q _
  apply mul_ne_zero (mul_ne_zero (by split_ifs <;> simp [hTwo]) (u q.val.1).ne_zero)
  intro h
  have he : π ^ (j - s q.val.1) * upperEntry z q.val.1 q.val.1 = -1 := by
    linear_combination h
  simpa [he] using hsmall q.val.1

/-- The determinant is a norm-one unit on the normalized coordinate ball. -/
theorem normalizedDerivative_norm_det (π : K) (hπ : π ≠ 0)
    (hna : IsNonarchimedean (norm : K → ℝ)) (hπnorm : ‖π‖ < 1)
    (hTwo : ‖(2 : K)‖ = 1) (s : Fin n → ℕ) (u : Fin n → Kˣ)
    (hu : ∀ a, ‖(u a : K)‖ = 1) (j : ℕ) (hs : ∀ a, s a < j) (z : V)
    (hz : ∀ q, ‖z q‖ ≤ 1) :
    ‖(LinearMap.toMatrix' (normalizedDerivative π s u j z).toLinearMap).det‖ = 1 := by
  rw [normalizedDerivative_det π hπ s u j (fun a => (hs a).le), norm_prod]
  trans ∏ _ : Upper n, (1 : ℝ)
  · apply Finset.prod_congr rfl
    intro q _
    have hsmall (a : Fin n) : ‖π ^ (j - s a) * upperEntry z a a‖ < 1 := by
      rw [norm_mul, norm_pow]
      have he : ‖upperEntry z a a‖ ≤ 1 := by simpa [upperEntry] using hz ⟨(a, a), le_rfl⟩
      exact (mul_le_of_le_one_right (pow_nonneg (norm_nonneg π) _) he).trans_lt
        (pow_lt_one₀ (norm_nonneg π) hπnorm (Nat.sub_pos_of_lt (hs a)).ne')
    have hdiag : ‖1 + π ^ (j - s q.val.1) * upperEntry z q.val.1 q.val.1‖ = 1 := by
      have hlt : ‖π ^ (j - s q.val.1) * upperEntry z q.val.1 q.val.1‖ < ‖(1 : K)‖ := by
        simpa using hsmall q.val.1
      simpa using IsNonarchimedean.add_eq_left_of_lt (fun a : K => norm_neg a) hlt hna
    have hp : ‖(if q.val.1 = q.val.2 then 2 else (1 : K))‖ = 1 := by
      split_ifs <;> simp [hTwo]
    rw [norm_mul, norm_mul, hp, hu, hdiag, one_mul, one_mul]
  · exact Finset.prod_const_one

/-- The normalized Gram derivative has integral entries in the
upper coordinate basis. -/
theorem normalizedDerivative_matrix_mem_subring (A : Subring K) (π : A)
    (hπ : (π : K) ≠ 0) (s : Fin n → ℕ) (u : Fin n → Aˣ) (j : ℕ)
    (hs : ∀ a, s a ≤ j) (z : Upper n → A) (q p : Upper n) :
    let D := normalizedDerivative (π : K) s (fun a => Units.map A.subtype.toMonoidHom (u a))
      j (fun a => (z a : K))
    LinearMap.toMatrix' D.toLinearMap q p ∈ A := by
  let Z : V := fun a => (z a : K)
  let U : M := 1 + scaledUpper (π : K) s j Z
  let e : V := Pi.single p 1
  let g : Fin n → K := fun a => (π : K) ^ s a * ((u a : A) : K)
  let c : Fin n → K := fun a => (π : K) ^ (j - s a)
  change transverseJacobian g c U ((π : K) ^ j)⁻¹ q p ∈ A
  rw [jacobian_entry]
  have hp (t : Fin n) : (π : K) ^ s t * c t = (π : K) ^ j := by
    change (π : K) ^ s t * (π : K) ^ (j - s t) = _
    rw [← pow_add, Nat.add_sub_of_le (hs t)]
  have hU (t a : Fin n) : U t a ∈ A := by
    have hZ : upperEntry Z t a ∈ A := by
      unfold upperEntry
      split
      · exact (z _).property
      · exact A.zero_mem
    have hone : (1 : M) t a ∈ A := by
      by_cases h : t = a <;> simp [Matrix.one_apply, h, A.one_mem, A.zero_mem]
    change (1 : M) t a + c t * upperEntry Z t a ∈ A
    exact A.add_mem hone (A.mul_mem (π ^ (j - s t)).property hZ)
  have he (t a : Fin n) : upperEntry e t a ∈ A := by
    have hsingle (r : Upper n) : e r ∈ A := by
      by_cases h : r = p
      · subst r
        simp [e, A.one_mem]
      · simp [e, Pi.single_eq_of_ne h, A.zero_mem]
    unfold upperEntry
    split
    · exact hsingle _
    · exact A.zero_mem
  rw [Finset.mul_sum]
  apply A.sum_mem
  intro t _
  have hfactor : ((π : K) ^ j)⁻¹ * (g t *
      (c t * upperEntry e t q.val.1 * U t q.val.2 +
        U t q.val.1 * (c t * upperEntry e t q.val.2))) =
      ((u t : A) : K) * (upperEntry e t q.val.1 * U t q.val.2 +
        U t q.val.1 * upperEntry e t q.val.2) := by
    calc
      _ = (((π : K) ^ j)⁻¹ * ((π : K) ^ s t * c t)) *
          (((u t : A) : K) * (upperEntry e t q.val.1 * U t q.val.2 +
            U t q.val.1 * upperEntry e t q.val.2)) := by dsimp only [g]; ring
      _ = _ := by rw [hp, inv_mul_cancel₀ (pow_ne_zero _ hπ), one_mul]
  rw [hfactor]
  exact A.mul_mem (u t : A).property (A.add_mem
    (A.mul_mem (he _ _) (hU _ _)) (A.mul_mem (hU _ _) (he _ _)))

/-- The inverse derivative of the same normalized Gram coordinates sends
integral upper errors to integral upper directions. -/
theorem normalizedDerivative_rightInverse_mem_subring (A : Subring K)
    (hA : ∀ x : K, x ∈ A ↔ ‖x‖ ≤ 1) (π : A) (hπ : (π : K) ≠ 0)
    (hna : IsNonarchimedean (norm : K → ℝ)) (hπnorm : ‖(π : K)‖ < 1)
    (hTwo : ‖(2 : K)‖ = 1) (s : Fin n → ℕ) (u : Fin n → Aˣ)
    (hu : ∀ a, ‖((u a : A) : K)‖ = 1) (j : ℕ) (hs : ∀ a, s a < j)
    (z : Upper n → A) (T : V →L[K] V)
    (hDT : (normalizedDerivative (π : K) s
      (fun a => Units.map A.subtype.toMonoidHom (u a)) j (fun a => (z a : K))).toLinearMap.comp
      T.toLinearMap = LinearMap.id) (y : V) (hy : ∀ p, y p ∈ A) (q : Upper n) :
    T y q ∈ A := by
  let D := normalizedDerivative (π : K) s (fun a => Units.map A.subtype.toMonoidHom (u a))
    j (fun a => (z a : K))
  let J := LinearMap.toMatrix' D.toLinearMap
  let C : Matrix (Upper n) (Upper n) A := fun p r =>
    ⟨J p r, normalizedDerivative_matrix_mem_subring A π hπ s u j (fun a => (hs a).le) z p r⟩
  have hC : A.subtype.mapMatrix C = J := rfl
  have hnorm : ‖J.det‖ = 1 :=
    normalizedDerivative_norm_det _ hπ hna hπnorm hTwo s _ hu j hs _
      (fun p => (hA _).1 (z p).property)
  have hne : J.det ≠ 0 := by
    intro h
    simp [h] at hnorm
  have hJinv (p r : Upper n) : J⁻¹ p r ∈ A := by
    have hadj : A.subtype.mapMatrix C.adjugate = J.adjugate := by
      rw [A.subtype.map_adjugate, hC]
    have hentry : ((C.adjugate p r : A) : K) = J.adjugate p r :=
      congrArg (fun N : Matrix (Upper n) (Upper n) K => N p r) hadj
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv, ← hentry]
    exact A.mul_mem ((hA _).2 (by rw [norm_inv, hnorm, inv_one])) (C.adjugate p r).property
  have hleft (x : V) : (J⁻¹).mulVec (D x) = x := by
    change (J⁻¹).mulVec (D.toLinearMap x) = x
    rw [← LinearMap.toMatrix'_mulVec D.toLinearMap x]
    change (J⁻¹).mulVec (J.mulVec x) = x
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul J (isUnit_iff_ne_zero.mpr hne),
      Matrix.one_mulVec]
  have hty : D (T y) = y := LinearMap.congr_fun hDT y
  rw [← hleft (T y), hty, Matrix.mulVec, dotProduct]
  exact A.sum_mem fun p _ => A.mul_mem (hJinv q p) (hy p)

end LocalDensity.Odd.GramTransverseCoordinates
