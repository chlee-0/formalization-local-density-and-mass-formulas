module

public import Mathlib.LinearAlgebra.Matrix.Diagonal
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Tactic.NoncommRing

/-! Normalized upper-triangular coordinates for the odd Gram tube.

The inverse over nilpotent precision is proved from the polynomial.
No inverse, analytic chart or measure comparison is a caller hypothesis.
-/

@[expose] public noncomputable section

open scoped BigOperators

namespace LocalDensity.Odd.GramTransverseCoordinates

variable {R : Type*} [CommRing R] {n : ℕ}

private theorem ringHom_two {S : Type*} [CommRing S] (f : R →+* S) :
    f (2 : R) = (2 : S) := by
  calc
    f (2 : R) = f ((1 : R) + 1) := congrArg f (by ring)
    _ = (1 : S) + 1 := by simp only [map_add, map_one]
    _ = 2 := by ring

/-- The upper matrix entries, including the diagonal. -/
abbrev Upper (n : ℕ) := {q : Fin n × Fin n // q.1 ≤ q.2}

/-- Extend the upper coordinates by zero below the diagonal. -/
def upperEntry (z : Upper n → R) (a b : Fin n) : R :=
  if h : a ≤ b then z ⟨(a, b), h⟩ else 0

/-- The linear coefficient is doubled exactly on the diagonal. -/
def linearCoeff (u : Fin n → Rˣ) (q : Upper n) : R :=
  (if q.val.1 = q.val.2 then 2 else 1) * (u q.val.1 : R)

/-- The quadratic part in the same upper coordinates. -/
def nonlinear (c : Fin n → R) (z : Upper n → R) (q : Upper n) : R :=
  ∑ t, c t * (upperEntry z t q.val.1 * upperEntry z t q.val.2)

/-- The normalized polynomial, before specialization of its small coefficients. -/
def normalizedMap (u : Fin n → Rˣ) (c : Fin n → R) (z : Upper n → R) : Upper n → R :=
  fun q => linearCoeff u q * z q + nonlinear c z q

private theorem upperEntry_sub_mem (I : Ideal R) (r : ℕ) (z w : Upper n → R)
    (h : ∀ q, z q - w q ∈ I ^ r) (a b : Fin n) :
    upperEntry z a b - upperEntry w a b ∈ I ^ r := by
  unfold upperEntry
  split_ifs with hab
  · exact h ⟨(a, b), hab⟩
  · simp

private theorem nonlinear_small (I : Ideal R) (c : Fin n → R)
    (hc : ∀ t, c t ∈ I) (r : ℕ) (z w : Upper n → R)
    (h : ∀ q, z q - w q ∈ I ^ r) :
    ∀ q, nonlinear c z q - nonlinear c w q ∈ I ^ (r + 1) := by
  intro q
  unfold nonlinear
  rw [← Finset.sum_sub_distrib]
  apply (I ^ (r + 1)).sum_mem
  intro t _
  have ha := upperEntry_sub_mem I r z w h t q.val.1
  have hb := upperEntry_sub_mem I r z w h t q.val.2
  have hd : upperEntry z t q.val.1 * upperEntry z t q.val.2 -
      upperEntry w t q.val.1 * upperEntry w t q.val.2 ∈ I ^ r := by
    have hh := (I ^ r).add_mem
      ((I ^ r).mul_mem_right (upperEntry z t q.val.2) ha)
      ((I ^ r).mul_mem_left (upperEntry w t q.val.1) hb)
    convert hh using 1; ring
  rw [← mul_sub, pow_succ']
  exact Ideal.mul_mem_mul (hc t) hd

private theorem diagonalPerturbation_congruent_iff {ι : Type*}
    (I : Ideal R) (a : ι → Rˣ) (Q : (ι → R) → ι → R)
    (hQ : ∀ r z w, (∀ i, z i - w i ∈ I ^ r) →
      ∀ i, Q z i - Q w i ∈ I ^ (r + 1)) (r : ℕ) (z w : ι → R) :
    (∀ i, ((a i : R) * z i + Q z i) - ((a i : R) * w i + Q w i) ∈ I ^ r) ↔
      ∀ i, z i - w i ∈ I ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    constructor
    · intro h
      have low : ∀ i, z i - w i ∈ I ^ r :=
        ih.mp (fun i => Ideal.pow_le_pow_right (Nat.le_succ r) (h i))
      intro i
      have hlin := (I ^ (r + 1)).sub_mem (h i) (hQ r z w low i)
      have hlin' : (a i : R) * (z i - w i) ∈ I ^ (r + 1) := by
        convert hlin using 1; ring
      have hh := (I ^ (r + 1)).mul_mem_left (↑(a i)⁻¹ : R) hlin'
      simpa only [← mul_assoc, Units.inv_mul, one_mul] using hh
    · intro h i
      have low : ∀ i, z i - w i ∈ I ^ r :=
        fun i => Ideal.pow_le_pow_right (Nat.le_succ r) (h i)
      have hh := (I ^ (r + 1)).add_mem
        ((I ^ (r + 1)).mul_mem_left (a i : R) (h i)) (hQ r z w low i)
      convert hh using 1; ring

private theorem diagonalPerturbation_bijective {ι : Type*}
    (I : Ideal R) (N : ℕ) (hI : I ^ N = ⊥) (a : ι → Rˣ)
    (Q : (ι → R) → ι → R)
    (hQ : ∀ r z w, (∀ i, z i - w i ∈ I ^ r) →
      ∀ i, Q z i - Q w i ∈ I ^ (r + 1)) :
    Function.Bijective (fun z : ι → R => fun i => (a i : R) * z i + Q z i) := by
  constructor
  · intro z w h
    have hz : ∀ i, z i - w i ∈ I ^ N :=
      (diagonalPerturbation_congruent_iff I a Q hQ N z w).mp
        (fun i => by
          have hi := congrFun h i
          change (a i : R) * z i + Q z i = (a i : R) * w i + Q w i at hi
          rw [hi, sub_self]
          exact (I ^ N).zero_mem)
    funext i
    have hh := hz i
    rw [hI, Ideal.mem_bot] at hh
    exact sub_eq_zero.mp hh
  · intro y
    let step (z : ι → R) (i : ι) := (↑(a i)⁻¹ : R) * (y i - Q z i)
    have step_small (r : ℕ) (z w : ι → R) (h : ∀ i, z i - w i ∈ I ^ r) :
        ∀ i, step z i - step w i ∈ I ^ (r + 1) := by
      intro i
      have hh := (I ^ (r + 1)).mul_mem_left (↑(a i)⁻¹ : R)
        ((I ^ (r + 1)).neg_mem (hQ r z w h i))
      convert hh using 1; dsimp only [step]; ring
    have successive (r : ℕ) :
        ∀ i, (step^[r + 1] (fun _ => 0)) i - (step^[r] (fun _ => 0)) i ∈ I ^ r := by
      induction r with
      | zero => simp
      | succ r ih =>
        simpa only [Function.iterate_succ_apply'] using
          step_small r (step^[r + 1] (fun _ => 0)) (step^[r] (fun _ => 0)) ih
    let z := step^[N] (fun _ => 0)
    have fixed : step z = z := by
      funext i
      have hh := successive N i
      rw [hI, Ideal.mem_bot, sub_eq_zero] at hh
      simpa only [Function.iterate_succ_apply', z] using hh
    refine ⟨z, ?_⟩
    funext i
    have hh := congrArg (fun w : ι → R => (a i : R) * w i) fixed
    have solved : y i - Q z i = (a i : R) * z i := by
      simpa only [step, ← mul_assoc, Units.mul_inv, one_mul] using hh
    change (a i : R) * z i + Q z i = y i
    rw [← solved, sub_add_cancel]

private def coefficientUnits (u : Fin n → Rˣ) (hTwo : IsUnit (2 : R)) (q : Upper n) : Rˣ :=
  if q.val.1 = q.val.2 then hTwo.unit * u q.val.1 else u q.val.1

private theorem coefficientUnits_val (u : Fin n → Rˣ) (hTwo : IsUnit (2 : R))
    (q : Upper n) : (coefficientUnits u hTwo q : R) = linearCoeff u q := by
  unfold coefficientUnits linearCoeff
  split_ifs <;> simp only [Units.val_mul, hTwo.unit_spec, one_mul]

/-- Exact congruence reflection for the normalized polynomial. -/
theorem normalizedMap_congruent_iff (u : Fin n → Rˣ) (c : Fin n → R)
    (hTwo : IsUnit (2 : R)) (I : Ideal R) (hc : ∀ t, c t ∈ I)
    (r : ℕ) (z w : Upper n → R) :
    (∀ q, normalizedMap u c z q - normalizedMap u c w q ∈ I ^ r) ↔
      ∀ q, z q - w q ∈ I ^ r := by
  simpa only [coefficientUnits_val, normalizedMap] using
    diagonalPerturbation_congruent_iff I (coefficientUnits u hTwo) (nonlinear c)
      (nonlinear_small I c hc) r z w

/-- Nilpotent precision gives an inverse without any finiteness or inverse certificate. -/
theorem normalizedMap_bijective_of_nilpotent (u : Fin n → Rˣ) (c : Fin n → R)
    (hTwo : IsUnit (2 : R)) (I : Ideal R) (hc : ∀ t, c t ∈ I)
    (N : ℕ) (hI : I ^ N = ⊥) : Function.Bijective (normalizedMap u c) := by
  unfold normalizedMap
  simpa only [coefficientUnits_val] using
    diagonalPerturbation_bijective I N hI (coefficientUnits u hTwo) (nonlinear c)
      (nonlinear_small I c hc)

/-- The same scaled upper entries used in the transverse matrix. -/
def scaledUpper (π : R) (s : Fin n → ℕ) (j : ℕ) (z : Upper n → R) :
    Matrix (Fin n) (Fin n) R := fun a b => π ^ (j - s a) * upperEntry z a b

/-- The normalized Gram error at depth j. -/
def normalizedCoordinates (π : R) (s : Fin n → ℕ) (u : Fin n → Rˣ) (j : ℕ) :
    (Upper n → R) → Upper n → R :=
  normalizedMap u (fun t => π ^ (j - s t) * (u t : R))

private theorem small_coefficient (π : R) (s : Fin n → ℕ) (u : Fin n → Rˣ)
    (j : ℕ) (hs : ∀ t, s t < j) (I : Ideal R) (hπ : π ∈ I) (t : Fin n) :
    π ^ (j - s t) * (u t : R) ∈ I := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_pos_of_lt (hs t)).ne'
  rw [hk, pow_succ]
  exact I.mul_mem_right _ (I.mul_mem_left _ hπ)

/-- Every normalized congruence is preserved and reflected on the coordinate ball. -/
theorem normalizedCoordinates_congruent_iff (π : R) (s : Fin n → ℕ) (u : Fin n → Rˣ)
    (j : ℕ) (hTwo : IsUnit (2 : R)) (hs : ∀ t, s t < j)
    (I : Ideal R) (hπ : π ∈ I) (r : ℕ) (z w : Upper n → R) :
    (∀ q, normalizedCoordinates π s u j z q - normalizedCoordinates π s u j w q ∈ I ^ r) ↔
      ∀ q, z q - w q ∈ I ^ r :=
  normalizedMap_congruent_iff u _ hTwo I (small_coefficient π s u j hs I hπ) r z w

/-- At every nilpotent precision the normalized coordinates are bijective. -/
theorem normalizedCoordinates_bijective (π : R) (s : Fin n → ℕ) (u : Fin n → Rˣ)
    (j N : ℕ) (hTwo : IsUnit (2 : R)) (hs : ∀ t, s t < j) (hπN : π ^ N = 0) :
    Function.Bijective (normalizedCoordinates π s u j) := by
  apply normalizedMap_bijective_of_nilpotent u _ hTwo (Ideal.span {π})
    (small_coefficient π s u j hs _ (Ideal.subset_span (Set.mem_singleton π))) N
  rw [Ideal.span_singleton_pow, hπN]
  exact Ideal.span_singleton_eq_bot.mpr rfl

/-- The finite-precision coordinate inverse of the Gram-error polynomial. -/
def normalizedCoordinatesEquiv (π : R) (s : Fin n → ℕ) (u : Fin n → Rˣ)
    (j N : ℕ) (hTwo : IsUnit (2 : R)) (hs : ∀ t, s t < j) (hπN : π ^ N = 0) :
    (Upper n → R) ≃ (Upper n → R) :=
  Equiv.ofBijective _ (normalizedCoordinates_bijective π s u j N hTwo hs hπN)

@[simp]
theorem normalizedCoordinatesEquiv_apply (π : R) (s : Fin n → ℕ) (u : Fin n → Rˣ)
    (j N : ℕ) (hTwo : IsUnit (2 : R)) (hs : ∀ t, s t < j) (hπN : π ^ N = 0)
    (z : Upper n → R) :
    normalizedCoordinatesEquiv π s u j N hTwo hs hπN z = normalizedCoordinates π s u j z := rfl

/-- Ring maps preserve the normalized polynomial in the entries. -/
theorem normalizedCoordinates_map {S : Type*} [CommRing S] (f : R →+* S)
    (π : R) (s : Fin n → ℕ) (u : Fin n → Rˣ) (j : ℕ) (z : Upper n → R) :
    normalizedCoordinates (f π) s (fun t => Units.map f.toMonoidHom (u t)) j
      (fun q => f (z q)) = fun q => f (normalizedCoordinates π s u j z q) := by
  have hfTwo : f (2 : R) = (2 : S) := ringHom_two f
  have entry_map (a b : Fin n) : upperEntry (fun q => f (z q)) a b = f (upperEntry z a b) := by
    unfold upperEntry
    split_ifs <;> simp
  funext q
  have linear_map : linearCoeff (fun t => Units.map f.toMonoidHom (u t)) q =
      f (linearCoeff u q) := by
    by_cases h : q.val.1 = q.val.2 <;> simp [linearCoeff, h, hfTwo]
  simp only [normalizedCoordinates, normalizedMap, nonlinear, map_add, map_mul,
    map_sum, map_pow, Units.coe_map, entry_map, linear_map]
  rfl

/-- The prescribed inverses commute with receiver maps by uniqueness. -/
theorem normalizedCoordinates_inverse_map {S : Type*} [CommRing S] (f : R →+* S)
    (π : R) (s : Fin n → ℕ) (u : Fin n → Rˣ) (j N M : ℕ)
    (hTwoR : IsUnit (2 : R)) (hTwoS : IsUnit (2 : S)) (hs : ∀ t, s t < j)
    (hπN : π ^ N = 0) (hπM : (f π) ^ M = 0) (y : Upper n → R) :
    (fun q => f ((normalizedCoordinatesEquiv π s u j N hTwoR hs hπN).symm y q)) =
      (normalizedCoordinatesEquiv (f π) s (fun t => Units.map f.toMonoidHom (u t))
        j M hTwoS hs hπM).symm (fun q => f (y q)) := by
  let eR := normalizedCoordinatesEquiv π s u j N hTwoR hs hπN
  let eS := normalizedCoordinatesEquiv (f π) s (fun t => Units.map f.toMonoidHom (u t))
    j M hTwoS hs hπM
  apply eS.injective
  change normalizedCoordinates (f π) s (fun t => Units.map f.toMonoidHom (u t)) j
    (fun q => f (eR.symm y q)) = eS (eS.symm (fun q => f (y q)))
  rw [normalizedCoordinates_map, eS.apply_symm_apply]
  have h := eR.apply_symm_apply y
  exact congrArg (fun z : Upper n → R => fun q => f (z q)) h

/-- The literal principal-power quotient supplies its nilpotence certificate. -/
def quotientCoordinatesEquiv (π : R) (s : Fin n → ℕ) (u : Fin n → Rˣ)
    (j N : ℕ) (hTwo : IsUnit (2 : R)) (hs : ∀ t, s t < j) :
    (Upper n → R ⧸ Ideal.span {π ^ N}) ≃ (Upper n → R ⧸ Ideal.span {π ^ N}) := by
  let f := Ideal.Quotient.mk (Ideal.span {π ^ N})
  have hfTwo : f (2 : R) = 2 := by
    calc
      f (2 : R) = f ((1 : R) + 1) := congrArg f (by ring)
      _ = (1 : R ⧸ Ideal.span {π ^ N}) + 1 := by simp only [map_add, map_one]
      _ = 2 := by ring
  have hTwoQ : IsUnit (2 : R ⧸ Ideal.span {π ^ N}) := by
    simpa only [hfTwo] using hTwo.map f
  have hπN : (f π) ^ N = 0 := by
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  exact normalizedCoordinatesEquiv (f π) s (fun t => Units.map f.toMonoidHom (u t))
    j N hTwoQ hs hπN

/-- Restore the Gram error, including its powers and diagonal factor two. -/
theorem gram_error_entry (π : R) (s : Fin n → ℕ) (u : Fin n → Rˣ)
    (j : ℕ) (hs : ∀ t, s t ≤ j) (z : Upper n → R) (q : Upper n) :
    let G := Matrix.diagonal (fun t => π ^ s t * (u t : R))
    let U := 1 + scaledUpper π s j z
    (U.transpose * G * U - G) q.val.1 q.val.2 =
      π ^ j * normalizedCoordinates π s u j z q := by
  classical
  intro G U
  let T := scaledUpper π s j z
  let g (t : Fin n) := π ^ s t * (u t : R)
  have expand : U.transpose * G * U - G = T.transpose * G + G * T + T.transpose * G * T := by
    change (1 + T).transpose * G * (1 + T) - G = _
    rw [Matrix.transpose_add, Matrix.transpose_one]
    noncomm_ring
  have powers (t : Fin n) : π ^ s t * π ^ (j - s t) = π ^ j := by
    rw [← pow_add, Nat.add_sub_of_le (hs t)]
  have forward : g q.val.1 * T q.val.1 q.val.2 =
      π ^ j * (u q.val.1 : R) * z q := by
    change (π ^ s q.val.1 * (u q.val.1 : R)) *
      (π ^ (j - s q.val.1) * upperEntry z q.val.1 q.val.2) = _
    have he : upperEntry z q.val.1 q.val.2 = z q := by simp [upperEntry, q.property]
    rw [he]
    calc
      _ = (π ^ s q.val.1 * π ^ (j - s q.val.1)) * (u q.val.1 : R) * z q := by ring
      _ = _ := by rw [powers]
  have backward : T q.val.2 q.val.1 * g q.val.2 =
      if q.val.1 = q.val.2 then π ^ j * (u q.val.1 : R) * z q else 0 := by
    by_cases h : q.val.1 = q.val.2
    · rw [ite_eq_left h]
      simpa only [h, mul_comm] using forward
    · rw [ite_eq_right h]
      have hnot : ¬ q.val.2 ≤ q.val.1 := fun hh => h (le_antisymm q.property hh)
      simp [T, scaledUpper, upperEntry, hnot]
  have quadratic : (T.transpose * G * T) q.val.1 q.val.2 =
      π ^ j * nonlinear (fun t => π ^ (j - s t) * (u t : R)) z q := by
    rw [Matrix.mul_apply]
    change (∑ t, (T.transpose * Matrix.diagonal g) q.val.1 t * T t q.val.2) = _
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply, nonlinear, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    change ((π ^ (j - s t) * upperEntry z t q.val.1) * (π ^ s t * (u t : R))) *
      (π ^ (j - s t) * upperEntry z t q.val.2) = _
    calc
      _ = (π ^ s t * π ^ (j - s t)) *
        ((π ^ (j - s t) * (u t : R)) * (upperEntry z t q.val.1 * upperEntry z t q.val.2)) := by ring
      _ = _ := by rw [powers]
  rw [expand]
  change (T.transpose * G) q.val.1 q.val.2 + (G * T) q.val.1 q.val.2 +
    (T.transpose * G * T) q.val.1 q.val.2 = _
  change (T.transpose * Matrix.diagonal g) q.val.1 q.val.2 +
    (Matrix.diagonal g * T) q.val.1 q.val.2 + (T.transpose * G * T) q.val.1 q.val.2 = _
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply]
  rw [backward, forward, quadratic]
  unfold normalizedCoordinates normalizedMap linearCoeff
  split_ifs <;> ring

end LocalDensity.Odd.GramTransverseCoordinates
