import LocalDensityMass.LocalDensity.Odd.GramDensityNormalization
import LocalDensityMass.LocalDensity.Dyadic.DensityResidualNormalized

/-! The odd Gan–Yu formula on the integral Gram. The density is the
half-normalized all-matrix limit, with the occupied Jordan blocks. -/

noncomputable section

open LocalDensityMass
open LocalDensityMass.Hanke.DVR (q)
open scoped BigOperators Classical Matrix

namespace LocalDensity.Odd

private theorem upperSum {I K : Type*} [Fintype I] [LinearOrder K]
    (label : I → K) (hinj : Function.Injective label) (w : I × I → ℕ)
    (hsym : ∀ p, w p.swap = w p) :
    let strict := ∑ p : {p : I × I // label p.1 < label p.2}, w p.val
    let diag := ∑ i : I, w (i, i)
    (∑ p : I × I, w p) = 2 * strict + diag ∧
      (∑ p : {p : I × I // label p.1 ≤ label p.2}, w p.val) = strict + diag := by
  dsimp only
  let lt : I × I → Prop := fun p => label p.1 < label p.2
  let lower : I × I → ℕ := fun p => if lt p then w p else 0
  let diag : I × I → ℕ := fun p => if p.1 = p.2 then w p else 0
  have hStrict : (∑ p, lower p) = ∑ p : {p : I × I // lt p}, w p.val := by
    dsimp [lower]
    rw [← Finset.sum_filter]
    exact Finset.sum_subtype _ (by simp) _
  have hDiag : (∑ p, diag p) = ∑ i : I, w (i, i) := by
    rw [Fintype.sum_prod_type]
    simp [diag]
  have hSwap : (∑ p : I × I, lower p.swap) = ∑ p : I × I, lower p := by
    apply Fintype.sum_equiv (Equiv.prodComm I I)
    intro p
    rfl
  have hTotal (p : I × I) : w p = lower p + lower p.swap + diag p := by
    rcases lt_trichotomy (label p.1) (label p.2) with h | h | h
    · have hn : p.1 ≠ p.2 := fun he => (ne_of_lt h) (congrArg label he)
      simp [lower, lt, diag, h, hn, not_lt_of_ge h.le]
    · have he := hinj h
      rcases p with ⟨i, j⟩
      change i = j at he
      subst j
      simp [lower, lt, diag]
    · have hn : p.1 ≠ p.2 := fun he => (ne_of_gt h) (congrArg label he)
      simp [lower, lt, diag, h, hn, not_lt_of_ge h.le, hsym]
  have hWeak (p : I × I) :
      (if label p.1 ≤ label p.2 then w p else 0) = lower p + diag p := by
    rcases lt_trichotomy (label p.1) (label p.2) with h | h | h
    · have hn : p.1 ≠ p.2 := fun he => (ne_of_lt h) (congrArg label he)
      simp [lower, lt, diag, h, hn, h.le]
    · have he := hinj h
      rcases p with ⟨i, j⟩
      change i = j at he
      subst j
      simp [lower, lt, diag]
    · have hn : p.1 ≠ p.2 := fun he => (ne_of_gt h) (congrArg label he)
      simp [lower, lt, diag, hn, not_le_of_gt h, not_lt_of_ge h.le]
  constructor
  · calc
      (∑ p : I × I, w p) = ∑ p : I × I, (lower p + lower p.swap + diag p) :=
        Finset.sum_congr rfl (fun p _ => hTotal p)
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hSwap, hStrict, hDiag, two_mul]
  · calc
      (∑ p : {p : I × I // label p.1 ≤ label p.2}, w p.val) =
          ∑ p : I × I, (if label p.1 ≤ label p.2 then w p else 0) := by
        rw [← Finset.sum_filter]
        exact (Finset.sum_subtype _ (by simp) _).symm
      _ = ∑ p : I × I, (lower p + diag p) := Finset.sum_congr rfl (fun p _ => hWeak p)
      _ = _ := by rw [Finset.sum_add_distrib, hStrict, hDiag]

variable {A F : Type*} [CommRing A] [IsDomain A] [Field F]
  [Algebra A F] [IsFractionRing A F] {n : ℕ}
  {L : BasedLattice A F n} {π : A}

namespace JordanBasis

variable (J : JordanBasis L π)

/-- The rank of an attained Jordan block. -/
def ganYuBlockRank (i : J.ScaleIndex) : ℕ := Fintype.card (J.ScaleFiber i)

/-- The dimension of its orthogonal group when two is a unit. -/
def ganYuBlockDimension (i : J.ScaleIndex) : ℕ :=
  J.ganYuBlockRank i * (J.ganYuBlockRank i - 1) / 2

private abbrev StrictScalePair := {p : J.ScaleIndex × J.ScaleIndex // p.1 < p.2}

private def ganYuCrossDimension : ℕ :=
  ∑ p : J.StrictScalePair, J.ganYuBlockRank p.val.1 * J.ganYuBlockRank p.val.2

/-- The Gan–Yu exponent, on the attained scales and block ranks. -/
def Nodd : ℕ :=
  (∑ p : J.StrictScalePair,
    p.val.1.val * J.ganYuBlockRank p.val.1 * J.ganYuBlockRank p.val.2) +
  ∑ i : J.ScaleIndex, i.val * (J.ganYuBlockRank i * (J.ganYuBlockRank i + 1) / 2)

private def labels : J.GroupedIndex ≃ Fin n :=
  Equiv.sigmaSubtypeFiberEquiv J.scale (fun s => s ∈ J.occurringScales)
    (fun i => Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)

private theorem strictGroupedSum (f : ℕ → ℕ) :
    (∑ p : J.StabilizerStrictUpperPair, f (min p.val.1.1.val p.val.2.1.val)) =
      (∑ p : J.StrictScalePair, f p.val.1.val * J.ganYuBlockRank p.val.1 *
        J.ganYuBlockRank p.val.2) +
      ∑ i : J.ScaleIndex, f i.val * J.ganYuBlockDimension i := by
  let w : J.GroupedIndex × J.GroupedIndex → ℕ := fun p => f (min p.1.1.val p.2.1.val)
  let v : J.ScaleIndex × J.ScaleIndex → ℕ := fun p =>
    f (min p.1.val p.2.val) * J.ganYuBlockRank p.1 * J.ganYuBlockRank p.2
  have hg := (upperSum J.labels J.labels.injective w (fun p => by simp [w, min_comm])).1
  have hs := (upperSum (fun i : J.ScaleIndex => i) Function.injective_id v
    (fun p => by dsimp [v]; rw [min_comm]; ac_rfl)).1
  have hAll : (∑ p, w p) = ∑ p, v p := by
    simp only [Fintype.sum_prod_type, w, v, Fintype.sum_sigma,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ganYuBlockRank]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ac_rfl
  have hOff : (∑ p : J.StrictScalePair, v p.val) =
      ∑ p : J.StrictScalePair, f p.val.1.val * J.ganYuBlockRank p.val.1 *
        J.ganYuBlockRank p.val.2 := by
    apply Finset.sum_congr rfl
    intro p _
    have hp := p.property
    change p.val.1.val < p.val.2.val at hp
    simp [v, min_eq_left hp.le]
  have hDiag : (∑ i : J.ScaleIndex, v (i, i)) =
      2 * (∑ i : J.ScaleIndex, f i.val * J.ganYuBlockDimension i) +
        ∑ a : J.GroupedIndex, w (a, a) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro i _
    simp only [v, w, min_self, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    let r := J.ganYuBlockRank i
    have hr : 2 * J.ganYuBlockDimension i + r = r * r := by
      have he := Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self r)
      change 2 * (r * (r - 1) / 2) + r = r * r
      rw [he]
      cases r <;> simp [Nat.mul_succ]
    change f i.val * r * r = 2 * (f i.val * J.ganYuBlockDimension i) + r * f i.val
    rw [mul_assoc, ← hr]
    ring
  change (∑ p, w p) = 2 * (∑ p : J.StabilizerStrictUpperPair, w p.val) +
    ∑ a : J.GroupedIndex, w (a, a) at hg
  rw [hAll, hs, hOff, hDiag] at hg
  change (∑ p : J.StabilizerStrictUpperPair, w p.val) = _
  omega

private theorem minimumSum_eq_Nodd :
    (∑ p : J.AdmissibleDefectUpperPair, J.admissibleDefectLowerScale p) = J.Nodd := by
  let w : J.GroupedIndex × J.GroupedIndex → ℕ := fun p => min p.1.1.val p.2.1.val
  have h := (upperSum J.labels J.labels.injective w (fun p => min_comm _ _)).2
  change (∑ p : J.AdmissibleDefectUpperPair, J.admissibleDefectLowerScale p) =
    (∑ p : J.StabilizerStrictUpperPair, min p.val.1.1.val p.val.2.1.val) +
      ∑ a : J.GroupedIndex, w (a, a) at h
  have hs := J.strictGroupedSum id
  simp only [id_eq] at hs
  rw [h, hs, Nodd, add_assoc]
  congr 1
  simp only [w, min_self, Fintype.sum_sigma, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  let r := J.ganYuBlockRank i
  have htri : r * (r + 1) / 2 = J.ganYuBlockDimension i + r := by
    change r * (r + 1) / 2 = r * (r - 1) / 2 + r
    suffices ∀ k : ℕ, k * (k + 1) / 2 = k * (k - 1) / 2 + k from this r
    intro k
    cases k with
    | zero => decide
    | succ m =>
      have hs := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self (m + 1))
      have hp := Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self (m + 1))
      simp only [Nat.add_sub_cancel] at hp ⊢
      nlinarith [hs, hp]
  change i.val * J.ganYuBlockDimension i + r * i.val = i.val * (r * (r + 1) / 2)
  rw [htri]
  ring

private theorem dimension_eq_blockSum :
    n * (n - 1) / 2 = J.ganYuCrossDimension + ∑ i, J.ganYuBlockDimension i := by
  rw [← J.stabilizerStrictUpperPair_card, Nat.card_eq_fintype_card, Fintype.card_eq_sum_ones]
  simpa [ganYuCrossDimension] using J.strictGroupedSum (fun _ => 1)

variable [IsDiscreteValuationRing A] [Fintype (IsLocalRing.ResidueField A)]

local notation "κ" => IsLocalRing.ResidueField A

private theorem residueChar_ne_two (htwo : IsUnit (2 : A)) : ringChar κ ≠ 2 := by
  intro hc
  have hu : IsUnit (2 : κ) := by simpa only [map_ofNat] using htwo.map (algebraMap A κ)
  let _ : CharP κ (ringChar κ) := ringChar.charP κ
  have hz := CharP.cast_eq_zero κ (ringChar κ)
  rw [hc] at hz
  exact hu.ne_zero hz

private theorem q_ne_zero : (q A : ℝ) ≠ 0 := by
  rw [q, Nat.card_eq_fintype_card]
  exact_mod_cast (Fintype.card_ne_zero : Fintype.card κ ≠ 0)

/-- The half-normalized density expressed using the Gan–Yu exponent
and the orthogonal order of each occupied block. Positive rank is
part of the `BasedLattice` input. -/
theorem hasLocalDensity_eq_Nodd (hπ : Irreducible π) (htwo : IsUnit (2 : A)) :
    LocalDensity.HasLocalDensity π L.gram κ
      ((1 / 2 : ℝ) * (q A : ℝ) ^ J.Nodd *
        ∏ i : J.ScaleIndex, (q A : ℝ) ^ (-(J.ganYuBlockDimension i : ℤ)) *
          (Nat.card {U : Matrix (J.ScaleFiber i) (J.ScaleFiber i) κ //
            IsUnit U ∧ Uᵀ * J.normalizedGramOver κ i * U = J.normalizedGramOver κ i} : ℝ)) := by
  let b := J.occurringScales.sup id
  have hb (i : J.ScaleIndex) : i.val ≤ b := Finset.le_sup (f := id) i.property
  have h := J.hasLocalDensity_eq_signedOrder hπ htwo hb
  rw [J.minimumSum_eq_Nodd, J.dimension_eq_blockSum] at h
  have hq : (q A : ℝ) ≠ 0 := q_ne_zero (A := A)
  have horders (i : J.ScaleIndex) :
      (Nat.card {U : Matrix (J.ScaleFiber i) (J.ScaleFiber i) κ //
        IsUnit U ∧ Uᵀ * J.normalizedGramOver κ i * U = J.normalizedGramOver κ i} : ℝ) =
        (J.residueBlockOrder κ i : ℝ) := by
    exact_mod_cast J.card_residueBlockIsometries_eq_order (residueChar_ne_two htwo) i
  simpa only [horders, Finset.prod_mul_distrib, zpow_neg, zpow_natCast,
    Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum, pow_add, ganYuCrossDimension,
    ganYuBlockRank] using
    (show LocalDensity.HasLocalDensity π L.gram κ
      ((1 / 2 : ℝ) * (q A : ℝ) ^ J.Nodd *
        (((q A : ℝ) ^ (∑ i, J.ganYuBlockDimension i))⁻¹ *
          ∏ i : J.ScaleIndex, (J.residueBlockOrder κ i : ℝ))) from by
      convert h using 1
      change _ = (((q A : ℝ) ^ J.ganYuCrossDimension * _) * _) /
        (2 * (q A : ℝ) ^ (J.ganYuCrossDimension + ∑ i, J.ganYuBlockDimension i))
      rw [pow_add]
      field_simp [pow_ne_zero _ hq] <;> ring)

/-- One occupied block's Euler factor after removing its leading two. -/
def ganYuEulerBlock (i : J.ScaleIndex) : ℝ :=
  let r := J.ganYuBlockRank i / 2
  if J.ganYuBlockRank i % 2 = 0 then
    (1 - (quadraticChar κ ((-1) ^ r * (J.normalizedGramOver κ i).det) : ℝ) *
      (q A : ℝ) ^ (-(r : ℤ))) * (pFactor (q A) (r - 1) : ℝ)
  else
    (pFactor (q A) r : ℝ)

/-- The Gan–Yu Euler product with the full orthogonal block factors. -/
def ganYuDensity : ℝ :=
  (2 : ℝ) ^ (Fintype.card J.ScaleIndex - 1) * (q A : ℝ) ^ J.Nodd *
    ∏ i : J.ScaleIndex, J.ganYuEulerBlock i

private theorem blockRank_pos (i : J.ScaleIndex) : 0 < J.ganYuBlockRank i := by
  obtain ⟨a, _, ha⟩ := Finset.mem_image.mp i.property
  exact Fintype.card_pos_iff.mpr ⟨⟨a, ha⟩⟩

private theorem normalizeBlockOrder (i : J.ScaleIndex) :
    (q A : ℝ) ^ (-(J.ganYuBlockDimension i : ℤ)) * (J.residueBlockOrder κ i : ℝ) =
      2 * J.ganYuEulerBlock i := by
  let m := J.ganYuBlockRank i
  let r := m / 2
  let e : ℤ := quadraticChar κ ((-1) ^ r * (J.normalizedGramOver κ i).det)
  have hm : 0 < m := J.blockRank_pos i
  have hq : (q A : ℝ) ≠ 0 := q_ne_zero (A := A)
  have hcard : Fintype.card κ = q A := Nat.card_eq_fintype_card.symm
  by_cases he : m % 2 = 0
  · have hr : 0 < r := by dsimp [r]; omega
    have hd : m = 2 * r := by dsimp [r]; omega
    have ho : J.residueBlockOrder κ i =
        2 * (q A : ℤ) ^ (r * (r - 1)) * ((q A : ℤ) ^ r - e) *
          ∏ j ∈ Finset.range (r - 1), ((q A : ℤ) ^ (2 * (j + 1)) - 1) := by
      change (if m = 0 then 1 else if m % 2 = 0 then
        2 * (Fintype.card κ : ℤ) ^ (r * (r - 1)) *
          ((Fintype.card κ : ℤ) ^ r - e) *
          ∏ j ∈ Finset.range (r - 1), ((Fintype.card κ : ℤ) ^ (2 * (j + 1)) - 1)
        else _) = _
      rw [if_neg hm.ne', if_pos he, hcard]
    rw [ho, ganYuEulerBlock]
    change _ = 2 * (if m % 2 = 0 then
      (1 - (e : ℝ) * (q A : ℝ) ^ (-(r : ℤ))) * (pFactor (q A) (r - 1) : ℝ)
      else _)
    rw [if_pos he]
    push_cast
    change (q A : ℝ) ^ (-((m * (m - 1) / 2 : ℕ) : ℤ)) * _ = _
    conv_lhs => lhs; rw [hd]
    simpa only [mul_assoc] using orthogonal_even_order_normalize_pFactor (q A) (e : ℝ) hq r hr
  · have hd : m = 2 * r + 1 := by dsimp [r]; omega
    have ho : J.residueBlockOrder κ i =
        2 * ((q A : ℤ) ^ (r * r) *
          ∏ j ∈ Finset.range r, ((q A : ℤ) ^ (2 * (j + 1)) - 1)) := by
      change (if m = 0 then 1 else if m % 2 = 0 then _ else
        2 * (Fintype.card κ : ℤ) ^ (r * r) *
          ∏ j ∈ Finset.range r, ((Fintype.card κ : ℤ) ^ (2 * (j + 1)) - 1)) = _
      rw [if_neg hm.ne', if_neg he, hcard, mul_assoc]
    rw [ho, ganYuEulerBlock]
    change _ = 2 * (if m % 2 = 0 then _ else (pFactor (q A) r : ℝ))
    rw [if_neg he]
    push_cast
    change (q A : ℝ) ^ (-((m * (m - 1) / 2 : ℕ) : ℤ)) * (2 * _) = _
    conv_lhs => lhs; rw [hd]
    rw [mul_left_comm, orthogonal_odd_order_normalize_pFactor (q A) hq r]

/-- The Euler-factor form of the same limit on the Gram. -/
theorem hasLocalDensity_eq_euler (hπ : Irreducible π) (htwo : IsUnit (2 : A)) :
    LocalDensity.HasLocalDensity π L.gram κ J.ganYuDensity := by
  have h := J.hasLocalDensity_eq_Nodd hπ htwo
  have horders (i : J.ScaleIndex) :
      (Nat.card {U : Matrix (J.ScaleFiber i) (J.ScaleFiber i) κ //
        IsUnit U ∧ Uᵀ * J.normalizedGramOver κ i * U = J.normalizedGramOver κ i} : ℝ) =
        (J.residueBlockOrder κ i : ℝ) := by
    exact_mod_cast J.card_residueBlockIsometries_eq_order (residueChar_ne_two htwo) i
  simp only [horders, J.normalizeBlockOrder, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ] at h
  have hs : 0 < Fintype.card J.ScaleIndex := by
    let a : Fin n := ⟨0, L.rank_pos⟩
    exact Fintype.card_pos_iff.mpr ⟨⟨J.scale a, Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩⟩⟩
  convert h using 1
  rw [ganYuDensity]
  conv_rhs => rw [show Fintype.card J.ScaleIndex = (Fintype.card J.ScaleIndex - 1) + 1 by omega, pow_succ]
  ring

/-- The value is independent of the Jordan basis chosen on the lattice. -/
theorem ganYuDensity_eq_of_jordanBasis (K : JordanBasis L π)
    (hπ : Irreducible π) (htwo : IsUnit (2 : A)) : J.ganYuDensity = K.ganYuDensity :=
  LocalDensity.HasLocalDensity.unique (J.hasLocalDensity_eq_euler hπ htwo)
    (K.hasLocalDensity_eq_euler hπ htwo)

end JordanBasis

/-- The hypotheses of the Gan–Yu density formula suffice to construct a Jordan basis. -/
theorem exists_hasLocalDensity_eq_ganYu [IsDiscreteValuationRing A]
    [Fintype (IsLocalRing.ResidueField A)] (L : BasedLattice A F n)
    (π : A) (hπ : Irreducible π) (htwo : IsUnit (2 : A)) :
    ∃ J : JordanBasis L π,
      LocalDensity.HasLocalDensity π L.gram (IsLocalRing.ResidueField A) J.ganYuDensity := by
  obtain ⟨J⟩ := exists_jordanBasis L π hπ htwo
  exact ⟨J, J.hasLocalDensity_eq_euler hπ htwo⟩

end LocalDensity.Odd

namespace LocalDensity.Odd.JordanBasis

/-- The exponent in the odd count is the minimum-scale sum on the grouped upper pairs. -/
theorem admissibleDefectLowerScale_sum_eq_Nodd
    {A F : Type*} [CommRing A] [IsDomain A] [Field F]
    [Algebra A F] [IsFractionRing A F] {n : ℕ}
    {L : BasedLattice A F n} {π : A} (J : JordanBasis L π) :
    (∑ p : J.AdmissibleDefectUpperPair, J.admissibleDefectLowerScale p) = J.Nodd :=
  J.minimumSum_eq_Nodd

end LocalDensity.Odd.JordanBasis
