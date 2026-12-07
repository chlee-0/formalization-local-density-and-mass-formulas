import LocalDensityMass.Manuscript.Section07.OneHeadPrincipalMinor

/-! The full two-head criterion of Lemma 7.2(b) on the signed Gram. -/

noncomputable section
namespace LocalDensityMass.QuadraticDefect

variable {A F κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2]
variable (D : DyadicBase A κ)

local notation "π" => D.uniformizer
local notation "e" => D.ramificationIndex
local notation "val" => IsDiscreteValuationRing.addVal A

/-- The signed Gram criterion for `k = 2`. The trailing principal minor may be empty. -/
theorem two_head_principal_minor_defect_iff
    {n : ℕ} (hn : Odd (n+1)) (M : Matrix (Fin (n+2)) (Fin (n+2)) A)
    (hM : M.IsSymm) (hdet : IsUnit M.det)
    (hdiag : ∀ i, i ≠ 0 → i ≠ 1 → (2 : A) ∣ M i i)
    (ν ω : ℕ) (hν : val (M 0 0) = (ν : ℕ∞))
    (hω : val (M 1 1) = (ω : ℕ∞)) (hνω : ν < ω) (hωe : ω < e)
    (ho : (ν+ω) % 2 = 1) :
    exponent (A := A) π D.uniformizer_irreducible
      (algebraMap A F ((-1 : A)^((n+2)/2) * M.det)) = ((ν+ω : ℕ) : ℕ∞) ↔
      IsUnit (M.submatrix (Fin.succ ∘ Fin.succ) (Fin.succ ∘ Fin.succ)).det := by
  let σ : A := (-1 : A)^((n+2)/2)
  let M₀ := PrincipalMinor.zeroDiagonal (PrincipalMinor.zeroDiagonal M 0) 1
  let C := M.submatrix (Fin.succ ∘ Fin.succ) (Fin.succ ∘ Fin.succ)
  let C₁ := M₀.submatrix Fin.succ Fin.succ
  let j : Fin (n+2) := 1
  let C₂ := M₀.submatrix j.succAbove j.succAbove
  let x : A := σ*M.det
  have hσ : IsUnit σ := isUnit_one.neg.pow _
  have hx : IsUnit x := hσ.mul hdet
  have h₂ : ¬ IsUnit (2 : A) := by
    intro hu
    have hz := IsDiscreteValuationRing.addVal_eq_zero_iff.mpr hu
    rw [D.ramification_eq_valuation] at hz
    exact (Nat.ne_of_gt D.ramification_pos) (by exact_mod_cast hz)
  have hsecond : ¬ IsUnit (M 1 1) := by
    intro hu
    have hz := IsDiscreteValuationRing.addVal_eq_zero_iff.mpr hu
    rw [hω] at hz
    exact (Nat.ne_of_gt (by omega : 0 < ω)) (by exact_mod_cast hz)
  obtain ⟨u, hu⟩ := PrincipalMinor.exists_unit_square_mod_four_zeroTwoHeads
    h₂ hn M hM hdet hsecond hdiag
  have hsym₀ : M₀.IsSymm := PrincipalMinor.zeroDiagonal_isSymm _
    (PrincipalMinor.zeroDiagonal_isSymm M hM 0) 1
  have hdiag₀ (i : Fin (n+2)) : (2 : A) ∣ M₀ i i := by
    by_cases hi₀ : i = 0 <;> by_cases hi₁ : i = 1
    · simp [hi₀] at hi₁
    · simp [M₀, PrincipalMinor.zeroDiagonal, hi₀]
    · simp [M₀, PrincipalMinor.zeroDiagonal, hi₁]
    · simpa [M₀, PrincipalMinor.zeroDiagonal, Matrix.updateRow_apply, hi₀, hi₁]
        using hdiag i hi₀ hi₁
  have hminor (f : Fin (n+1) → Fin (n+2)) : (e : ℕ∞) ≤ val (M₀.submatrix f f).det := by
    rw [← D.ramification_eq_valuation]
    apply IsDiscreteValuationRing.addVal_le_iff_dvd.mpr
    exact PrincipalMinor.two_dvd_det_principal_of_odd M₀ f hn
      (fun i k => hsym₀.apply k i) hdiag₀
  let a : A := σ*(M 0 0*M 1 1*C.det)
  let b₁ : A := σ*(M 0 0*C₁.det)
  let b₂ : A := σ*(M 1 1*C₂.det)
  let r : A := σ*M₀.det-(u : A)^2
  have hvalσ : val σ = 0 := IsDiscreteValuationRing.addVal_eq_zero_iff.mpr hσ
  have hfour : val (4 : A) = ((2*e : ℕ) : ℕ∞) := by
    have heq : (4 : A) = 2*2 := by ring
    rw [heq, IsDiscreteValuationRing.addVal_mul]
    simp only [D.ramification_eq_valuation, two_mul, Nat.cast_add]
  have hr : ((ν+ω : ℕ) : ℕ∞) < val r := by
    calc
      _ < ((2*e : ℕ) : ℕ∞) := by exact_mod_cast (show ν+ω < 2*e by omega)
      _ = val (4 : A) := hfour.symm
      _ ≤ val r := IsDiscreteValuationRing.addVal_le_iff_dvd.mpr hu
  have hb₁ : ((ν+ω : ℕ) : ℕ∞) < val b₁ := by
    dsimp only [b₁]
    rw [IsDiscreteValuationRing.addVal_mul, hvalσ, zero_add,
      IsDiscreteValuationRing.addVal_mul, hν]
    calc
      _ < ((ν+e : ℕ) : ℕ∞) := by exact_mod_cast (show ν+ω < ν+e by omega)
      _ ≤ _ := by
        rw [Nat.cast_add]
        simpa only [add_comm] using add_le_add_left (hminor Fin.succ) (ν : ℕ∞)
  have hb₂ : ((ν+ω : ℕ) : ℕ∞) < val b₂ := by
    dsimp only [b₂]
    rw [IsDiscreteValuationRing.addVal_mul, hvalσ, zero_add,
      IsDiscreteValuationRing.addVal_mul, hω]
    calc
      _ < ((ω+e : ℕ) : ℕ∞) := by exact_mod_cast (show ν+ω < ω+e by omega)
      _ ≤ _ := by
        rw [Nat.cast_add]
        simpa only [add_comm] using add_le_add_left (hminor j.succAbove) (ω : ℕ∞)
  have hhigh {y z : A} (hy : ((ν+ω : ℕ) : ℕ∞) < val y)
      (hz : ((ν+ω : ℕ) : ℕ∞) < val z) :
      ((ν+ω : ℕ) : ℕ∞) < val (y+z) :=
    lt_of_lt_of_le (lt_min hy hz) IsDiscreteValuationRing.addVal_add
  have haval : val a = ((ν+ω : ℕ) : ℕ∞)+val C.det := by
    dsimp only [a]
    rw [IsDiscreteValuationRing.addVal_mul, hvalσ, zero_add,
      IsDiscreteValuationRing.addVal_mul, IsDiscreteValuationRing.addVal_mul, hν, hω,
      Nat.cast_add]
  have ha : ((ν+ω : ℕ) : ℕ∞) ≤ val a := by
    rw [haval]
    exact le_self_add
  have herr : x-(u : A)^2 = a+(b₁+b₂+r) := by
    have h := PrincipalMinor.det_sub_det_zeroTwoHeads M
    change M.det-M₀.det = M 0 0*C₁.det+M 1 1*C₂.det+M 0 0*M 1 1*C.det at h
    calc
      _ = σ*(M.det-M₀.det)+r := by dsimp only [x, r]; ring
      _ = _ := by rw [h]; dsimp only [a, b₁, b₂]; ring
  change exponent (A := A) π D.uniformizer_irreducible (algebraMap A F x) =
    ((ν+ω : ℕ) : ℕ∞) ↔ IsUnit C.det
  rw [exponent_eq_odd_depth_iff_leading_error (F := F) D x hx u (ν+ω)
    (by omega) ho a (b₁+b₂+r) ha (hhigh (hhigh hb₁ hb₂) hr) herr, haval,
    ← IsDiscreteValuationRing.addVal_eq_zero_iff]
  by_cases ht : val C.det = ⊤
  · rw [ht, add_top]
    exact iff_of_false (ne_of_gt (ENat.natCast_lt_top (ν+ω))) (by simp)
  · rw [← ENat.natCast_toNat ht]
    change ((ν+ω : ℕ) : ℕ∞) + (val C.det).toNat = ((ν+ω : ℕ) : ℕ∞) ↔
      ((val C.det).toNat : ℕ∞) = ((0 : ℕ) : ℕ∞)
    rw [← ENat.natCast_add, ENat.natCast_inj, ENat.natCast_inj]
    omega

end LocalDensityMass.QuadraticDefect
