import LocalDensityMass.Invariants.PrincipalMinorZeroedWitness
import LocalDensityMass.Invariants.PrincipalMinorOddDefect

/-! The one-head criterion of Lemma 7.2(a) for the signed determinant. -/

noncomputable section
namespace LocalDensityMass.QuadraticDefect

variable {A F κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2]
variable (D : DyadicBase A κ)

local notation "π" => D.uniformizer
local notation "e" => D.ramificationIndex
local notation "val" => IsDiscreteValuationRing.addVal A

/-- A term strictly deeper than s cannot change whether the sum
has valuation exactly s. The other term is allowed to vanish. -/
theorem addVal_add_high_iff (a b : A) (s : ℕ) (hb : (s : ℕ∞) < val b) :
    val (a+b) = (s : ℕ∞) ↔ val a = (s : ℕ∞) := by
  constructor
  · intro hab
    have hlt : val (a+b) < val b := by rwa [hab]
    have h := (val).map_sub_eq_of_lt_left hlt
    simpa only [add_sub_cancel_right] using h.trans hab
  · intro ha
    have h : val (a+b) = val a :=
      (val).map_add_eq_of_lt_left (x := a) (y := b) (by rwa [ha])
    exact h.trans ha

/-- The all-field odd defect is controlled by its leading error
when the remaining error lies strictly above the specified source depth. -/
theorem exponent_eq_odd_depth_iff_leading_error
    (x : A) (hx : IsUnit x) (u : Aˣ) (s : ℕ)
    (hs : s < 2*e) (ho : s % 2 = 1) (a b : A)
    (ha : (s : ℕ∞) ≤ val a) (hb : (s : ℕ∞) < val b)
    (herr : x-(u : A)^2 = a+b) :
    exponent (A := A) π D.uniformizer_irreducible (algebraMap A F x) = (s : ℕ∞) ↔
      val a = (s : ℕ∞) := by
  have hdiv : π^s ∣ x-(u : A)^2 := by
    apply IsDiscreteValuationRing.addVal_le_iff_dvd.mp
    rw [D.uniformizer_irreducible.addVal_pow, herr]
    exact le_trans (le_min ha hb.le) ((val).map_add a b)
  rw [exponent_eq_odd_depth_iff_unit_square_error (F := F) D x hx u s hs ho hdiv,
    herr, addVal_add_high_iff a b s hb]

/-- The signed Gram criterion for `k = 1`, including `ν = 0` and an identically zero
trailing determinant. The square condition for the matrix with zeroed entries
is proved from the stated hypotheses. -/
theorem one_head_principal_minor_defect_iff
    {n : ℕ} (hn : Odd n) (M : Matrix (Fin (n+1)) (Fin (n+1)) A)
    (hM : M.IsSymm) (hdet : IsUnit M.det)
    (hdiag : ∀ i, i ≠ 0 → (2 : A) ∣ M i i)
    (ν : ℕ) (hν : val (M 0 0) = (ν : ℕ∞)) (hνe : ν < e)
    (ho : (e-ν) % 2 = 1) :
    exponent (A := A) π D.uniformizer_irreducible
      (algebraMap A F ((-1 : A)^((n+1)/2) * M.det)) = ((e+ν : ℕ) : ℕ∞) ↔
      val (M.submatrix Fin.succ Fin.succ).det = (e : ℕ∞) := by
  let σ : A := (-1 : A)^((n+1)/2)
  let C := M.submatrix Fin.succ Fin.succ
  let x : A := σ*M.det
  have hσ : IsUnit σ := isUnit_one.neg.pow _
  have hx : IsUnit x := hσ.mul hdet
  have h₂ : ¬ IsUnit (2 : A) := by
    intro hu
    have hzero := IsDiscreteValuationRing.addVal_eq_zero_iff.mpr hu
    rw [D.ramification_eq_valuation] at hzero
    have hezero : e = 0 := by exact_mod_cast hzero
    exact (Nat.ne_of_gt D.ramification_pos) hezero
  obtain ⟨u, hu⟩ := PrincipalMinor.exists_unit_square_mod_four_zeroHead h₂ hn
    M hM hdet hdiag
  let a : A := σ*(M 0 0*C.det)
  let b : A := σ*(PrincipalMinor.zeroDiagonal M 0).det-(u : A)^2
  have hb4 : (4 : A) ∣ b := hu
  have hfour : val (4 : A) = ((2*e : ℕ) : ℕ∞) := by
    have heq : (4 : A) = 2*2 := by ring
    rw [heq, IsDiscreteValuationRing.addVal_mul]
    simp only [D.ramification_eq_valuation, Nat.cast_mul, Nat.cast_ofNat, two_mul, Nat.cast_add]
  have hhigh : ((e+ν : ℕ) : ℕ∞) < val b := by
    calc
      _ < ((2*e : ℕ) : ℕ∞) := by exact_mod_cast (show e+ν < 2*e by omega)
      _ = val (4 : A) := hfour.symm
      _ ≤ val b := IsDiscreteValuationRing.addVal_le_iff_dvd.mpr hb4
  have hC2 : (2 : A) ∣ C.det := by
    apply PrincipalMinor.two_dvd_det_of_symmetric_odd _ hn
    · intro i j
      exact hM.apply j.succ i.succ
    · intro i
      exact hdiag i.succ (Fin.succ_ne_zero i)
  have hCval : (e : ℕ∞) ≤ val C.det := by
    rw [← D.ramification_eq_valuation]
    exact IsDiscreteValuationRing.addVal_le_iff_dvd.mpr hC2
  have haval : val a = (ν : ℕ∞)+val C.det := by
    dsimp only [a]
    rw [IsDiscreteValuationRing.addVal_mul,
      IsDiscreteValuationRing.addVal_eq_zero_iff.mpr hσ, zero_add,
      IsDiscreteValuationRing.addVal_mul, hν]
  have ha : ((e+ν : ℕ) : ℕ∞) ≤ val a := by
    rw [haval]
    simpa only [Nat.cast_add, add_comm] using add_le_add_left hCval (ν : ℕ∞)
  have herr : x-(u : A)^2 = a+b := by
    have h := PrincipalMinor.det_sub_det_zeroHead M
    change M.det-(PrincipalMinor.zeroDiagonal M 0).det = M 0 0*C.det at h
    dsimp only [x, a, b]
    calc
      _ = σ*(M.det-(PrincipalMinor.zeroDiagonal M 0).det)+
          (σ*(PrincipalMinor.zeroDiagonal M 0).det-(u : A)^2) := by ring
      _ = _ := by rw [h]
  have hcrit := exponent_eq_odd_depth_iff_leading_error (F := F) D x hx u (e+ν)
    (by omega) (by omega) a b ha hhigh herr
  change exponent (A := A) π D.uniformizer_irreducible (algebraMap A F x) =
    ((e+ν : ℕ) : ℕ∞) ↔ val C.det = (e : ℕ∞)
  rw [hcrit, haval]
  by_cases ht : val C.det = ⊤
  · rw [ht, add_top]
    exact iff_of_false (ne_of_gt (ENat.natCast_lt_top (e+ν)))
      (ne_of_gt (ENat.natCast_lt_top e))
  · rw [← ENat.coe_toNat ht]
    simp only [← Nat.cast_add, ENat.coe_inj]
    omega

end LocalDensityMass.QuadraticDefect
