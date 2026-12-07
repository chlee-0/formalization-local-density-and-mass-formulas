import LocalDensityMass.Foundations.OrthogonalGroups.BinaryRadical

/-! The common odd-depth square-error argument in Lemma 7.2. -/
noncomputable section

namespace LocalDensityMass.QuadraticDefect

variable {A F κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
    [Field κ] [Fintype κ] [CharP κ 2]
variable (D : DyadicBase A κ)

local notation "π" => D.uniformizer
local notation "e" => D.ramificationIndex
local notation "val" => IsDiscreteValuationRing.addVal A

/-- An exact odd square error at a unit witness gives the all-field defect. -/
theorem exponent_eq_of_unit_square_error_odd_depth
    (x : A) (u : Aˣ) (s : ℕ) (hs : s < 2*e) (ho : s % 2 = 1)
    (herr : val (x-(u : A)^2) = (s : ℕ∞)) :
    exponent (A := A) π D.uniformizer_irreducible (algebraMap A F x) = (s : ℕ∞) := by
  let η := (x-(u : A)^2)*(↑u⁻¹ : A)^2
  have hη : val η = (s : ℕ∞) := by
    dsimp [η]
    rw [IsDiscreteValuationRing.addVal_mul, herr,
      IsDiscreteValuationRing.addVal_pow,
      IsDiscreteValuationRing.addVal_eq_zero_iff.mpr u⁻¹.isUnit]
    simp
  have hx : x = (1+η)*(u : A)^2 := by
    dsimp [η]
    calc
      x = (u : A)^2 + (x-(u : A)^2)*((↑u⁻¹ : A)*(u : A))^2 := by
        rw [Units.inv_mul]; ring
      _ = _ := by ring
  have huF : algebraMap A F (u : A) ≠ 0 :=
    (u.isUnit.map (algebraMap A F)).ne_zero
  rw [hx, map_mul, map_pow,
    exponent_square_mul π D.uniformizer_irreducible _ _ huF]
  exact exponent_one_add_of_odd_depth (F := F) D η s hη hs ho

/-- Once the error is at least the odd source depth, equality of its
valuation with that depth is equivalent to equality of the all-field defect. -/
theorem exponent_eq_odd_depth_iff_unit_square_error
    (x : A) (hx : IsUnit x) (u : Aˣ) (s : ℕ)
    (hs : s < 2*e) (ho : s % 2 = 1) (herr : π^s ∣ x-(u : A)^2) :
    exponent (A := A) π D.uniformizer_irreducible (algebraMap A F x) = (s : ℕ∞) ↔
      val (x-(u : A)^2) = (s : ℕ∞) := by
  constructor
  · intro hdef
    by_contra hne
    have hge : (s : ℕ∞) ≤ val (x-(u : A)^2) := by
      rw [← D.uniformizer_irreducible.addVal_pow]
      exact IsDiscreteValuationRing.addVal_le_iff_dvd.mpr herr
    have hlt : (s : ℕ∞) < val (x-(u : A)^2) :=
      lt_of_le_of_ne hge (Ne.symm hne)
    have hnext : ((s+1 : ℕ) : ℕ∞) ≤ val (x-(u : A)^2) := by
      by_cases ht : val (x-(u : A)^2) = ⊤
      · rw [ht]; exact le_top
      · rw [← ENat.coe_toNat ht] at hlt ⊢
        exact_mod_cast (show s+1 ≤ (val (x-(u : A)^2)).toNat by exact_mod_cast hlt)
    have hdvd : π^(s+1) ∣ x-(u : A)^2 := by
      apply IsDiscreteValuationRing.addVal_le_iff_dvd.mp
      rw [D.uniformizer_irreducible.addVal_pow]
      exact hnext
    have hb := le_exponent_of_integral_error_unit (F := F) D x hx (u : A) (s+1) hdvd
    rw [hdef] at hb
    exact (Nat.not_succ_le_self s) (by exact_mod_cast hb)
  · exact exponent_eq_of_unit_square_error_odd_depth (F := F) D x u s hs ho

end LocalDensityMass.QuadraticDefect
