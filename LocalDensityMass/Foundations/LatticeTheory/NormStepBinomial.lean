import LocalDensityMass.Foundations.AffineGeometry.Morphisms.NormStepDimension
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring

namespace LocalDensityMass
/-- Arithmetic comparison for the nonnegative norm-step quotient dimension.
No caller lattice certificate is intended: the application must supply hd. -/
private theorem signed_binomial_step (m a b : ℕ)
    (hab : a ≤ b + 1) (hba : b ≤ a + 1) (hd : b ≤ m + a) :
    ((m+a-b).choose 2 : ℤ) =
      (m.choose 2 : ℤ)+(m:ℤ)*((a:ℤ)-(b:ℤ))+((b-a:ℕ):ℤ) := by
  have hc : a = b + 1 ∨ a = b ∨ b = a + 1 := by omega
  rcases hc with h | h | h
  · have hx : m+a-b = m+1 := by omega
    have hy : b-a = 0 := by omega
    have hz : (a:ℤ)-(b:ℤ) = 1 := by omega
    rw [hx,hy,hz]
    have hh := Nat.choose_succ_succ' m 1
    simp only [Nat.choose_one_right] at hh
    rw [hh,Nat.cast_add,Nat.cast_zero]
    ring
  · subst b
    simp
  · have hm : 1 ≤ m := by omega
    have hx : m+a-b = m-1 := by omega
    have hy : b-a = 1 := by omega
    have hz : (a:ℤ)-(b:ℤ) = -1 := by omega
    rw [hx,hy,hz]
    have hh := Nat.choose_succ_succ' (m-1) 1
    rw [Nat.sub_add_cancel hm] at hh
    simp only [Nat.choose_one_right] at hh
    have hh' : (m.choose 2:ℤ) = ((m-1:ℕ):ℤ)+((m-1).choose 2:ℤ) := by
      exact_mod_cast hh
    have hm' : ((m-1:ℕ):ℤ) = (m:ℤ)-1 := by omega
    rw [hm'] at hh'
    rw [hh']
    ring
end LocalDensityMass

noncomputable section
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- Signed binomial expansion of the norm-step quotient dimension.
Its nonnegative subtraction and adjacent index bounds are supplied internally. -/
theorem normStep_dimension_binomial (i : ℕ) :
    letI := L.normStepModule D i
    ((Module.finrank κ (L.NormStepQuotient D i)).choose 2 : ℤ) =
      ((∑ s∈L.jordanScales D,if i<s then L.jordanRank D s else 0).choose 2 : ℤ) +
      (∑ s∈L.jordanScales D,if i<s then (L.jordanRank D s : ℤ) else 0) *
        (((L.normCongruenceIndex D i).toNat : ℤ) -
          ((L.normCongruenceIndex D (i+1)).toNat : ℤ)) +
      (((L.normCongruenceIndex D (i+1)).toNat -
        (L.normCongruenceIndex D i).toNat : ℕ) : ℤ) := by
  classical
  letI := L.normStepModule D i
  let m := ∑ s∈L.jordanScales D,if i<s then L.jordanRank D s else 0
  let a := (L.normCongruenceIndex D i).toNat
  let b := (L.normCongruenceIndex D (i+1)).toNat
  have hv := L.normCongruenceIndex_toNat_variation D i
  rw [abs_le] at hv
  have hab : a≤b+1 := by dsimp only [a,b];omega
  have hba : b≤a+1 := by dsimp only [a,b];omega
  have hd : b≤m+a := by
    have h := L.normStep_dimension_balance D i
    change Module.finrank κ (L.NormStepQuotient D i)+b=m+a at h
    omega
  have h := signed_binomial_step m a b hab hba hd
  rw [L.normStep_dimension_eq D i]
  simpa only [m,a,b,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero] using h
end LocalDensityMass.BasedLattice
