import LocalDensityMass.Foundations.LatticeTheory.NormStepBalance
import LocalDensityMass.Lattice.PairingQuotientLength

/-! The norm-step dimension, with finite lengths before subtraction. -/
noncomputable section
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- Subtraction-free form of the source d_i=m_i+lambda_i-lambda_(i+1).
The intrinsic ranks and every finite quotient are supplied internally. -/
theorem normStep_dimension_balance (i : ℕ) :
    letI := L.normStepModule D i
    Module.finrank κ (L.NormStepQuotient D i) + (L.normCongruenceIndex D (i+1)).toNat =
      (∑ s∈L.jordanScales D, if i<s then L.jordanRank D s else 0) +
        (L.normCongruenceIndex D i).toNat := by
  classical
  letI := L.normStepModule D i
  let J := L.jordanAssembly D.uniformizer D.uniformizer_irreducible
  let a := fun r => ∑ s∈L.jordanScales D, L.jordanRank D s * (r-s)
  let lo := ∑ s∈L.jordanScales D, if s ≤ i then L.jordanRank D s else 0
  let hi := ∑ s∈L.jordanScales D, if i<s then L.jordanRank D s else 0
  have hr : (∑ s∈L.jordanScales D,L.jordanRank D s)=n := by
    rw [L.jordanScales_eq D J.toFiniteModularAssembly]
    change (∑ s∈Finset.univ.image J.scale,L.jordanRank D s)=n
    rw [Finset.sum_image (fun x _ y _ h => J.scale_injective h)]
    simp_rw [L.jordanRank_eq_block D J]
    have h := J.decomposition.assembly.finrank_eq
    rw [Module.finrank_pi_fintype] at h
    simpa only [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] using h
  have htotal : lo+hi=n := by
    rw [← hr]
    dsimp only [lo,hi]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s hs
    by_cases h : s ≤ i
    · simp [h,show ¬ i<s by omega]
    · simp [h,show i<s by omega]
  have ha : a (i+1)=a i+lo := by
    dsimp only [a,lo]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s hs
    by_cases h : s ≤ i
    · rw [show i+1-s=(i-s)+1 by omega,mul_add,mul_one,if_pos h]
    · simp only [if_neg h,Nat.sub_eq_zero_of_le (show i+1 ≤ s by omega),
        Nat.sub_eq_zero_of_le (show i ≤ s by omega),mul_zero,add_zero]
  have hb := L.normStep_length_balance D i
  rw [L.pairingQuotient_length_intrinsic D i,
    L.pairingQuotient_length_intrinsic D (i+1),
    ← ENat.coe_toNat (L.normCongruenceIndex_ne_top D i),
    ← ENat.coe_toNat (L.normCongruenceIndex_ne_top D (i+1))] at hb
  have hbNat : Module.finrank κ (L.NormStepQuotient D i) +
      (L.normCongruenceIndex D (i+1)).toNat+a (i+1) =
      n+(L.normCongruenceIndex D i).toNat+a i := by
    exact_mod_cast hb
  change Module.finrank κ (L.NormStepQuotient D i) +
    (L.normCongruenceIndex D (i+1)).toNat=hi+(L.normCongruenceIndex D i).toNat
  omega

/-- The norm-step dimension. Its natural subtraction is justified
by the preceding additive equality, not a caller numerical inequality. -/
theorem normStep_dimension_eq (i : ℕ) :
    letI := L.normStepModule D i
    Module.finrank κ (L.NormStepQuotient D i) =
      (∑ s∈L.jordanScales D, if i<s then L.jordanRank D s else 0) +
        (L.normCongruenceIndex D i).toNat - (L.normCongruenceIndex D (i+1)).toNat := by
  letI := L.normStepModule D i
  have h := L.normStep_dimension_balance D i
  omega
end LocalDensityMass.BasedLattice
