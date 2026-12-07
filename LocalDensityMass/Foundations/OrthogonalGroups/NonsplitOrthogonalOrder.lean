import LocalDensityMass.Foundations.OrthogonalGroups.NonsplitOrthogonalPairRecurrence
import LocalDensityMass.Foundations.OrthogonalGroups.NonsplitBinaryOrthogonalOrder

/-! Positive nonsplit even orders for the full quadratic group.
Every pair/complement and the binary norm-one vector are constructed internally.
Universal the characteristic-two isometry order criterion and retirement remain separate. -/
noncomputable section
open Module Submodule
open scoped BigOperators
universe u
namespace LocalDensityMass

private theorem nonsplitOrder_step (q : ℤ) (s : ℕ) :
    ((q^(s+1)-1)*(q^(s+2)+1)*q^(2*(s+1))) *
      (2*q^(s*(s+1))*(q^(s+1)+1) *
        ∏ j ∈ Finset.range s, (q^(2*(j+1))-1)) =
      2*q^((s+1)*(s+2))*(q^(s+2)+1) *
        ∏ j ∈ Finset.range (s+1), (q^(2*(j+1))-1) := by
  have hf : (q^(s+1)-1)*(q^(s+1)+1) = q^(2*(s+1))-1 := by
    rw [Nat.mul_comm 2 (s+1),pow_mul]
    ring
  have he : 2*(s+1)+s*(s+1) = (s+1)*(s+2) := by ring
  rw [Finset.prod_range_succ]
  calc
    _ = 2*(q^(2*(s+1))*q^(s*(s+1)))*(q^(s+2)+1) *
        (∏ j ∈ Finset.range s, (q^(2*(j+1))-1)) *
          ((q^(s+1)-1)*(q^(s+1)+1)) := by ring
    _ = _ := by rw [hf,← pow_add,he]; ring

private theorem positiveNonsplitOrder (k : Type u) [Field k] [Fintype k] [CharP k 2]
    (s : ℕ) : ∀ {V : Type u} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
      (Q : QuadraticForm k V) (hB : Q.polarBilin.Nondegenerate)
      (hdim : finrank k V = 2*(s+1))
      (hns : ¬ ClassicalCriteria.FiniteQuadraticOrders.IsSplit Q),
      (Nat.card (Quadratic.orthogonalGroup Q) : ℤ) =
        2*(Nat.card k : ℤ)^(s*(s+1))*((Nat.card k : ℤ)^(s+1)+1) *
          ∏ j ∈ Finset.range s, ((Nat.card k : ℤ)^(2*(j+1))-1) := by
  induction s with
  | zero =>
    intro V _ _ _ Q hB hdim hns
    have h := congrArg (fun n : ℕ => (n : ℤ))
      (nonsplit_binary_orthogonal_card Q hB (by simpa using hdim) hns)
    simpa using h
  | succ s ih =>
    intro V _ _ _ Q hB hdim hns
    obtain ⟨e,f,he,hf,hef,h⟩ := exists_nonsplit_orthogonal_pair_recurrence
      Q hB (s+2) hdim (by omega) hns
    let C := LinearMap.BilinForm.orthogonal Q.polarBilin (span k ({e,f} : Set V))
    change (Q.comp C.subtype).polarBilin.Nondegenerate ∧ _ at h
    rcases h with ⟨hCN,hCd,hnsC,hcard⟩
    have hdC : finrank k C = 2*(s+1) := by
      simpa only [show s+2-1 = s+1 by omega] using hCd
    simp only [show s+2-1 = s+1 by omega,
      show 2*(s+2)-2 = 2*(s+1) by omega] at hcard
    have hqp : 1 ≤ Nat.card k ^ (s+1) := by
      have hpos : 0 < Nat.card k ^ (s+1) := pow_pos Nat.card_pos _
      omega
    have hcZ := congrArg (fun n : ℕ => (n : ℤ)) hcard
    simp only [Nat.cast_mul,Nat.cast_sub hqp,Nat.cast_pow,Nat.cast_add,Nat.cast_one] at hcZ
    rw [ih (Q.comp C.subtype) hCN hdC hnsC] at hcZ
    exact hcZ.trans (nonsplitOrder_step (Nat.card k) s)

/-- The positive nonsplit even portion of the classical order
criterion. Same Q/full group/sign; regularity and all induction data
are internal, with no caller basis/pair/complement/orbit/count certificate. -/
theorem not_isSplit_orthogonal_card {k V : Type u} [Field k] [Fintype k] [CharP k 2]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (Q : QuadraticForm k V) (hQ : Quadratic.radical Q = ⊥)
    (r : ℕ) (hr : 0 < r) (hdim : finrank k V = 2*r)
    (hns : ¬ ClassicalCriteria.FiniteQuadraticOrders.IsSplit Q) :
    (Nat.card (Quadratic.orthogonalGroup Q) : ℤ) =
      2*(Nat.card k : ℤ)^(r*(r-1))*((Nat.card k : ℤ)^r-
        ClassicalCriteria.FiniteQuadraticOrders.sign Q) *
          ∏ j ∈ Finset.range (r-1), ((Nat.card k : ℤ)^(2*(j+1))-1) := by
  have hp : Even (finrank k V) := ⟨r,by omega⟩
  have hk := Quadratic.polar_kernel_eq_bot_of_even Q hQ hp
  have hrefl : LinearMap.BilinForm.IsRefl Q.polarBilin :=
    fun x y h => (QuadraticMap.polar_comm Q y x).trans h
  have hB := hrefl.nondegenerate_iff_separatingLeft.mpr
    (LinearMap.separatingLeft_iff_ker_eq_bot.mpr hk)
  cases r with
  | zero => omega
  | succ s =>
    have h := positiveNonsplitOrder k s Q hB hdim hns
    simpa only [Nat.add_sub_cancel,Nat.mul_comm,
      ClassicalCriteria.FiniteQuadraticOrders.sign,if_neg hns,sub_neg_eq_add] using h

end LocalDensityMass
namespace LocalDensityMass.BasedLattice
variable {A F κ : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CharZero A] [Field F] [Algebra A F] [IsFractionRing A F]
  [Field κ] [Fintype κ] [CharP κ 2] {n : ℕ}
  (L : BasedLattice A F n) (D : DyadicBase A κ)

/-- Closed full residual order at every positive even nonsplit
residual. The sign remains. No the characteristic-two isometry order criterion is needed. -/
theorem density_residualNonsplit_orthogonal_card (i : ℕ)
    (heven : L.residualDimension D i % 2 = 0)
    (hpos : 0 < L.residualDimension D i)
    (hns : letI := L.residualModule D i
      ¬ ClassicalCriteria.FiniteQuadraticOrders.IsSplit (L.residualQuadratic D i)) :
    letI := L.residualModule D i
    (Nat.card (L.residualOrthogonalGroup D i) : ℤ) =
      2*(Nat.card κ : ℤ)^((L.residualDimension D i/2)*(L.residualDimension D i/2-1))*
        ((Nat.card κ : ℤ)^(L.residualDimension D i/2)-
          ClassicalCriteria.FiniteQuadraticOrders.sign (L.residualQuadratic D i)) *
        ∏ j ∈ Finset.range (L.residualDimension D i/2-1),
          ((Nat.card κ : ℤ)^(2*(j+1))-1) := by
  letI := L.residualModule D i
  letI := L.residual_finiteDimensional D i
  have hd : finrank κ (L.Residual D i) = 2*(L.residualDimension D i/2) := by
    change L.residualDimension D i = _
    omega
  exact not_isSplit_orthogonal_card (L.residualQuadratic D i)
    (L.residual_quadratic_radical_eq_bot D i) _ (by omega) hd hns

end LocalDensityMass.BasedLattice
