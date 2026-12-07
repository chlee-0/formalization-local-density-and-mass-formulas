import LocalDensityMass.Foundations.OrthogonalGroups.FiniteTraceBinarySplit
import LocalDensityMass.Foundations.FiniteGroups.FiniteTraceNonzero
import LocalDensityMass.Foundations.FiniteGroups.FiniteTraceComplement
import LocalDensityMass.Foundations.GroupSchemes.SingularPartnerCount
import LocalDensityMass.Lattice.HyperbolicComplementSplit

/-! Splitness from the canonical Gauss sum in every even dimension.
Induction uses singular pairs and their true polar complements. -/
noncomputable section
open scoped BigOperators

namespace LocalDensityMass.FiniteTrace

universe u
variable {k : Type u} [Field k] [Fintype k] [CharP k 2]

/-- A positive canonical Gauss sum forces splitness, including rank zero.
The vector space is generalized so induction applies to its complement. -/
theorem isSplit_of_sum_quadratic (r : ℕ) :
    ∀ {V : Type u} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
      (Q : QuadraticForm k V) (hB : Q.polarBilin.Nondegenerate)
      (hdim : Module.finrank k V = 2 * r),
      (letI : Fintype V := Module.fintypeOfFintype (Module.finBasis k V)
       (∑ v : V, character k (Q v)) = (Nat.card k : ℂ) ^ r) →
        ClassicalCriteria.FiniteQuadraticOrders.IsSplit Q := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro V _ _ _ Q hB hdim hsum
    classical
    letI : Fintype V := Module.fintypeOfFintype (Module.finBasis k V)
    cases r with
    | zero =>
      refine ⟨⊥, by simp [hdim], ?_⟩
      intro v
      have hv : (v : V) = 0 := (Submodule.mem_bot k).mp v.property
      rw [hv, Q.map_zero]
    | succ r =>
      by_cases hr : r = 0
      · subst r
        have hdim2 : Module.finrank k V = 2 := by simpa using hdim
        exact (isSplit_iff_sum_quadratic_finrank_two Q hB hdim2).mpr
          (by simpa only [Nat.zero_add, pow_one] using hsum)
      · have hr2 : 2 ≤ r + 1 := by omega
        obtain ⟨e, he, hqe⟩ := exists_nonzero_quadratic_zero Q hB (r + 1) hdim hr2
        obtain ⟨f, hqf, hef⟩ := nondegenerate_exists_singularPartner Q hB e he hqe
        let C := LinearMap.BilinForm.orthogonal Q.polarBilin
          (Submodule.span k ({e,f} : Set V))
        obtain ⟨_, _, hCN, hCd⟩ :=
          Quadratic.nondegenerate_polarPair_stabilizer_equiv Q hB e f hef
        change (Q.comp C.subtype).polarBilin.Nondegenerate at hCN
        change Module.finrank k C + 2 = Module.finrank k V at hCd
        have hdimC : Module.finrank k C = 2 * r := by omega
        letI : Fintype C := Module.fintypeOfFintype (Module.finBasis k C)
        have hfac := sum_quadratic_hyperbolicComplement Q hB e f hqe hqf hef
          (1 : k) one_ne_zero
        simp only [one_mul] at hfac
        have hq : (Nat.card k : ℂ) ≠ 0 := by
          have hn := Finite.one_lt_card (α := k)
          exact_mod_cast (by omega : Nat.card k ≠ 0)
        have hsumC : (∑ c : C, character k ((Q.comp C.subtype) c)) =
            (Nat.card k : ℂ) ^ r := by
          change (∑ c : C, character k (Q (c : V))) = _
          apply mul_left_cancel₀ hq
          calc
            (Nat.card k : ℂ) * (∑ c : C, character k (Q (c : V))) =
                ∑ v : V, character k (Q v) := hfac.symm
            _ = (Nat.card k : ℂ) ^ (r + 1) := hsum
            _ = (Nat.card k : ℂ) * (Nat.card k : ℂ) ^ r := by
              rw [pow_succ, mul_comm]
        have hsplitC := ih r (Nat.lt_succ_self r) (Q.comp C.subtype) hCN hdimC hsumC
        exact (isSplit_iff_hyperbolicComplement Q hB (r + 1) hdim e f hqe hqf hef).mpr
          hsplitC

/-- Coordinate-free split/positive Gauss-sum characterization on the same form.
All even dimensions, including zero, are retained. -/
theorem isSplit_iff_sum_quadratic {V : Type u} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (Q : QuadraticForm k V)
    (hB : Q.polarBilin.Nondegenerate) (r : ℕ)
    (hdim : Module.finrank k V = 2 * r) :
    letI : Fintype V := Module.fintypeOfFintype (Module.finBasis k V)
    ClassicalCriteria.FiniteQuadraticOrders.IsSplit Q ↔
      (∑ v : V, character k (Q v)) = (Nat.card k : ℂ) ^ r := by
  classical
  letI : Fintype V := Module.fintypeOfFintype (Module.finBasis k V)
  constructor
  · intro hsplit
    simpa only [one_mul] using
      sum_quadratic_of_isSplit Q hB r hdim hsplit (1 : k) one_ne_zero
  · exact isSplit_of_sum_quadratic r Q hB hdim

end LocalDensityMass.FiniteTrace
