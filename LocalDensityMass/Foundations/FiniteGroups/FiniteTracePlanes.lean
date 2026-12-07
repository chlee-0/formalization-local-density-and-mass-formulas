import LocalDensityMass.Foundations.OrthogonalGroups.FiniteTraceBinaryPlane

/-! Finite products of the literal binary-plane absolute-trace sum. -/
noncomputable section
open scoped BigOperators
universe u v
namespace LocalDensityMass.FiniteTrace
variable (k : Type u) [Field k] [Fintype k] [CharP k 2]
variable {I : Type v} [Fintype I]
local instance : DecidableEq k := Classical.decEq k
local instance : DecidableEq I := Classical.decEq I

private theorem character_sum (f : I → k) :
    character k (∑ i, f i) = ∏ i, character k (f i) := by
  simpa only [AddChar.toAddMonoidHom_apply, toMul_sum, toMul_ofMul] using
    congrArg Additive.toMul (map_sum (character k).toAddMonoidHom f Finset.univ)

/-- Every nonzero scalar has the same phase on any finite family of planes. -/
theorem sum_planes_of_ne_zero (a b : I → k) (t : k) (ht : t ≠ 0) :
    ∑ x : I → k, ∑ y : I → k,
      character k (t * ∑ i, (a i * (x i) ^ 2 + x i * y i + b i * (y i) ^ 2)) =
        (Nat.card k : ℂ) ^ Fintype.card I * character k (∑ i, a i * b i) := by
  classical
  calc
    (∑ x : I → k, ∑ y : I → k,
        character k (t * ∑ i, (a i * (x i) ^ 2 + x i * y i + b i * (y i) ^ 2))) =
        ∑ x : I → k, ∑ y : I → k,
          ∏ i, character k (t * (a i * (x i) ^ 2 + x i * y i + b i * (y i) ^ 2)) := by
      apply Finset.sum_congr rfl
      intro x hx
      apply Finset.sum_congr rfl
      intro y hy
      rw [Finset.mul_sum, character_sum]
    _ = ∏ i : I, ∑ x : k, ∑ y : k,
        character k (t * (a i * x ^ 2 + x * y + b i * y ^ 2)) := by
      have hinner (x : I → k) :
          (∑ y : I → k, ∏ i,
            character k (t * (a i * (x i) ^ 2 + x i * y i + b i * (y i) ^ 2))) =
              ∏ i, ∑ y : k,
                character k (t * (a i * (x i) ^ 2 + x i * y + b i * y ^ 2)) :=
        (Fintype.prod_sum (fun (i : I) (y : k) =>
          character k (t * (a i * (x i) ^ 2 + x i * y + b i * y ^ 2)))).symm
      simp_rw [hinner]
      exact (Fintype.prod_sum (fun (i : I) (x : k) =>
        ∑ y : k, character k (t * (a i * x ^ 2 + x * y + b i * y ^ 2)))).symm
    _ = ∏ i : I, (Nat.card k : ℂ) * character k (a i * b i) := by
      apply Finset.prod_congr rfl
      intro i hi
      exact sum_binary_of_ne_zero k (a i) (b i) t ht
    _ = (Nat.card k : ℂ) ^ Fintype.card I * character k (∑ i, a i * b i) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← character_sum]

/-- At zero scalar the coefficient-function domain has q to the 2|I| points. -/
theorem sum_planes (a b : I → k) (t : k) :
    ∑ x : I → k, ∑ y : I → k,
      character k (t * ∑ i, (a i * (x i) ^ 2 + x i * y i + b i * (y i) ^ 2)) =
        if t = 0 then (Nat.card k : ℂ) ^ (2 * Fintype.card I) else
          (Nat.card k : ℂ) ^ Fintype.card I * character k (∑ i, a i * b i) := by
  classical
  by_cases ht : t = 0
  · subst t
    simp only [zero_mul, AddChar.map_zero_eq_one, if_pos rfl, ite_true, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one, Fintype.card_fun, Nat.cast_pow,
      Nat.card_eq_fintype_card]
    rw [← pow_add, ← two_mul]
  · simpa only [if_neg ht] using sum_planes_of_ne_zero k a b t ht

end LocalDensityMass.FiniteTrace
