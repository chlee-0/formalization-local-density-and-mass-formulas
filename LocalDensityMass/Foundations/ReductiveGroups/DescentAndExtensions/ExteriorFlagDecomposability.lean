import TauCeti.LinearAlgebra.ExteriorPower.Decomposable

/-! # The converse exterior contraction criterion

Uses the public API of TauCeti's `exteriorPower` namespace.
-/

open Module exteriorPower

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.ExteriorFlagContraction

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [IsReflexive R M] {n : ℕ}

/-- The contraction equations vanish on every decomposable exterior vector of positive degree. -/
theorem contract_mul_eq_zero_of_mem_range_ιMulti (θ : ⋀[R]^(n + 1) M)
    (hθ : θ ∈ Set.range (exteriorPower.ιMulti R (n + 1))) (η : ⋀[R]^n (Dual R M)) :
    ExteriorAlgebra.ι R (contract R M n η θ) * (θ : ExteriorAlgebra R M) = 0 := by
  obtain ⟨v, rfl⟩ := hθ
  simpa only [exteriorPower.ιMulti_apply_coe] using exteriorPower.ι_contract_mul_ιMulti_eq_zero η v

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.ExteriorFlagContraction

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.ExteriorFlagDecomposability

section ExteriorCoordinates

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {n : ℕ}
variable {I : Type*} [LinearOrder I] (b : Basis I R M)

/-- If wedging on the right by a basis vector gives zero, coordinates whose
index set omits that vector vanish. -/
theorem basis_repr_eq_zero_of_mul_ι_eq_zero (θ : ⋀[R]^n M) {i : I}
    (hi : (θ : ExteriorAlgebra R M) * ExteriorAlgebra.ι R (b i) = 0)
    {t : Set.powersetCard I n} (hit : i ∉ t.val) : (b.exteriorPower n).repr θ t = 0 :=
  exteriorPower.basis_repr_eq_zero_of_mul_ι_eq_zero b θ hi hit

/-- If the coordinate functional kills every contraction, the coordinates
whose index sets contain that functional's index vanish. -/
theorem basis_repr_eq_zero_of_coord_contract_eq_zero [IsReflexive R M] (θ : ⋀[R]^(n + 1) M)
    {j : I} (hj : ∀ η : ⋀[R]^n (Dual R M), b.coord j (contract R M n η θ) = 0)
    {t : Set.powersetCard I (n + 1)} (hjt : j ∈ t.val) :
    (b.exteriorPower (n + 1)).repr θ t = 0 :=
  exteriorPower.basis_repr_eq_zero_of_coord_contract_eq_zero b θ hj hjt

end ExteriorCoordinates

section Field

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {r : ℕ}

/-- A positive-degree vector with at most one nonzero exterior basis coordinate is pure. -/
theorem mem_range_ιMulti_of_subsingleton_support_repr {I : Type*} [LinearOrder I]
    (b : Basis I K V) (θ : ⋀[K]^(r + 1) V)
    (h : (((b.exteriorPower (r + 1)).repr θ).support :
      Set (Set.powersetCard I (r + 1))).Subsingleton) :
    θ ∈ Set.range (ιMulti K (r + 1)) :=
  exteriorPower.mem_range_ιMulti_of_subsingleton_support_repr b θ h

variable [FiniteDimensional K V]

/-- The contraction equations cut out the decomposable vectors of positive exterior degree. -/
theorem mem_range_ιMulti_iff_forall_contract_mul_eq_zero (θ : ⋀[K]^(r + 1) V) :
    θ ∈ Set.range (ιMulti K (r + 1)) ↔
      ∀ η : ⋀[K]^r (Dual K V),
        ExteriorAlgebra.ι K (contract K V r η θ) * (θ : ExteriorAlgebra K V) = 0 :=
  exteriorPower.mem_range_ιMulti_iff_forall_ι_contract_mul_eq_zero θ

end Field

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.ExteriorFlagDecomposability
