import LocalDensityMass.Foundations.ReductiveGroups.DescentAndExtensions.DiagonalizableCrossedHom
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.GroupTheory.OrderOfElement

/-! # Crossed homomorphisms into stable closed subgroups of `Ga_χ` (background for Milne 17.61)

Let `D(X) = Spec R[X]` act on `Ga = Spec R[t]` through a character `χ : X`, i.e. by the coaction
`ρ_χ : R[t] → R[t][X]`, `t ↦ single χ t`. A closed subscheme `N ⊆ Ga` with ideal `J` is
`D(X)`-stable when `ρ_χ` maps `J` coefficientwise into `J` (`IsStableIdeal`). In Milne,
Algebraic Groups, Theorem 16.21, the factors of the normal series of a trigonalizable group
are such subgroups `N ⊆ Ga` (possibly non-smooth, e.g. `α_{p^e}`), and the proof of 16.27 uses
`H¹(D, N) = 0` (Proposition 15.3).

* `monomial_mem_of_isStableIdeal`: if `n ↦ χ ^ n` is injective, every monomial component of an
  element of a stable ideal lies in the ideal.
* `coeff_of_sub_one_pow`: the `χ ^ n`-coefficient of `(of χ - 1) ^ n` is `1`.
* `eval_eq_zero_of_isStableIdeal`: if `t ↦ c (χ - 1)` kills a stable `J`, then `c ∈ N(R)`.
* `stableCrossedHom_principal`: a `(χ, 1)`-skew-primitive `f` (a crossed homomorphism
  `D(X) → Ga_χ`, crossed homomorphism theorem) with values in `N` is `c • (of χ - 1)` with `c ∈ N(R)`, when `χ = 1` or
  `χ` has infinite order: `H¹(D(X), N) = 0` with the principal element in `N`.
* `stableCrossedHom_principal_points`: the same on points of `D(X)` in all commutative
  `R`-algebras.
* `eq_one_or_injective_pow`, `stableCrossedHom_principal_of_isMulTorsionFree`: for a torsion-free
  commutative group `X` (the character group of a torus) every `χ` qualifies.

`R` is an arbitrary commutative ring and `X` an arbitrary commutative monoid. Characters of
finite order `> 1` are not covered; for a torus every nontrivial character has infinite order.
-/

open MonoidAlgebra TensorProduct Coalgebra

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761

universe u v

variable {R : Type u} {X : Type v} [CommRing R] [CommMonoid X]

/-- The coaction of `D(X)` on `Ga` through the character `χ`: `t ↦ single χ t`. -/
noncomputable def gaCoaction (χ : X) : Polynomial R →ₐ[R] MonoidAlgebra (Polynomial R) X :=
  Polynomial.aeval (single χ (Polynomial.X : Polynomial R))

/-- The ideal `J` of `R[t]` defines a `D(X)`-stable closed subscheme of `Ga_χ`. -/
def IsStableIdeal (χ : X) (J : Ideal (Polynomial R)) : Prop :=
  ∀ j ∈ J, ∀ x : X, ((gaCoaction χ) j).coeff x ∈ J

theorem gaCoaction_monomial (χ : X) (n : ℕ) (a : R) :
    gaCoaction χ (Polynomial.monomial n a) = single (χ ^ n) (Polynomial.monomial n a) := by
  rw [gaCoaction, Polynomial.aeval_monomial, single_pow, MonoidAlgebra.coe_algebraMap,
    Function.comp_apply, single_mul_single, one_mul, Polynomial.algebraMap_apply,
    Algebra.algebraMap_self, RingHom.id_apply, ← Polynomial.C_mul_X_pow_eq_monomial]

theorem gaCoaction_coeff_pow (χ : X) (hχ : Function.Injective fun n : ℕ => χ ^ n)
    (j : Polynomial R) (n : ℕ) :
    ((gaCoaction χ) j).coeff (χ ^ n) = Polynomial.monomial n (j.coeff n) := by
  classical
  conv_lhs => rw [j.as_sum_support]
  rw [map_sum, coeff_sum, Finsupp.finsetSum_apply]
  simp_rw [gaCoaction_monomial, coeff_single, Finsupp.single_apply]
  have hiff : ∀ k : ℕ, (χ ^ k = χ ^ n) ↔ (k = n) := fun k => hχ.eq_iff
  simp_rw [hiff]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Polynomial.notMem_support_iff.mp h, map_zero]

/-- For a character of infinite order, a stable ideal contains the monomial components of its
elements. -/
theorem monomial_mem_of_isStableIdeal {χ : X} (hχ : Function.Injective fun n : ℕ => χ ^ n)
    {J : Ideal (Polynomial R)} (hJ : IsStableIdeal χ J) {j : Polynomial R} (hj : j ∈ J)
    (n : ℕ) : Polynomial.monomial n (j.coeff n) ∈ J := by
  rw [← gaCoaction_coeff_pow χ hχ]
  exact hJ j hj (χ ^ n)

/-- The `χ ^ n`-coefficient of `(of χ - 1) ^ n` is `1` when `χ` has infinite order. -/
theorem coeff_of_sub_one_pow {χ : X} (hχ : Function.Injective fun n : ℕ => χ ^ n) (n : ℕ) :
    ((of R X χ - 1) ^ n).coeff (χ ^ n) = 1 := by
  classical
  have hterm : ∀ m : ℕ, (of R X χ) ^ m * (-1 : MonoidAlgebra R X) ^ (n - m) *
      ((n.choose m : ℕ) : MonoidAlgebra R X) =
        single (χ ^ m) ((-1 : R) ^ (n - m) * (n.choose m : R)) := by
    intro m
    have h1 : (-1 : MonoidAlgebra R X) ^ (n - m) * ((n.choose m : ℕ) : MonoidAlgebra R X) =
        algebraMap R (MonoidAlgebra R X) ((-1 : R) ^ (n - m) * (n.choose m : R)) := by
      simp [map_mul, map_pow, map_neg, map_one, map_natCast]
    rw [mul_assoc, h1, ← map_pow, of_apply, MonoidAlgebra.coe_algebraMap, Function.comp_apply,
      single_mul_single, mul_one, Algebra.algebraMap_self, RingHom.id_apply, one_mul]
  rw [sub_eq_add_neg, add_pow]
  simp_rw [hterm]
  rw [coeff_sum, Finsupp.finsetSum_apply]
  simp_rw [coeff_single, Finsupp.single_apply]
  have hiff : ∀ k : ℕ, (χ ^ k = χ ^ n) ↔ (k = n) := fun k => hχ.eq_iff
  simp_rw [hiff]
  rw [Finset.sum_ite_eq']
  simp

/-- **Values in a stable subgroup.** If `t ↦ c (of χ - 1)` kills a stable ideal `J` and `χ` has
infinite order, then `c` is an `R`-point of `N = V(J)`. -/
theorem eval_eq_zero_of_isStableIdeal {χ : X} (hχ : Function.Injective fun n : ℕ => χ ^ n)
    {J : Ideal (Polynomial R)} (hJ : IsStableIdeal χ J) (c : R)
    (hN : ∀ j ∈ J, Polynomial.aeval (c • (of R X χ - 1)) j = 0) :
    ∀ j ∈ J, j.eval c = 0 := by
  intro j hj
  have hmon : ∀ n, j.coeff n * c ^ n = 0 := by
    intro n
    have h := hN _ (monomial_mem_of_isStableIdeal hχ hJ hj n)
    rw [Polynomial.aeval_monomial, smul_pow, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
      one_mul, smul_smul] at h
    have h' := congrArg (fun a : MonoidAlgebra R X => a.coeff (χ ^ n)) h
    simp only [coeff_smul, Finsupp.smul_apply, coeff_of_sub_one_pow hχ, smul_eq_mul, mul_one,
      coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at h'
    exact h'
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  exact Finset.sum_eq_zero fun n _ => hmon n

/-- **Milne 15.3 for stable closed subgroups of `Ga_χ`.** A `(χ, 1)`-skew-primitive `f ∈ R[X]`
(a crossed homomorphism `D(X) → Ga_χ`) with values in the stable closed subgroup `N = V(J)` is
principal with principal element in `N(R)`, provided `χ = 1` or `χ` has infinite order. -/
theorem stableCrossedHom_principal {χ : X}
    (hχ : χ = 1 ∨ Function.Injective fun n : ℕ => χ ^ n)
    {J : Ideal (Polynomial R)} (hJ : IsStableIdeal χ J) {f : MonoidAlgebra R X}
    (hf : IsSkewPrimitiveElem R (of R X χ) 1 f)
    (hN : ∀ j ∈ J, Polynomial.aeval f j = 0) :
    ∃ c : R, f = c • (of R X χ - 1) ∧ ∀ j ∈ J, j.eval c = 0 := by
  have hm : f ∈ R ∙ (of R X χ - of R X 1) := by
    rw [← skewPrimitive_of_of, mem_skewPrimitive, map_one]; exact hf
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hm
  rw [map_one] at hc
  rcases hχ with rfl | hχ
  · have hf0 : f = 0 := by rw [← hc, map_one, sub_self, smul_zero]
    refine ⟨0, by rw [hf0, zero_smul], fun j hj => ?_⟩
    have h := hN j hj
    rw [hf0, ← map_zero (algebraMap R (MonoidAlgebra R X)),
      Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval] at h
    have h' := congrArg (fun a : MonoidAlgebra R X => a.coeff 1) h
    simpa [MonoidAlgebra.coe_algebraMap] using h'
  · refine ⟨c, hc.symm, eval_eq_zero_of_isStableIdeal hχ hJ c ?_⟩
    rw [hc]; exact hN

/-- **Points form.** A crossed homomorphism `D(X) → Ga_χ` (cocycle law on all points) whose
values on all points lie in the stable closed subgroup `N = V(J)` is principal with principal
element in `N(R)`. -/
theorem stableCrossedHom_principal_points {χ : X}
    (hχ : χ = 1 ∨ Function.Injective fun n : ℕ => χ ^ n)
    {J : Ideal (Polynomial R)} (hJ : IsStableIdeal χ J) (f : MonoidAlgebra R X)
    (hcoc : ∀ (A : Type (max u v)) [CommRing A] [Algebra R A]
        (g g' : WithConv (MonoidAlgebra R X →ₐ[R] A)),
        (g * g').ofConv f = g.ofConv f + g.ofConv (of R X χ) * g'.ofConv f)
    (hval : ∀ (A : Type (max u v)) [CommRing A] [Algebra R A]
        (g : MonoidAlgebra R X →ₐ[R] A), ∀ j ∈ J, Polynomial.aeval (g f) j = 0) :
    ∃ c : R, (∀ j ∈ J, j.eval c = 0) ∧
      ∀ (A : Type*) [CommRing A] [Algebra R A] (g : MonoidAlgebra R X →ₐ[R] A),
        g f = algebraMap R A c * (g (of R X χ) - 1) := by
  obtain ⟨c₀, hc₀⟩ := (crossedHom_iff χ f).mp hcoc
  have hf : IsSkewPrimitiveElem R (of R X χ) 1 f := by
    rw [hc₀, ← map_one (of R X)]
    exact (isSkewPrimitiveElem_of_sub_of χ 1).smul c₀
  have hN : ∀ j ∈ J, Polynomial.aeval f j = 0 := fun j hj => by
    simpa using hval (MonoidAlgebra R X) (AlgHom.id R _) j hj
  obtain ⟨c, hc, hcN⟩ := stableCrossedHom_principal hχ hJ hf hN
  refine ⟨c, hcN, fun A _ _ g => ?_⟩
  rw [hc, map_smul, map_sub, map_one, Algebra.smul_def]

section TorsionFree

variable {X : Type v} [CommGroup X]

/-- In a torsion-free commutative group every element is `1` or of infinite order. -/
theorem eq_one_or_injective_pow [IsMulTorsionFree X] (χ : X) :
    χ = 1 ∨ Function.Injective fun n : ℕ => χ ^ n := by
  by_cases h : χ = 1
  · exact Or.inl h
  · refine Or.inr (injective_pow_iff_not_isOfFinOrder.mpr fun hfin => h ?_)
    obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
    exact IsMulTorsionFree.eq_of_pow_eq_pow_of_commute hn.ne' (Commute.one_right χ)
      (by simpa using hpow)

/-- **Torus form.** For a torsion-free commutative group `X`, every crossed homomorphism
`D(X) → Ga_χ` with values in a stable closed subgroup `N = V(J)` is principal with principal
element in `N(R)`. -/
theorem stableCrossedHom_principal_of_isMulTorsionFree [IsMulTorsionFree X] {χ : X}
    {J : Ideal (Polynomial R)} (hJ : IsStableIdeal χ J) {f : MonoidAlgebra R X}
    (hf : IsSkewPrimitiveElem R (of R X χ) 1 f)
    (hN : ∀ j ∈ J, Polynomial.aeval f j = 0) :
    ∃ c : R, f = c • (of R X χ - 1) ∧ ∀ j ∈ J, j.eval c = 0 :=
  stableCrossedHom_principal (eq_one_or_injective_pow χ) hJ hf hN

end TorsionFree

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761
