import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.RingTheory.Bialgebra.Convolution
import Mathlib.RingTheory.Coalgebra.Primitive
import Mathlib.Tactic.LinearCombination

/-! # Crossed homomorphisms from a diagonalizable group to `Ga_χ` (background for Milne 17.61)

Let `D(X) = Spec R[X]` act on `Ga` through a character `χ : X`. A crossed homomorphism
`f : D(X) → Ga_χ` (cocycle law `f (g g') = f g + χ(g) f g'`) is given by its value `f ∈ R[X]` on
the universal point, and the cocycle law says that `f` is `(χ, 1)`-skew-primitive:
`comul f = χ ⊗ f + f ⊗ 1`. We compute all skew-primitive elements between group-like elements
of a monoid algebra:

* `skewPrimitive_of_of`: `skewPrimitive R (of χ) (of ψ) = R ∙ (of χ - of ψ)`. For `χ = ψ`
  this is `⊥`: a monoid algebra has no nonzero `(χ, χ)`-skew-primitive elements (in particular
  no nonzero primitive elements, so `Hom(D(X), Ga) = 0`).
* `crossedHom_iff`: the cocycle law on all points of `D(X)` with values in all commutative
  `R`-algebras holds exactly for `f = c • (of χ - 1)`, `c : R`.
* `crossedHom_principal`: every such crossed homomorphism is principal, `f g = c (χ(g) - 1)`
  (Milne, Algebraic Groups, 15.3 for `M = Ga` with a linear action through a character).

`R` is an arbitrary commutative ring and `X` an arbitrary monoid. No field, algebraic closure,
smoothness, connectedness or characteristic condition is used.
-/

open MonoidAlgebra TensorProduct Coalgebra

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761

universe u v

variable {R : Type u} {X : Type v} [CommRing R]

section Coefficients

/-- The `x`-coefficient as an `R`-linear map. -/
private noncomputable def coeffL (x : X) : MonoidAlgebra R X →ₗ[R] R where
  toFun a := a.coeff x
  map_add' a b := by simp [coeff_add]
  map_smul' r a := by simp [coeff_smul]

/-- The `(x, y)`-coefficient of an element of `R[X] ⊗ R[X]`. -/
private noncomputable def coeffPair (x y : X) : MonoidAlgebra R X ⊗[R] MonoidAlgebra R X →ₗ[R] R :=
  TensorProduct.lift ((LinearMap.mul R R).compl₁₂ (coeffL x) (coeffL y))

private theorem coeffPair_tmul (x y : X) (a b : MonoidAlgebra R X) :
    coeffPair x y (a ⊗ₜ[R] b) = a.coeff x * b.coeff y := by
  simp [coeffPair]
  rfl

variable [Monoid X]

private theorem coeff_of (χ x : X) [Decidable (χ = x)] :
    (of R X χ).coeff x = if χ = x then 1 else 0 := by
  rw [of_apply, coeff_single, Finsupp.single_apply]

private theorem coeffPair_comul [DecidableEq X] (x y : X) (a : MonoidAlgebra R X) :
    coeffPair x y (comul (R := R) a) = if x = y then a.coeff x else 0 := by
  induction a using MonoidAlgebra.induction_on with
  | of m =>
    have hc : comul (R := R) (of R X m) = of R X m ⊗ₜ[R] of R X m := by
      rw [of_apply, comul_single]; simp
    rw [hc, coeffPair_tmul, coeff_of, coeff_of]
    by_cases hx : m = x <;> by_cases hy : m = y <;> by_cases hxy : x = y <;>
      simp_all
  | add a b ha hb =>
    rw [map_add, map_add, ha, hb, coeff_add]
    split_ifs <;> simp
  | smul r a ha =>
    rw [map_smul, map_smul, ha, coeff_smul]
    split_ifs <;> simp

end Coefficients

variable [Monoid X]

/-- `of χ - of ψ` is `(of χ, of ψ)`-skew-primitive. -/
theorem isSkewPrimitiveElem_of_sub_of (χ ψ : X) :
    IsSkewPrimitiveElem R (of R X χ) (of R X ψ) (of R X χ - of R X ψ) := by
  have hg : ∀ m : X, comul (R := R) (of R X m) = of R X m ⊗ₜ[R] of R X m := fun m => by
    rw [of_apply, comul_single]; simp
  have hε : ∀ m : X, counit (R := R) (of R X m) = 1 := fun m => by
    rw [of_apply, counit_single]; simp
  refine ⟨by rw [map_sub, hε, hε, sub_self], ?_⟩
  rw [map_sub, hg, hg, tmul_sub, sub_tmul]
  abel

/-- **Skew-primitive elements of a monoid algebra between group-like elements.**
For every commutative ring `R`, monoid `X` and `χ ψ : X`, the `(of χ, of ψ)`-skew-primitive
elements of `R[X]` are exactly the multiples of `of χ - of ψ`. -/
theorem skewPrimitive_of_of (χ ψ : X) :
    skewPrimitive R (of R X χ) (of R X ψ) = R ∙ (of R X χ - of R X ψ) := by
  classical
  refine le_antisymm ?_ ?_
  · intro a ha
    rw [mem_skewPrimitive] at ha
    have key : ∀ x y : X,
        (if x = y then a.coeff x else 0) =
          (if χ = x then a.coeff y else 0) + (if ψ = y then a.coeff x else 0) := by
      intro x y
      have h := congrArg (coeffPair x y) ha.comul_eq_tmul_add_tmul
      rw [coeffPair_comul, map_add, coeffPair_tmul, coeffPair_tmul, coeff_of, coeff_of] at h
      rw [h]
      split_ifs <;> simp
    rw [Submodule.mem_span_singleton]
    refine ⟨a.coeff χ, MonoidAlgebra.ext ?_⟩
    ext x
    rw [coeff_smul, coeff_sub, Finsupp.smul_apply, Finsupp.sub_apply, coeff_of, coeff_of]
    by_cases hχψ : χ = ψ
    · subst hχψ
      have h0 := key χ χ
      simp only [ite_true] at h0
      have hz : a.coeff χ = 0 := by
        have : a.coeff χ + a.coeff χ = a.coeff χ + 0 := by rw [← h0, add_zero]
        exact add_left_cancel this
      by_cases hx : χ = x
      · subst hx; simp [hz]
      · have h1 := key x χ
        simp only [hx, Ne.symm hx, ite_false, ite_true, zero_add] at h1
        simp [hx, ← h1]
    · by_cases hx : χ = x
      · subst hx; simp [Ne.symm hχψ]
      · by_cases hy : ψ = x
        · subst hy
          have h1 := key χ ψ
          simp only [hχψ, ite_false, ite_true] at h1
          simp only [hx, ite_false, ite_true, smul_eq_mul, zero_sub]
          linear_combination h1
        · have h1 := key x ψ
          simp only [Ne.symm hy, hx, ite_false, ite_true, zero_add] at h1
          simp [hx, hy, ← h1]
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact isSkewPrimitiveElem_of_sub_of χ ψ

/-- For `χ = ψ` there is no nonzero skew-primitive element (no nonzero primitive elements). -/
theorem skewPrimitive_of_self (χ : X) : skewPrimitive R (of R X χ) (of R X χ) = ⊥ := by
  rw [skewPrimitive_of_of, sub_self, Submodule.span_singleton_eq_bot.mpr rfl]

section Points

variable {X : Type v} [CommMonoid X]

/-- **Crossed homomorphisms `D(X) → Ga_χ`.** For `f ∈ R[X]` (the value of a natural map
`D(X) → Ga` on the universal point), the cocycle law for the action of `D(X)` on `Ga` through
`χ` holds on all points with values in all commutative `R`-algebras iff `f = c • (of χ - 1)`. -/
theorem crossedHom_iff (χ : X) (f : MonoidAlgebra R X) :
    (∀ (A : Type (max u v)) [CommRing A] [Algebra R A]
        (g g' : WithConv (MonoidAlgebra R X →ₐ[R] A)),
        (g * g').ofConv f = g.ofConv f + g.ofConv (of R X χ) * g'.ofConv f) ↔
      ∃ c : R, f = c • (of R X χ - 1) := by
  constructor
  · intro h
    have hu := h (MonoidAlgebra R X ⊗[R] MonoidAlgebra R X)
      (WithConv.toConv Algebra.TensorProduct.includeLeft)
      (WithConv.toConv Algebra.TensorProduct.includeRight)
    rw [AlgHom.convMul_apply] at hu
    simp only [Algebra.TensorProduct.lift_includeLeft_includeRight,
      AlgHom.id_apply, Algebra.TensorProduct.includeLeft_apply,
      Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
      one_mul] at hu
    have hsk : IsSkewPrimitiveElem R (of R X χ) (of R X 1) f := by
      refine (isSkewPrimitiveElem_iff_comul_eq_tmul_add_tmul ?_ ?_).mpr ?_
      · rw [of_apply, counit_single]; simp
      · rw [of_apply, counit_single]; simp
      · rw [hu, add_comm, map_one]
    have hm : f ∈ R ∙ (of R X χ - of R X 1) := by
      rw [← skewPrimitive_of_of]; exact hsk
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hm
    refine ⟨c, ?_⟩
    rw [← hc, map_one]
  · rintro ⟨c, rfl⟩ A _ _ g g'
    have hχ : (g * g').ofConv (of R X χ) = g.ofConv (of R X χ) * g'.ofConv (of R X χ) := by
      rw [of_apply]; exact convMul_algHom_single_one g g' χ
    rw [map_smul, map_smul, map_smul, map_sub, map_sub, map_sub, map_one, map_one, map_one, hχ,
      Algebra.smul_def, Algebra.smul_def, Algebra.smul_def]
    ring

/-- **Milne 15.3 for `Ga_χ`.** Every crossed homomorphism `D(X) → Ga_χ` is principal: there is
`c : R` with `f(g) = c (χ(g) - 1)` for every point `g` of `D(X)` in every commutative
`R`-algebra. -/
theorem crossedHom_principal (χ : X) (f : MonoidAlgebra R X)
    (hf : ∀ (A : Type (max u v)) [CommRing A] [Algebra R A]
        (g g' : WithConv (MonoidAlgebra R X →ₐ[R] A)),
        (g * g').ofConv f = g.ofConv f + g.ofConv (of R X χ) * g'.ofConv f) :
    ∃ c : R, ∀ (A : Type*) [CommRing A] [Algebra R A] (g : MonoidAlgebra R X →ₐ[R] A),
      g f = algebraMap R A c * (g (of R X χ) - 1) := by
  obtain ⟨c, rfl⟩ := (crossedHom_iff χ f).mp hf
  refine ⟨c, fun A _ _ g => ?_⟩
  rw [map_smul, map_sub, map_one, Algebra.smul_def]

end Points


end LocalDensityMass.Foundations.ReductiveGroups.Milne1761
