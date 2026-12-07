import LocalDensityMass.Foundations.ReductiveGroups.DescentAndExtensions.GenericCocharacterExistence
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Finset.Max
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight

/-! # Extremal components of a corestricted comodule

Choose a single separating cocharacter on the full finite set of weights of a
representation. The weight projections give the least component and
the complementary finite family. When the least component of a test vector
is nonzero, composing a normalizing form with the projection gives
the hypotheses of the polynomial projective curve.
-/

noncomputable section

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.ExtremalWeightComponents

/-- A single cocharacter separates all characters in the finite set. -/
theorem exists_separating_cocharacter {X : Type*} [CommGroup X]
    [Module.Free ℤ (Additive X)] [Module.Finite ℤ (Additive X)] (S : Finset X) :
    ∃ σ : X →* Multiplicative ℤ,
      Set.InjOn (fun χ => Multiplicative.toAdd (σ χ)) (S : Set X) := by
  classical
  let differences := S.biUnion fun a => S.image fun b => a / b
  obtain ⟨σ, hσ⟩ := exists_monoidHom_ne_one differences
  refine ⟨σ, ?_⟩
  intro a ha b hb hab
  by_contra hne
  have hmem : a / b ∈ differences :=
    Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_image.mpr ⟨b, hb, rfl⟩⟩
  have heq : σ a = σ b := hab
  exact hσ (a / b) hmem (fun h => hne (div_eq_one.mp h))
    (by rw [map_div, heq, div_self'])

/-- The least exponent has a positive gap to every other character. -/
theorem exists_least_weight {X : Type*} [CommGroup X]
    [Module.Free ℤ (Additive X)] [Module.Finite ℤ (Additive X)]
    (S : Finset X) (hS : S.Nonempty) :
    ∃ (σ : X →* Multiplicative ℤ) (χ : X), χ ∈ S ∧
      ∀ χ' ∈ S, χ' ≠ χ →
        0 < (Multiplicative.toAdd (σ χ') - Multiplicative.toAdd (σ χ)).toNat := by
  obtain ⟨σ, hσ⟩ := exists_separating_cocharacter S
  obtain ⟨χ, hχ, hmin⟩ := Finset.exists_min_image S
    (fun χ' => Multiplicative.toAdd (σ χ')) hS
  refine ⟨σ, χ, hχ, fun χ' hχ' hne => ?_⟩
  have hlt : Multiplicative.toAdd (σ χ) < Multiplicative.toAdd (σ χ') :=
    lt_of_le_of_ne (hmin χ' hχ') (fun h => hne (hσ hχ' hχ h.symm))
  omega

/-- Splitting off a supported component leaves exactly the sum over the erased support. -/
theorem sum_support_erase {X V : Type*} [DecidableEq X] [AddCommMonoid V]
    (d : X →₀ V) (χ : X) (hχ : χ ∈ d.support) :
    d χ + ∑ i : ↥(d.support.erase χ), d i.val = d.sum (fun _ v => v) := by
  rw [Finset.sum_coe_sort, Finsupp.sum, add_comm]
  exact Finset.sum_erase_add d.support d hχ

open TauCeti

attribute [local instance] Classical.decEq

section Weights

variable {R C V X : Type*} [CommRing R] [AddCommMonoid C] [Module R C] [Coalgebra R C]
  [AddCommGroup V] [Module R V] [Comodule R C V]

/-- The finite family of weight components after restricting along `π`. -/
def components (π : C →ₗc[R] MonoidAlgebra R X) : V →ₗ[R] (X →₀ V) :=
  letI : Comodule R (MonoidAlgebra R X) V := Comodule.Corestrict (M := V) π
  Comodule.weightDecomposition R X V

/-- The projection to a single weight of the restricted comodule. -/
def projection (π : C →ₗc[R] MonoidAlgebra R X) (χ : X) : V →ₗ[R] V :=
  letI : Comodule R (MonoidAlgebra R X) V := Comodule.Corestrict (M := V) π
  Comodule.weightProj R X V χ

theorem components_apply (π : C →ₗc[R] MonoidAlgebra R X) (v : V) (χ : X) :
    components π v χ = projection π χ v := by
  letI : Comodule R (MonoidAlgebra R X) V := Comodule.Corestrict (M := V) π
  exact Comodule.weightDecomposition_apply v χ

theorem components_sum (π : C →ₗc[R] MonoidAlgebra R X) (v : V) :
    (components π v).sum (fun _ w => w) = v := by
  letI : Comodule R (MonoidAlgebra R X) V := Comodule.Corestrict (M := V) π
  exact Comodule.weightDecomposition_sum v

theorem projection_mem_weightSpace (π : C →ₗc[R] MonoidAlgebra R X) (v : V) (χ : X) :
    projection π χ v ∈ DiagonalizableGroup.weightSpace V π χ := by
  letI : Comodule R (MonoidAlgebra R X) V := Comodule.Corestrict (M := V) π
  exact Comodule.weightProj_mem_weightSpace χ v

/-- A least component and its complementary finite family sum to the vector. -/
theorem component_add_remaining (π : C →ₗc[R] MonoidAlgebra R X) (v : V) (χ : X)
    (hχ : χ ∈ (components π v).support) :
    components π v χ + ∑ i : ↥((components π v).support.erase χ), components π v i.val = v :=
  (sum_support_erase (components π v) χ hχ).trans (components_sum π v)

variable [Module.Finite R V]

/-- The finite set of weights of the entire restricted representation. -/
def activeWeights (π : C →ₗc[R] MonoidAlgebra R X) : Finset X :=
  (DiagonalizableGroup.finite_setOf_weightSpace_ne_bot V π).toFinset

theorem support_subset_activeWeights (π : C →ₗc[R] MonoidAlgebra R X) (v : V) :
    (components π v).support ⊆ activeWeights (V := V) π := by
  intro χ hχ
  have hne := Finsupp.mem_support_iff.mp hχ
  have hm := projection_mem_weightSpace π v χ
  rw [← components_apply] at hm
  have hb : DiagonalizableGroup.weightSpace V π χ ≠ ⊥ := by
    intro h
    rw [h, Submodule.mem_bot] at hm
    exact hne hm
  simpa [activeWeights] using hb

/-- The least weight is chosen on the entire representation, independently of the test vector. -/
theorem exists_least_active_weight [CommGroup X]
    [Module.Free ℤ (Additive X)] [Module.Finite ℤ (Additive X)]
    (π : C →ₗc[R] MonoidAlgebra R X) (v : V) (hv : v ≠ 0) :
    ∃ (σ : X →* Multiplicative ℤ) (χ : X), χ ∈ activeWeights (V := V) π ∧
      ∀ χ' ∈ activeWeights (V := V) π, χ' ≠ χ →
        0 < (Multiplicative.toAdd (σ χ') - Multiplicative.toAdd (σ χ)).toNat := by
  have hsupport : (components π v).support.Nonempty := by
    apply Finsupp.support_nonempty_iff.mpr
    intro hc
    have hsum := components_sum π v
    rw [hc, Finsupp.sum_zero_index] at hsum
    exact hv hsum.symm
  exact exists_least_weight _ (hsupport.mono (support_subset_activeWeights π v))

end Weights

section Field

variable {k C V X : Type*} [Field k] [AddCommMonoid C] [Module k C] [Coalgebra k C]
  [AddCommGroup V] [Module k V] [Comodule k C V]

/-- The selecting functional is normalized on the chosen component and kills every other
component by orthogonality of the projections. -/
theorem exists_selecting_covector (π : C →ₗc[k] MonoidAlgebra k X) (v : V) (χ : X)
    (hχ : χ ∈ (components π v).support) :
    ∃ φ : Module.Dual k V, φ (components π v χ) = 1 ∧
      ∀ w : V, ∀ χ' : X, χ' ≠ χ → φ (components π w χ') = 0 := by
  letI : Comodule k (MonoidAlgebra k X) V := Comodule.Corestrict (M := V) π
  obtain ⟨η, hη⟩ := Module.Projective.exists_dual_eq_one k (Finsupp.mem_support_iff.mp hχ)
  refine ⟨η.comp (projection π χ), ?_, ?_⟩
  · change η (projection π χ (components π v χ)) = 1
    rw [components_apply] at hη ⊢
    rw [show projection π χ (projection π χ v) = projection π χ v from
      Comodule.weightProj_weightProj_self χ v]
    exact hη
  · intro w χ' hne
    change η (projection π χ (components π w χ')) = 0
    rw [components_apply]
    rw [show projection π χ (projection π χ' w) = 0 from
      Comodule.weightProj_weightProj_of_ne hne.symm w, map_zero]

/-- The least weight supplies the finite expansion, selecting covector and positive exponents
for the polynomial curve at any vector whose least-weight component is nonzero. -/
theorem polynomial_inputs [Module.Finite k V] [CommGroup X]
    (π : C →ₗc[k] MonoidAlgebra k X) (v : V) (χ : X) (σ : X →* Multiplicative ℤ)
    (hχ : χ ∈ (components π v).support)
    (hgap : ∀ χ' ∈ activeWeights (V := V) π, χ' ≠ χ →
      0 < (Multiplicative.toAdd (σ χ') - Multiplicative.toAdd (σ χ)).toNat) :
    ∃ φ : Module.Dual k V, φ (components π v χ) = 1 ∧
      (∀ i : ↥((components π v).support.erase χ), φ (components π v i.val) = 0) ∧
      (∀ i : ↥((components π v).support.erase χ),
        0 < (Multiplicative.toAdd (σ i.val) - Multiplicative.toAdd (σ χ)).toNat) ∧
      components π v χ + ∑ i : ↥((components π v).support.erase χ), components π v i.val = v := by
  obtain ⟨φ, hφ, hzero⟩ := exists_selecting_covector π v χ hχ
  refine ⟨φ, hφ, ?_, ?_, component_add_remaining π v χ hχ⟩
  · intro i
    exact hzero v i.val (Finset.mem_erase.mp i.property).1
  · intro i
    have hi := Finset.mem_erase.mp i.property
    exact hgap i.val (support_subset_activeWeights π v hi.2) hi.1

end Field

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.ExtremalWeightComponents
