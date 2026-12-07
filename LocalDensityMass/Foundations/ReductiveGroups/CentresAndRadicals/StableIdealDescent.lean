import LocalDensityMass.Foundations.ReductiveGroups.CentresAndRadicals.AlgClosedFixedField
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.TensorProduct.Basic

/-! Descent of ideals of `K ⊗[k] R` stable under a family of coefficient automorphisms
whose common fixed field is `k`. For algebraically closed `k → K`, an ideal stable under
all of `Aut(K/k)` is the extension of its contraction. The result concerns whole ideals
over possibly transcendental extensions in any characteristic. -/

noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.Foundations.ReductiveGroups.StableIdealDescent

variable {K : Type*} [Field K] {ι : Type*} {G : Type*}

/-- Apply a field coefficient map to a finitely supported relation. -/
def coefficients (σ : K →+* K) (x : ι →₀ K) : ι →₀ K :=
  x.mapRange σ (map_zero σ)

@[simp] theorem coefficients_apply (σ : K →+* K) (x : ι →₀ K) (i : ι) :
    coefficients σ x i = σ (x i) := rfl

/-- A shortest nonzero relation, normalized at one coefficient, is fixed by
every member of the family. -/
theorem exists_fixed_relation_family (σ : G → K →+* K) (W : Submodule K (ι →₀ K))
    (stable : ∀ g, ∀ x ∈ W, coefficients (σ g) x ∈ W) (x : ι →₀ K)
    (hx : x ∈ W) (hne : x ≠ 0) :
    ∃ y : ι →₀ K, y ∈ W ∧ y ≠ 0 ∧ y.support ⊆ x.support ∧
      ∀ g, coefficients (σ g) y = y := by
  classical
  let P : ℕ → Prop := fun m => ∃ v : ι →₀ K,
    v ∈ W ∧ v ≠ 0 ∧ v.support ⊆ x.support ∧ v.support.card = m
  have hp : ∃ m, P m := ⟨x.support.card, x, hx, hne, Finset.Subset.refl _, rfl⟩
  obtain ⟨v, hv, hvne, hvs, hvc⟩ := Nat.find_spec hp
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hvne
  have hvi : v i ≠ 0 := Finsupp.mem_support_iff.mp hi
  let y : ι →₀ K := (v i)⁻¹ • v
  have hy : y ∈ W := W.smul_mem _ hv
  have hys : y.support = v.support := Finsupp.support_smul_eq (inv_ne_zero hvi)
  have hyne : y ≠ 0 := by
    intro hh
    have := congrArg (fun z : ι →₀ K => z i) hh
    simp [y, hvi] at this
  have hyi : y i = 1 := by simp [y, hvi]
  refine ⟨y, hy, hyne, hys ▸ hvs, fun g => ?_⟩
  by_contra hh
  let z := coefficients (σ g) y - y
  have hz : z ∈ W := W.sub_mem (stable g y hy) hy
  have hzne : z ≠ 0 := sub_ne_zero.mpr hh
  have hzs : z.support ⊆ y.support.erase i := by
    intro j hj
    rw [Finset.mem_erase]
    have hzj : z j ≠ 0 := Finsupp.mem_support_iff.mp hj
    constructor
    · intro hji
      subst j
      exact hzj (by simp [z, hyi])
    · by_contra hjy
      have hyj : y j = 0 := Finsupp.notMem_support_iff.mp hjy
      exact hzj (by simp [z, hyj])
  have hlt : z.support.card < Nat.find hp := by
    calc
      z.support.card ≤ (y.support.erase i).card := Finset.card_le_card hzs
      _ < y.support.card := Finset.card_erase_lt_of_mem (hys ▸ hi)
      _ = Nat.find hp := hys ▸ hvc
  exact (Nat.find_min hp hlt) ⟨z, hz, hzne,
    hzs.trans ((Finset.erase_subset _ _).trans (hys ▸ hvs)), rfl⟩

/-- Family-stable relations are spanned by family-fixed relations (arbitrary
index sets; finite supports only). -/
theorem le_of_fixed_relations_family (σ : G → K →+* K) (W D : Submodule K (ι →₀ K))
    (stable : ∀ g, ∀ x ∈ W, coefficients (σ g) x ∈ W)
    (fixed : ∀ y ∈ W, (∀ g, coefficients (σ g) y = y) → y ∈ D) : W ≤ D := by
  classical
  intro x hx
  generalize hm : x.support.card = m
  induction m using Nat.strong_induction_on generalizing x with
  | ind m ih =>
    by_cases hzero : x = 0
    · simp [hzero]
    obtain ⟨y, hy, hyne, hys, hyf⟩ := exists_fixed_relation_family σ W stable x hx hzero
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hyne
    have hyi : y i ≠ 0 := Finsupp.mem_support_iff.mp hi
    let c := x i / y i
    let z := x - c • y
    have hz : z ∈ W := W.sub_mem hx (W.smul_mem c hy)
    have hzs : z.support ⊆ x.support.erase i := by
      intro j hj
      rw [Finset.mem_erase]
      have hzj : z j ≠ 0 := Finsupp.mem_support_iff.mp hj
      constructor
      · intro hji
        subst j
        exact hzj (by simp [z, c, hyi])
      · by_contra hjx
        have hxj : x j = 0 := Finsupp.notMem_support_iff.mp hjx
        have hyj : y j = 0 := Finsupp.notMem_support_iff.mp (fun hjy => hjx (hys hjy))
        exact hzj (by simp [z, hxj, hyj])
    have hlt : z.support.card < m := by
      calc
        z.support.card ≤ (x.support.erase i).card := Finset.card_le_card hzs
        _ < x.support.card := Finset.card_erase_lt_of_mem (hys hi)
        _ = m := hm
    have hzd : z ∈ D := ih _ hlt hz rfl
    have hyd : y ∈ D := fixed y hy hyf
    have hsum := D.add_mem hzd (D.smul_mem c hyd)
    simpa only [z, sub_add_cancel] using hsum

section Tensor
variable {k : Type*} [Field k] [Algebra k K]
variable {R : Type*} [CommRing R] [Algebra k R]

/-- Semilinear coefficient map `σ ⊗ id`, leaving the base algebra fixed. -/
def tensorCoefficients (σ : K ≃ₐ[k] K) : K ⊗[k] R ≃ₐ[k] K ⊗[k] R :=
  Algebra.TensorProduct.congr σ (AlgEquiv.refl : R ≃ₐ[k] R)

@[simp] theorem tensorCoefficients_tmul (σ : K ≃ₐ[k] K) (a : K) (r : R) :
    tensorCoefficients (R := R) σ (a ⊗ₜ[k] r) = σ a ⊗ₜ[k] r := rfl

theorem repr_tensorCoefficients (b : Module.Basis ι k R) (σ : K ≃ₐ[k] K)
    (z : K ⊗[k] R) :
    (b.baseChange K).repr (tensorCoefficients σ z) =
      coefficients σ.toRingEquiv.toRingHom ((b.baseChange K).repr z) := by
  apply Finsupp.ext
  intro i
  induction z using TensorProduct.induction_on with
  | zero => simp [coefficients]
  | tmul a r =>
    simp only [tensorCoefficients_tmul, Module.Basis.baseChange_repr_tmul,
      coefficients_apply, Algebra.smul_def, map_mul]
    change _ = σ (algebraMap k K (b.repr r i)) * σ a
    rw [σ.commutes]
  | add z w hz hw =>
    simp only [map_add, Finsupp.add_apply, coefficients_apply] at *
    rw [hz, hw]

/-- A family-fixed tensor comes from the base algebra. -/
theorem fixed_tensor_in_base_family (σ : G → K ≃ₐ[k] K)
    (fixedField : ∀ a : K, (∀ g, σ g a = a) → ∃ c : k, algebraMap k K c = a)
    (z : K ⊗[k] R) (hz : ∀ g, tensorCoefficients (σ g) z = z) :
    ∃ r : R, (Algebra.TensorProduct.includeRight : R →ₐ[k] K ⊗[k] R) r = z := by
  classical
  let b := Module.Free.chooseBasis k R
  let e := (b.baseChange K).repr
  have he : ∀ g, coefficients (σ g).toRingEquiv.toRingHom (e z) = e z := fun g => by
    rw [← repr_tensorCoefficients, hz g]
  have hh : ∀ i, ∃ c : k, algebraMap k K c = e z i := by
    intro i
    exact fixedField _ (fun g => congrArg (fun v : _ →₀ K => v i) (he g))
  choose c hc using hh
  refine ⟨∑ i ∈ (e z).support, c i • b i, ?_⟩
  change 1 ⊗ₜ[k] (∑ i ∈ (e z).support, c i • b i) = z
  calc
    _ = ∑ i ∈ (e z).support, e z i • (b.baseChange K) i := by
      rw [TensorProduct.tmul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Module.Basis.baseChange_apply, ← hc i, TensorProduct.tmul_smul]
      exact (IsScalarTower.algebraMap_smul K (c i) (1 ⊗ₜ[k] b i)).symm
    _ = z := (b.baseChange K).linearCombination_repr z

/-- An ideal stable under a family of coefficient automorphisms with common
fixed field `k` is the extension of its contraction to `R`. -/
theorem ideal_map_comap_family (σ : G → K ≃ₐ[k] K)
    (fixedField : ∀ a : K, (∀ g, σ g a = a) → ∃ c : k, algebraMap k K c = a)
    (I : Ideal (K ⊗[k] R))
    (stable : ∀ g, ∀ z ∈ I, tensorCoefficients (σ g) z ∈ I) :
    (I.comap (Algebra.TensorProduct.includeRight : R →ₐ[k] K ⊗[k] R).toRingHom).map
      (Algebra.TensorProduct.includeRight : R →ₐ[k] K ⊗[k] R).toRingHom = I := by
  classical
  let f : R →ₐ[k] K ⊗[k] R := Algebra.TensorProduct.includeRight
  let J := (I.comap f.toRingHom).map f.toRingHom
  apply le_antisymm
  · exact Ideal.map_comap_le
  · let b := Module.Free.chooseBasis k R
    let e := (b.baseChange K).repr
    let W := (I.restrictScalars K).map e.toLinearMap
    let D := (J.restrictScalars K).map e.toLinearMap
    let τ : G → K →+* K := fun g => (σ g).toRingEquiv.toRingHom
    have hs : ∀ g, ∀ x ∈ W, coefficients (τ g) x ∈ W := by
      intro g x hx
      obtain ⟨z, hz, rfl⟩ := hx
      exact ⟨tensorCoefficients (σ g) z, stable g z hz, repr_tensorCoefficients b (σ g) z⟩
    have hf : ∀ y ∈ W, (∀ g, coefficients (τ g) y = y) → y ∈ D := by
      intro y hy hfix
      obtain ⟨z, hz, rfl⟩ := hy
      have hzt : ∀ g, tensorCoefficients (σ g) z = z := fun g => e.injective (by
        rw [repr_tensorCoefficients]; exact hfix g)
      obtain ⟨r, hr⟩ := fixed_tensor_in_base_family σ fixedField z hzt
      have hrI : r ∈ I.comap f.toRingHom := by
        change f r ∈ I
        exact (congrArg (fun y : K ⊗[k] R => y ∈ I) (show f r = z from hr)).mpr
          (show z ∈ I from hz)
      refine ⟨z, ?_, rfl⟩
      have hj := Ideal.mem_map_of_mem f.toRingHom hrI
      change f r ∈ J at hj
      rw [show f r = z from hr] at hj
      exact hj
    have hle := le_of_fixed_relations_family τ W D hs hf
    intro z hz
    have hd : e z ∈ D := hle ⟨z, hz, rfl⟩
    obtain ⟨w, hw, he⟩ := hd
    exact (e.injective he) ▸ hw

/-- For algebraically closed `k → K` (any characteristic, `K/k`
possibly transcendental), an ideal of `K ⊗[k] R` stable under every
`k`-automorphism of `K` is the extension of its contraction. -/
theorem ideal_map_comap_of_isAlgClosed [IsAlgClosed k] [IsAlgClosed K]
    (I : Ideal (K ⊗[k] R))
    (stable : ∀ σ : K ≃ₐ[k] K, ∀ z ∈ I, tensorCoefficients σ z ∈ I) :
    (I.comap (Algebra.TensorProduct.includeRight : R →ₐ[k] K ⊗[k] R).toRingHom).map
      (Algebra.TensorProduct.includeRight : R →ₐ[k] K ⊗[k] R).toRingHom = I :=
  ideal_map_comap_family (G := K ≃ₐ[k] K) id
    (fun a ha => (AlgClosedFixedField.fixed_iff_mem_range a).1 ha) I stable

end Tensor

end LocalDensityMass.Foundations.ReductiveGroups.StableIdealDescent
