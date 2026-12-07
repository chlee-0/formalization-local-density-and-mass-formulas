import LocalDensityMass.Foundations.ReductiveGroups.OrbitsAndWeights.ExtremalWeightComponents

/-! # Least supported weights for the stable chart cover

A separating cocharacter is fixed for the representation. A nonzero vector
may have zero component at the least weight of the representation. Its least
supported weight still gives a normalized polynomial curve with positive
exponents on all its other components.
-/

noncomputable section

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.SupportedWeightComponents

/-- A nonzero component family has a least supported exponent, with positive
integer gaps to the other supported exponents. -/
theorem exists_support_minimum {X V : Type*} [Zero V] (d : X →₀ V) (hd : d ≠ 0)
    (exponent : X → ℤ) (hinj : Set.InjOn exponent (d.support : Set X)) :
    ∃ χ ∈ d.support, ∀ χ' ∈ d.support, χ' ≠ χ → 0 < (exponent χ' - exponent χ).toNat := by
  obtain ⟨χ, hχ, hmin⟩ := Finset.exists_min_image d.support exponent
    (Finsupp.support_nonempty_iff.mpr hd)
  refine ⟨χ, hχ, fun χ' hχ' hne ↦ ?_⟩
  have hlt : exponent χ < exponent χ' :=
    lt_of_le_of_ne (hmin χ' hχ') (fun heq ↦ hne (hinj hχ' hχ heq.symm))
  omega

open TauCeti ExtremalWeightComponents

attribute [local instance] Classical.decEq

/-- For the fixed separating cocharacter, every nonzero vector has the
supported components and the selecting covector required by the polynomial curve. -/
theorem exists_supported_polynomial_inputs {k C V X : Type*} [Field k]
    [AddCommMonoid C] [Module k C] [Coalgebra k C] [AddCommGroup V] [Module k V]
    [Comodule k C V] [Module.Finite k V] [CommGroup X]
    (π : C →ₗc[k] MonoidAlgebra k X) (σ : X →* Multiplicative ℤ)
    (hσ : Set.InjOn (fun χ ↦ (σ χ).toAdd) (activeWeights (V := V) π : Set X))
    (v : V) (hv : v ≠ 0) :
    ∃ χ ∈ (components π v).support, ∃ φ : Module.Dual k V,
      φ (components π v χ) = 1 ∧
      (∀ i : ↥((components π v).support.erase χ), φ (components π v i.val) = 0) ∧
      (∀ i : ↥((components π v).support.erase χ), 0 < ((σ i.val).toAdd - (σ χ).toAdd).toNat) ∧
      components π v χ + ∑ i : ↥((components π v).support.erase χ), components π v i.val = v := by
  have hd : components π v ≠ 0 := by
    intro h
    apply hv
    simpa only [h, Finsupp.sum_zero_index] using (components_sum π v).symm
  have hinj : Set.InjOn (fun χ ↦ (σ χ).toAdd) ((components π v).support : Set X) :=
    hσ.mono (fun _ hx ↦ support_subset_activeWeights π v hx)
  obtain ⟨χ, hχ, hgap⟩ := exists_support_minimum (components π v) hd _ hinj
  obtain ⟨φ, hφ, hzero⟩ := exists_selecting_covector π v χ hχ
  refine ⟨χ, hχ, φ, hφ, ?_, ?_, component_add_remaining π v χ hχ⟩
  · intro i
    exact hzero v i.val (Finset.mem_erase.mp i.property).1
  · intro i
    have hm := Finset.mem_erase.mp i.property
    exact hgap i.val hm.2 hm.1

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.SupportedWeightComponents
