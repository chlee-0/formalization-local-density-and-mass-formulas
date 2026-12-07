import LocalDensityMass.Foundations.ReductiveGroups.OrbitsAndWeights.CocharacterOrbitSpecialization
import LocalDensityMass.Foundations.ReductiveGroups.OrbitsAndWeights.SupportedWeightComponents

/-! The least supported weight in the closure of the projective orbit. -/

noncomputable section

open TauCeti TauCeti.Comodule

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.SupportedWeightOrbitSpecialization

open CocharacterOrbitSpecialization ExtremalWeightComponents SupportedWeightComponents

universe u

variable {k H M X : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  [AddCommGroup M] [Module k M] [Module.Finite k M] [Comodule k H M] [CommGroup X]

/-- A fixed separating pairing selects a least component on the support of each
unimodular vector. Its counit point belongs to the projective orbit
closure. -/
theorem exists_leastSupportedWeight_counitPoint_mem_closure
    (π : H →ₐc[k] MonoidAlgebra k X) (σ : X →* Multiplicative ℤ)
    (hσ : Set.InjOn (fun χ => (σ χ).toAdd) (activeWeights (V := M) π.toCoalgHom : Set X))
    (m : M) (hm : Module.IsUnimodular k m) :
    ∃ χ ∈ (components π.toCoalgHom m).support,
      (∀ χ' ∈ (components π.toCoalgHom m).support, χ' ≠ χ → (σ χ).toAdd < (σ χ').toAdd) ∧
      components π.toCoalgHom m χ ∈ DiagonalizableGroup.weightSpace M π.toCoalgHom χ ∧
      ∃ (ψ : Module.Dual k M) (hψ : ψ (components π.toCoalgHom m χ) = 1),
        projectiveOrbitMap (H := H) (components π.toCoalgHom m χ)
            (Module.isUnimodular_of_apply_eq_one (f := ψ) hψ)
            (AlgHom.kernelPoint (Bialgebra.counitAlgHom k H)) ∈
          closure (Set.range (projectiveOrbitMap (H := H) m hm)) := by
  classical
  have hm₀ : m ≠ 0 := by
    obtain ⟨φ, hφ⟩ := Module.isUnimodular_iff.mp hm
    intro hz
    rw [hz, map_zero] at hφ
    exact zero_ne_one hφ
  obtain ⟨χ, hχ, ψ, hψ, hψv, hgap, hsum⟩ :=
    exists_supported_polynomial_inputs π.toCoalgHom σ hσ m hm₀
  let d := components π.toCoalgHom m
  let I := ↥(d.support.erase χ)
  have hlt (i : I) : (σ χ).toAdd < (σ i.val).toAdd := by
    have hi := hgap i
    omega
  have hmem (χ' : X) : d χ' ∈ DiagonalizableGroup.weightSpace M π.toCoalgHom χ' := by
    change components π.toCoalgHom m χ' ∈ _
    rw [components_apply]
    exact projection_mem_weightSpace π.toCoalgHom m χ'
  refine ⟨χ, hχ, ?_, hmem χ, ψ, hψ, ?_⟩
  · intro χ' hχ' hne
    exact hlt ⟨χ', Finset.mem_erase.mpr ⟨hne, hχ'⟩⟩
  exact counitPoint_mem_closure_of_strictWeightDecomposition (I := I) π σ χ
    (fun i : I => i.val) m hm (d χ) (fun i => d i.val) hsum.symm
    (hmem χ) (fun i => hmem i.val) hlt ψ hψ hψv

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.SupportedWeightOrbitSpecialization
