import LocalDensityMass.Foundations.ReductiveGroups.OrbitsAndWeights.SupportedWeightOrbitSpecialization
import LocalDensityMass.Foundations.ReductiveGroups.BorelAndTori.TorusCharacterLattice
import TauCeti.Algebra.Coalgebra.Comodule.Dual

/-! Least supported components for one cocharacter and its inverse on the dual. -/

noncomputable section

open TauCeti TauCeti.Comodule

namespace LocalDensityMass.Foundations.ReductiveGroups.Milne1761.PrimalDualWeightOrbitSpecialization

open ExtremalWeightComponents SupportedWeightOrbitSpecialization

universe u

variable {k : Type u} [Field k] [IsAlgClosed k]
  (G : FiniteTypeCommHopfAlgCat.{u, u} k) {X : Type u} [CommGroup X]
  (π : G →ₐc[k] MonoidAlgebra k X) (hπ : Function.Surjective π)
  (M : Type u) [AddCommGroup M] [Module k M] [Module.Finite k M] [Comodule k G M]

attribute [local instance] TauCeti.Comodule.dual

local notation "D" => Module.Dual k M
local notation "T" => HopfIdeal.kerOfSurjective π hπ
local notation "component" => components (BialgHom.toCoalgHom π)
local notation "exponent" => fun (σ : X →* Multiplicative ℤ) χ => Multiplicative.toAdd (σ χ)
local notation "unitPoint" => AlgHom.kernelPoint (Bialgebra.counitAlgHom k G)

/-- One pairing for the maximal torus separates the primal weights and, after
inversion, the contragredient weights. Every unimodular vector and covector
specializes to the counit point of its least supported component. -/
theorem exists_primal_dual_leastSupportedWeight_specializations
    (hT : HopfIdeal.IsMaximalTorus k G.obj T) :
    ∃ σ : X →* Multiplicative ℤ,
      Set.InjOn (exponent σ) (activeWeights (V := M) π.toCoalgHom : Set X) ∧
      Set.InjOn (exponent σ⁻¹) (activeWeights (V := D) π.toCoalgHom : Set X) ∧
      (∀ (m : M) (hm : Module.IsUnimodular k m),
        ∃ χ ∈ (component m).support,
          (∀ χ' ∈ (component m).support, χ' ≠ χ → exponent σ χ < exponent σ χ') ∧
          component m χ ∈ DiagonalizableGroup.weightSpace M π.toCoalgHom χ ∧
          ∃ hv : Module.IsUnimodular k (component m χ),
            projectiveOrbitMap (H := G) (component m χ) hv unitPoint ∈
              closure (Set.range (projectiveOrbitMap (H := G) m hm))) ∧
      ∀ (a : D) (ha : Module.IsUnimodular k a),
        ∃ χ ∈ (component a).support,
          (∀ χ' ∈ (component a).support, χ' ≠ χ → exponent σ⁻¹ χ < exponent σ⁻¹ χ') ∧
          component a χ ∈ DiagonalizableGroup.weightSpace D π.toCoalgHom χ ∧
          ∃ hv : Module.IsUnimodular k (component a χ),
            projectiveOrbitMap (H := G) (component a χ) hv unitPoint ∈
              closure (Set.range (projectiveOrbitMap (H := G) a ha)) := by
  classical
  obtain ⟨hfree, hfinite⟩ := free_finite_of_isMaximalTorus G π hπ hT
  letI : Module.Free ℤ (Additive X) := hfree
  letI : Module.Finite ℤ (Additive X) := hfinite
  let primalWeights := activeWeights (V := M) π.toCoalgHom
  let dualWeights := activeWeights (V := D) π.toCoalgHom
  obtain ⟨σ, hσ⟩ := exists_separating_cocharacter (primalWeights ∪ dualWeights)
  have hp : Set.InjOn (exponent σ) (primalWeights : Set X) :=
    hσ.mono fun _ hx => Finset.mem_union_left _ hx
  have hd : Set.InjOn (exponent σ⁻¹) (dualWeights : Set X) := by
    intro χ hχ χ' hχ' heq
    apply hσ (Finset.mem_union_right _ hχ) (Finset.mem_union_right _ hχ')
    change (σ χ)⁻¹ = (σ χ')⁻¹ at heq
    exact congrArg Multiplicative.toAdd (inv_injective heq)
  refine ⟨σ, hp, hd, ?_, ?_⟩
  · intro m hm
    obtain ⟨χ, hχ, hmin, hw, ψ, hψ, hclosure⟩ :=
      exists_leastSupportedWeight_counitPoint_mem_closure π σ hp m hm
    exact ⟨χ, hχ, hmin, hw, Module.isUnimodular_of_apply_eq_one (f := ψ) hψ, hclosure⟩
  · intro a ha
    obtain ⟨χ, hχ, hmin, hw, ψ, hψ, hclosure⟩ :=
      exists_leastSupportedWeight_counitPoint_mem_closure π σ⁻¹ hd a ha
    exact ⟨χ, hχ, hmin, hw, Module.isUnimodular_of_apply_eq_one (f := ψ) hψ, hclosure⟩

end LocalDensityMass.Foundations.ReductiveGroups.Milne1761.PrimalDualWeightOrbitSpecialization
