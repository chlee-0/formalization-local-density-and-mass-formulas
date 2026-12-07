import LocalDensityMass.Foundations.FiniteGroups.FiniteCoordinateSubcomodule

/-! Every finite tensor family has finite coefficient support.
The support controls all subspaces containing it. No basis or algebra closure. -/
noncomputable section
open scoped TensorProduct
namespace LocalDensityMass.TensorFiniteCoefficientFamily
universe u
variable {k M N : Type u} [Field k] [AddCommGroup M] [Module k M]
  [AddCommGroup N] [Module k N]

/-- A tensor has a finite coefficient family controlling every cut. -/
theorem tensor_bound (x : M ⊗[k] N) :
    ∃ t : Finset N, ∀ V : Submodule k N, (∀ r ∈ t, r ∈ V) →
      x ∈ LinearMap.range (TensorProduct.map (LinearMap.id : M →ₗ[k] M) V.subtype) := by
  classical
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨∅,fun _ _ => ⟨0,by simp⟩⟩
  | add x y hx hy =>
    obtain ⟨t,ht⟩ := hx
    obtain ⟨w,hw⟩ := hy
    refine ⟨t∪w,fun V hV => ?_⟩
    exact (LinearMap.range (TensorProduct.map (LinearMap.id : M →ₗ[k] M) V.subtype)).add_mem
      (ht V (fun r hr => hV r (Finset.mem_union_left w hr)))
      (hw V (fun r hr => hV r (Finset.mem_union_right t hr)))
  | tmul m n =>
    refine ⟨{n},fun V hV => ?_⟩
    exact ⟨m ⊗ₜ[k] (⟨n,hV n (Finset.mem_singleton_self n)⟩ : V),rfl⟩

/-- ONE finite support works for every tensor in the supplied finite family. -/
theorem family_bound (s : Finset (M ⊗[k] N)) :
    ∃ t : Finset N, ∀ V : Submodule k N, (∀ r ∈ t, r ∈ V) →
      ∀ x ∈ s, x ∈ LinearMap.range (TensorProduct.map (LinearMap.id : M →ₗ[k] M) V.subtype) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨∅,fun _ _ _ hx => by simp at hx⟩
  | @insert x s hx ih =>
    obtain ⟨t,ht⟩ := tensor_bound x
    obtain ⟨w,hw⟩ := ih
    refine ⟨t∪w,fun V hV y hy => ?_⟩
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact ht V (fun r hr => hV r (Finset.mem_union_left w hr))
    · exact hw V (fun r hr => hV r (Finset.mem_union_right t hr)) y hy

def coefficients (s : Finset (M ⊗[k] N)) : Finset N := Classical.choose (family_bound s)

theorem coefficients_spec (s : Finset (M ⊗[k] N)) (V : Submodule k N)
    (hV : ∀ r ∈ coefficients s, r ∈ V) (x : M ⊗[k] N) (hx : x ∈ s) :
    x ∈ LinearMap.range (TensorProduct.map (LinearMap.id : M →ₗ[k] M) V.subtype) :=
  Classical.choose_spec (family_bound s) V hV x hx
end LocalDensityMass.TensorFiniteCoefficientFamily
