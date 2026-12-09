import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.RingTheory.Henselian

/-! Finite-dimensional fixed spaces are detected by one finite family of actors. -/
noncomputable section
open Module
namespace LocalDensityMass.TwoGroupFixedVectors
variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
  (ρ : G →* Module.End k V)

/-- Whole simultaneous fixed space of the selected operators. -/
def fixedSpace (s : Finset G) : Submodule k V where
  carrier := {v | ∀ g ∈ s, ρ g v = v}
  zero_mem' g _ := (ρ g).map_zero
  add_mem' hx hy g hg := by rw [map_add,hx g hg,hy g hg]
  smul_mem' c x hx g hg := by rw [map_smul,hx g hg]

@[simp] theorem mem_fixedSpace (s : Finset G) (v : V) :
    v ∈ fixedSpace ρ s ↔ ∀ g ∈ s, ρ g v = v := Iff.rfl

theorem fixedSpace_anti {s t : Finset G} (h : s ⊆ t) : fixedSpace ρ t ≤ fixedSpace ρ s :=
  fun _ hv g hg => hv g (h hg)

/-- One finite actor set detects the entire common fixed space. -/
theorem finite_detects_fixed [Module.Finite k V] :
    ∃ s : Finset G, ∀ v : V, (∀ g ∈ s, ρ g v = v) ↔ ∀ g : G, ρ g v = v := by
  classical
  have hex : ∃ n : ℕ, ∃ s : Finset G, finrank k (fixedSpace ρ s) = n :=
    ⟨finrank k (fixedSpace ρ ∅),∅,rfl⟩
  obtain ⟨s,hs⟩ := Nat.find_spec hex
  have hmin (t : Finset G) : finrank k (fixedSpace ρ s) ≤ finrank k (fixedSpace ρ t) := by
    rw [hs]
    exact Nat.find_min' hex ⟨t,rfl⟩
  refine ⟨s,fun v => ⟨?_,fun hv g _ => hv g⟩⟩
  intro hv g
  have hle : fixedSpace ρ (insert g s) ≤ fixedSpace ρ s :=
    fixedSpace_anti ρ (Finset.subset_insert g s)
  have he : fixedSpace ρ (insert g s) = fixedSpace ρ s :=
    Submodule.eq_of_le_of_finrank_eq hle (Nat.le_antisymm (Submodule.finrank_mono hle) (hmin _))
  have hm : v ∈ fixedSpace ρ (insert g s) := by rw [he]; exact hv
  exact hm g (Finset.mem_insert_self g s)

/-- Genuine compactness for nonzero fixed vectors, without any group finiteness hypothesis. -/
theorem fixed_of_finite_fixed [Module.Finite k V]
    (h : ∀ s : Finset G, ∃ v : V, v ≠ 0 ∧ ∀ g ∈ s, ρ g v = v) :
    ∃ v : V, v ≠ 0 ∧ ∀ g : G, ρ g v = v := by
  obtain ⟨s,hs⟩ := finite_detects_fixed ρ
  obtain ⟨v,hv,hfix⟩ := h s
  exact ⟨v,hv,(hs v).mp hfix⟩
end LocalDensityMass.TwoGroupFixedVectors
