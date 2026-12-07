import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Topology.Bases

/-! Measures that agree near every point of a set agree on the set. The cover by
open neighbourhoods has a countable subcover in a second-countable space, and
restrictions to a countable union are determined by the pieces. -/

noncomputable section

open Set Filter Topology MeasureTheory

namespace LocalDensity.Common

variable {α : Type*} [TopologicalSpace α] [SecondCountableTopology α] [MeasurableSpace α]

/-- If every point of `S` has a neighbourhood on which the restrictions of `μ` and
`ν` agree, then the restrictions of `μ` and `ν` to `S` agree. -/
theorem restrict_eq_of_forall_nhds (μ ν : Measure α) (S : Set α)
    (h : ∀ x ∈ S, ∃ U ∈ 𝓝 x, μ.restrict U = ν.restrict U) :
    μ.restrict S = ν.restrict S := by
  choose! U hUx hU using h
  let W : S → Set α := fun x => interior (U x)
  have hW (x : S) : μ.restrict (W x) = ν.restrict (W x) := by
    rw [← Measure.restrict_restrict_of_subset (interior_subset : W x ⊆ U x), hU x x.2,
      Measure.restrict_restrict_of_subset (interior_subset : W x ⊆ U x)]
  obtain ⟨T, hTc, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable W fun _ => isOpen_interior
  haveI := hTc.to_subtype
  have hcov : S ⊆ ⋃ x : T, W x := by
    intro x hx
    have hx' : x ∈ ⋃ y ∈ T, W y := by
      rw [hTU]
      exact mem_iUnion.2 ⟨⟨x, hx⟩, mem_interior_iff_mem_nhds.2 (hUx x hx)⟩
    obtain ⟨y, hyT, hy⟩ := mem_iUnion₂.1 hx'
    exact mem_iUnion.2 ⟨⟨y, hyT⟩, hy⟩
  have hT : μ.restrict (⋃ x : T, W x) = ν.restrict (⋃ x : T, W x) :=
    Measure.restrict_iUnion_congr.2 fun x => hW x
  rw [← Measure.restrict_restrict_of_subset hcov, hT, Measure.restrict_restrict_of_subset hcov]

/-- Measures that agree near every point are equal. -/
theorem eq_of_forall_nhds (μ ν : Measure α)
    (h : ∀ x, ∃ U ∈ 𝓝 x, μ.restrict U = ν.restrict U) : μ = ν := by
  have := restrict_eq_of_forall_nhds μ ν univ fun x _ => h x
  rwa [Measure.restrict_univ, Measure.restrict_univ] at this

end LocalDensity.Common
