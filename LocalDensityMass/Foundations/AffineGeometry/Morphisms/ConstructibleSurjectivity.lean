import Mathlib.Topology.Constructible
import Mathlib.Topology.JacobsonSpace

/-! Closed-point coverage of a constructible image in a Jacobson space detects
its entire complement. Density alone is not used as a surjectivity certificate. -/
open Topology Set
namespace LocalDensityMass.ConstructibleImage
variable {Y : Type*} [TopologicalSpace Y] [JacobsonSpace Y]

/-- Every nonempty constructible subset has a closed point. -/
theorem exists_closed (s : Set Y) (hs : IsConstructible s) :
    s.Nonempty → ∃ y ∈ s, IsClosed ({y} : Set Y) := by
  induction s, hs using BooleanSubalgebra.closure_sdiff_sup_induction with
  | isSublattice =>
    exact ⟨fun s hs t ht => ⟨hs.1.union ht.1,hs.2.union ht.2⟩,
      fun s hs t ht => ⟨hs.1.inter ht.1,hs.2.inter_isOpen ht.2 ht.1⟩⟩
  | bot_mem => exact ⟨isOpen_empty,.empty⟩
  | top_mem => exact ⟨isOpen_univ,.univ⟩
  | sdiff U hU V hV =>
    intro h
    exact nonempty_inter_closedPoints h
      (hU.1.isLocallyClosed.inter hV.1.isClosed_compl.isLocallyClosed)
  | sup s hs t ht ihs iht =>
    rintro ⟨y,hy|hy⟩
    · obtain ⟨x,hx,hc⟩ := ihs ⟨y,hy⟩
      exact ⟨x,Or.inl hx,hc⟩
    · obtain ⟨x,hx,hc⟩ := iht ⟨y,hy⟩
      exact ⟨x,Or.inr hx,hc⟩

/-- Genuine all-point surjectivity, from constructible image and closed coverage. -/
theorem surjective_of_closed {X : Type*} (f : X → Y)
    (himage : IsConstructible (Set.range f))
    (hclosed : ∀ y, IsClosed ({y} : Set Y) → y ∈ Set.range f) : Function.Surjective f := by
  intro y
  by_contra hy
  obtain ⟨z,hz,hzc⟩ := exists_closed (Set.range f)ᶜ himage.compl ⟨y,hy⟩
  exact hz (hclosed z hzc)
end LocalDensityMass.ConstructibleImage
