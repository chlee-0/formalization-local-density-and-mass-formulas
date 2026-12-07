import LocalDensityMass.Foundations.AffineGeometry.Points.GeometricImagePointsCore
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation

/-! The dense-open step in Milne6.20(b),with no open-image certificate. -/
open Topology Set
namespace LocalDensityMass.ConstructibleDense
variable {X : Type*} [TopologicalSpace X] [IrreducibleSpace X]

/-- A dense finite union in an irreducible space has a dense member. -/
theorem dense_union {s t : Set X} (h : Dense (s ∪ t)) : Dense s ∨ Dense t := by
  have hc : (Set.univ : Set X) ⊆ closure s ∪ closure t := by
    rw [← closure_union,h.closure_eq]
  rcases (isPreirreducible_iff_isClosed_union_isClosed.mp
    (PreirreducibleSpace.isPreirreducible_univ : IsPreirreducible (Set.univ : Set X)))
    (closure s) (closure t) isClosed_closure isClosed_closure hc with hs | ht
  · exact Or.inl (dense_iff_closure_eq.mpr (Set.eq_univ_of_univ_subset hs))
  · exact Or.inr (dense_iff_closure_eq.mpr (Set.eq_univ_of_univ_subset ht))

/-- A dense constructible subset contains an nonempty open set. -/
theorem exists_open (s : Set X) (hs : IsConstructible s) :
    Dense s → ∃ U : Set X, IsOpen U ∧ U.Nonempty ∧ U ⊆ s := by
  induction s, hs using BooleanSubalgebra.closure_sdiff_sup_induction with
  | isSublattice =>
    exact ⟨fun s hs t ht => ⟨hs.1.union ht.1,hs.2.union ht.2⟩,
      fun s hs t ht => ⟨hs.1.inter ht.1,hs.2.inter_isOpen ht.2 ht.1⟩⟩
  | bot_mem => exact ⟨isOpen_empty,.empty⟩
  | top_mem => exact ⟨isOpen_univ,.univ⟩
  | sdiff U hU V hV =>
    intro hd
    change Dense (U \ V) at hd
    have he : V = ∅ := by
      apply Set.not_nonempty_iff_eq_empty.mp
      intro hn
      obtain ⟨x,hv,hx⟩ := hd.inter_open_nonempty V hV.1 hn
      exact hx.2 hv
    refine ⟨U,hU.1,?_,?_⟩
    · obtain ⟨x,hx⟩ := hd.nonempty
      exact ⟨x,hx.1⟩
    · simpa only [he,Set.sdiff_empty] using (Set.Subset.rfl : U ⊆ U)
  | sup s hs t ht ihs iht =>
    intro hd
    rcases dense_union hd with h | h
    · obtain ⟨U,ho,hn,hu⟩ := ihs h
      exact ⟨U,ho,hn,hu.trans Set.subset_union_left⟩
    · obtain ⟨U,ho,hn,hu⟩ := iht h
      exact ⟨U,ho,hn,hu.trans Set.subset_union_right⟩
end LocalDensityMass.ConstructibleDense
