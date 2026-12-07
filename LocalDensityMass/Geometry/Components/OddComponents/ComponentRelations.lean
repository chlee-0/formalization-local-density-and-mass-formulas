module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Mathlib.FieldTheory.Finiteness
public import Lean.Elab.Tactic.Omega

@[expose] public section

/-! The elementary relation vectors in `thm:exact-component-order`.
Identifying their span with the reflection kernel is still manuscript gate P03.
-/

namespace LocalDensityMass
open scoped BigOperators

abbrev F₂ := ZMod 2
local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- `e_i + e_{i+2}`, extended by zero to all nonnegative indices. -/
def pathEdgeVector (i : ℕ) : ℕ → F₂ :=
  fun j => (if j = i then 1 else 0) + (if j = i + 2 then 1 else 0)

/-- A triangular-coordinate proof, valid for every finite selection of edges,
including gaps, isolated vertices, and the empty selection. -/
theorem pathEdgeVector_independent : LinearIndependent F₂ pathEdgeVector := by
  rw [linearIndependent_iff']
  intro s c hsum
  have hc : ∀ j : ℕ, j ∈ s → c j = 0 := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro hj
      have hv := congrArg (fun v : ℕ → F₂ => v j) hsum
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hv
      have heval : (∑ i ∈ s, c i * pathEdgeVector i j) = c j := by
        rw [Finset.sum_eq_single j]
        · simp [pathEdgeVector]
        · intro i hi hij
          by_cases hlt : i < j
          · rw [ih i hlt hi, zero_mul]
          · have hji : j ≠ i := Ne.symm hij
            have hshift : j ≠ i + 2 := by omega
            simp [pathEdgeVector, hji, hshift]
        · exact fun hnot => False.elim (hnot hj)
      rw [heval] at hv
      exact hv
  exact hc

/-- Finite odd vertices and the selected source edges. This is combinatorial
data until the canonical residual spaces and norm/weight indicators produce it. -/
structure ComponentRelations where
  oddIndices : Finset ℕ
  edgeStarts : Finset ℕ
  edge_endpoints : ∀ i ∈ edgeStarts, i ∈ oddIndices ∧ i + 2 ∈ oddIndices

namespace ComponentRelations
variable (P : ComponentRelations)

abbrev Exponents := P.oddIndices → F₂

def edgeVector (i : P.edgeStarts) : P.Exponents :=
  fun j => pathEdgeVector i.val j.val

def relationSpace : Submodule F₂ P.Exponents :=
  Submodule.span F₂ (Set.range P.edgeVector)

abbrev ComponentQuotient := P.Exponents ⧸ P.relationSpace

theorem edgeVector_independent : LinearIndependent F₂ P.edgeVector := by
  have hs := pathEdgeVector_independent.comp
    (fun i : P.edgeStarts => i.val) Subtype.val_injective
  rw [linearIndependent_iff'] at hs ⊢
  intro s c hsum
  apply hs s c
  funext j
  by_cases hj : j ∈ P.oddIndices
  · have hv := congrArg (fun v : P.Exponents => v ⟨j, hj⟩) hsum
    simpa only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, edgeVector, Function.comp_apply] using hv
  · simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply]
    apply Finset.sum_eq_zero
    intro i _
    have he := P.edge_endpoints i.val i.property
    have hn : j ≠ i.val := fun hh => hj (hh ▸ he.1)
    have hn2 : j ≠ i.val + 2 := fun hh => hj (hh ▸ he.2)
    simp [pathEdgeVector, hn, hn2]

theorem relationSpace_finrank : Module.finrank F₂ P.relationSpace = P.edgeStarts.card := by
  change Module.finrank F₂ (Submodule.span F₂ (Set.range P.edgeVector)) = P.edgeStarts.card
  calc
    _ = Fintype.card P.edgeStarts := finrank_span_eq_card P.edgeVector_independent
    _ = P.edgeStarts.card := Fintype.card_coe _

theorem quotient_finrank_add :
    Module.finrank F₂ P.ComponentQuotient + P.edgeStarts.card = P.oddIndices.card := by
  have h := P.relationSpace.finrank_quotient_add_finrank
  simpa [P.relationSpace_finrank, Exponents] using h

theorem edge_count_le_vertex_count : P.edgeStarts.card ≤ P.oddIndices.card := by
  have h := P.quotient_finrank_add
  omega

/-- Natural subtraction is justified by the preceding dimension identity. -/
theorem quotient_finrank :
    Module.finrank F₂ P.ComponentQuotient = P.oddIndices.card - P.edgeStarts.card := by
  have h := P.quotient_finrank_add
  omega

theorem quotient_card :
    Nat.card P.ComponentQuotient = 2 ^ (P.oddIndices.card - P.edgeStarts.card) := by
  rw [Module.natCard_eq_pow_finrank (K := F₂), P.quotient_finrank]
  simp [F₂, Nat.card_eq_fintype_card]

end ComponentRelations
end LocalDensityMass
